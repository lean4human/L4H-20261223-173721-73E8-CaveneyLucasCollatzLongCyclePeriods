import Target
import CycleCore

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · exact firstReturn_of_checks (by decide) (by decide +kernel) (by decide +kernel)
  · exact firstReturn_of_checks (by decide) (by decide +kernel) (by decide +kernel)
