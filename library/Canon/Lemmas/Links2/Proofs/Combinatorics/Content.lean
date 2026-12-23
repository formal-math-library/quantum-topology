import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Canon.Published.Young.StandardTableau

/-!
# Contents of the cells of a Young diagram

The content of a cell in the proofs on plane curves (`SkeinStructure.PlaneCurve.content`) is the
official one (`Published.Young.content`), for every cell: the number of its column minus the number
of its row.
-/

namespace Published2.Links.Content

/-- The two contents agree for every cell. -/
theorem content_eq (c : ℕ × ℕ) :
    SkeinStructure.PlaneCurve.content c = Published.Young.content c :=
  rfl

end Published2.Links.Content
