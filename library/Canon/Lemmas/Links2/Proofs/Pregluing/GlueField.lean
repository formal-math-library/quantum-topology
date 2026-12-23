import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Published2.Pregluing

/-!
# Glued fields of the orientation proofs

`FloerAnalysis.Orientation.glueField S S' T` follows the field `S` on the strip, moved back in time
by `T`, up to the time zero, and then the field `S'`, moved on by `T`.  This is the official splice
`Published2.Pregluing.splice` of the two fields, moved to the times `-T` and `T`.

## Main results

* `Published2.Links.Pregluing.glueField_eq_splice`
-/

namespace Published2.Links.Pregluing

/-- The glued field is the official splice of the two fields at the times `-T` and `T`, for all
fields and every real `T`. -/
theorem glueField_eq_splice {F : Type*} (S S' : ℝ × ℝ → F) (T : ℝ) :
    FloerAnalysis.Orientation.glueField S S' T = Published2.Pregluing.splice (-T) T S S' := by
  funext p
  rw [FloerAnalysis.Orientation.glueField, Published2.Pregluing.splice, neg_add_cancel, zero_div,
    sub_neg_eq_add]

end Published2.Links.Pregluing
