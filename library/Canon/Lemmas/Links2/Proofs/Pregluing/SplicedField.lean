/-
The spliced fields of the gluing proofs are the official splices.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.JetSpace
import Canon.Published2.Pregluing

/-!
# Spliced fields

`FloerAnalysis.GLUA.splicedField f₁ f₂ T` follows the field `f₁`, moved back in time by `T`, up to
the time zero, and then the field `f₂`, moved on by `T`.  It is the official splice
`Published2.Pregluing.splice` of the two fields, moved to the times `-T` and `T`.

## Main results

* `Published2.Links.SplicedField.splicedField_eq_splice`
-/

namespace Published2.Links.SplicedField

/-- **The spliced field is the official splice** of the two fields at the times `-T` and `T`, for
all fields and every real `T`. -/
theorem splicedField_eq_splice {S A : Type*} (f₁ f₂ : S × ℝ → A) (T : ℝ) :
    FloerAnalysis.GLUA.splicedField f₁ f₂ T = Pregluing.splice (-T) T f₁ f₂ := by
  funext q
  simp only [FloerAnalysis.GLUA.splicedField, FloerAnalysis.GLUA.timeShift, Pregluing.splice,
    neg_add_cancel, zero_div, sub_neg_eq_add, ← sub_eq_add_neg]

end Published2.Links.SplicedField
