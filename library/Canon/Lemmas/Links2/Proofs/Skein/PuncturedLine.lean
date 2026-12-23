/-
The straight lines of the once-punctured torus.
-/
import Canon.Lemmas.Links2.Proofs.Skein.TorusCurves
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedLines

/-!
# The straight lines of the once-punctured torus

The proofs have a standard curve of every coprime slope `(p, q)` on the once-punctured torus: the
straight line of that slope half way between two passages through the puncture.  The half turn of
both circles, which takes the puncture `(-1, -1)` of the proofs to the official one `(1, 1)`, takes
this curve to the official link labelled `(p, q)`.

## Main results

* `Published2.Links.TorusCurves.image_puncturedLine`: the curves agree, for all coprime slopes.
-/

open Real Set

noncomputable section

namespace Published2.Links.TorusCurves

open Canon.Skein.Torus (puncture slopeMap slopeMap_mul slopeMap_puncture puncturedLine)

/-- The official link labelled `(p, q)` consists of the points of the torus at which the slope map
of the proofs is `-1`. -/
theorem mem_torusMulticurve_iff (p q : ℤ) (z : Canon.Torus) :
    z ∈ Skein.torusMulticurve (p, q) ↔ slopeMap p q z = Circle.exp π := by
  have h : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  rw [h, slopeMap, mul_inv_eq_iff_eq_mul, neg_one_mul]
  rfl

/-- The half turn multiplies every point by the puncture of the proofs. -/
theorem coe_halfTurn_eq_mul (x : Canon.Skein.Torus.punctured) :
    (halfTurn x : Canon.Torus) = puncture * (x : Canon.Torus) :=
  rfl

/-- **The curves of the once-punctured torus agree.**  For coprime `p` and `q` the half turn takes
the standard line of slope `(p, q)` to the official link labelled `(p, q)`. -/
theorem image_puncturedLine (p q : ℤ) (h : IsCoprime p q) :
    halfTurn '' (puncturedLine p q h).range = Skein.puncturedTorusMulticurve (p, q) := by
  have hπ : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hp : slopeMap p q puncture * slopeMap p q puncture = 1 := by
    have h1 : puncture * puncture = (1 : Canon.Torus) := Prod.ext hπ hπ
    rw [← slopeMap_mul, h1]
    simp [slopeMap]
  have hmem (x : Canon.Skein.Torus.punctured) : x ∈ (puncturedLine p q h).range ↔
      slopeMap p q x = slopeMap p q puncture * Circle.exp π := by
    rw [slopeMap_puncture, ← Circle.exp_add]
    exact (Subtype.val_injective.mem_set_image).symm.trans
      (Set.ext_iff.1 (Canon.Skein.Torus.range_offsetLine h _ (Canon.Skein.Torus.middle_mem p q)) x)
  ext y
  obtain ⟨x, rfl⟩ := halfTurn.surjective y
  rw [halfTurn.injective.mem_set_image, hmem]
  refine Iff.trans ?_ (mem_torusMulticurve_iff p q _).symm
  rw [coe_halfTurn_eq_mul, slopeMap_mul]
  constructor
  · intro hx
    rw [hx, ← mul_assoc, hp, one_mul]
  · intro hx
    rw [← hx, ← mul_assoc, hp, one_mul]

end Published2.Links.TorusCurves
