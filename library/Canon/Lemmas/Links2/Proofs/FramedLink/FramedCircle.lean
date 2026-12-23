import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep
import Canon.Published3.Knot.FramedUnknot

/-!
# The framed circles of the moves of Fenn and Rourke

The proofs about the moves of Fenn and Rourke use a round circle `Canon.framedCircle m` with framing
`m`, which is `1` or `-1`.  After the change of parameter from period one to period `2π` it is the
official unknot with framing `m`.

## Main result

* `Published2.Links.FramedCircle.framedLinkEquiv_framedCircle_iff`
-/

open Real Canon

namespace Published2.Links.FramedCircle

open Published3 (framedUnknot turningField)
open SpatialFramedLink (framedLinkEquiv)

/-- The round circles with framing `1` and `-1` are the official unknots with these framings. -/
theorem framedLinkEquiv_framedCircle {m : ℤ} (hm : m = 1 ∨ m = -1) :
    framedLinkEquiv (framedCircle m) = ⟨1, framedUnknot m⟩ := by
  have h (t : ℝ) : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
  have hc (i : Fin 1) (t : ℝ) : (Link.unlink 1).curve i ((2 * π)⁻¹ * t) = Knot.unknot i t := by
    rw [CircleFraming.curve_unlink_one i, HopfPair.horizontalCircle, h]
    rfl
  have hf (t : ℝ) : CircleFraming.twistField ((2 * π)⁻¹ * t) =
      !₂[cos t ^ 2, cos t * sin t, sin t] := by
    rw [CircleFraming.twistField, h]
  rcases hm with rfl | rfl
  · rw [framedCircle, if_pos rfl]
    refine Sigma.ext rfl (heq_of_eq (Knot.FramedLink.ext' hc fun i t => ?_))
    change Link.zReflection (CircleFraming.twistField ((2 * π)⁻¹ * t)) = _
    rw [hf]
    ext j
    fin_cases j <;> simp [Link.zReflection, framedUnknot, turningField, sq]
  · rw [framedCircle, if_neg (by norm_num)]
    refine Sigma.ext rfl (heq_of_eq (Knot.FramedLink.ext' hc fun i t => (hf t).trans ?_))
    ext j
    fin_cases j <;> simp [framedUnknot, turningField, sq]

/-- The round circle of the proofs with the number `m` is the official unknot with framing `m`
exactly when `m` is `1` or `-1`. -/
theorem framedLinkEquiv_framedCircle_iff (m : ℤ) :
    framedLinkEquiv (framedCircle m) = ⟨1, framedUnknot m⟩ ↔ m = 1 ∨ m = -1 := by
  refine ⟨fun h => ?_, framedLinkEquiv_framedCircle⟩
  by_cases h₁ : m = 1
  · exact .inl h₁
  right
  have h₂ : framedCircle m = framedCircle (-1) := by
    rw [framedCircle, framedCircle, if_neg h₁, if_neg (by norm_num)]
  rw [h₂, framedLinkEquiv_framedCircle (.inr rfl)] at h
  have h₃ : framedUnknot (-1) = framedUnknot m := eq_of_heq (Sigma.mk.inj h).2
  have h₄ (t : ℝ) : sin (m * t) = -sin t := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (congrFun (congrFun (congrArg Knot.FramedLink.framing h₃) 0) t)
    simpa [framedUnknot, turningField, eq_neg_iff_add_eq_zero, add_comm] using this
  have h₅ : HasDerivAt (fun t : ℝ => sin (m * t)) m 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (m : ℝ)).sin
  have h₆ : HasDerivAt (fun t : ℝ => -sin t) (-1) 0 := by
    simpa using (hasDerivAt_sin 0).fun_neg
  rw [funext h₄] at h₅
  exact_mod_cast h₅.unique h₆

end Published2.Links.FramedCircle
