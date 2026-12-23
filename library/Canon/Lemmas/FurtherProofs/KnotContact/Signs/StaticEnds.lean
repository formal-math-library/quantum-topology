/-
Operators with the end of a puncture are invariant under scaling there.
-/
import Canon.KnotContact.LinkOrientation
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star

/-!
# Static ends

An operator that has, outside a radius, the linearised operator of the cylinder over a chord is
invariant under scaling there.

## Main results

* `KnotContact.EndOperator.IsStaticBeyond.isStatic`
* `KnotContact.EndOperator.IsStaticBeyond.eq_of_le`: two such operators agree far out.
-/

open Set

namespace KnotContact

namespace EndOperator.IsStaticBeyond

variable {C C' : EndOperator} {J : Phase → Phase →L[ℝ] Phase} {U : ℂ → Phase}
  {right left : (Fin 3 → ℝ) →L[ℝ] Vec} {R R' : ℝ}

/-- An operator with the end of a cylinder is invariant under scaling there. -/
theorem isStatic (h : C.IsStaticBeyond J U right left R) : C.IsStatic R := by
  obtain ⟨hR, h1, h2, h3⟩ := h
  refine ⟨hR, fun s hs => (h1 s hs).trans (h1 R le_rfl).symm,
    fun s hs => (h2 s hs).trans (h2 (-R) le_rfl).symm, fun z hz hzR t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hz' : R ≤ ‖(t : ℂ) * z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact hzR.trans (le_mul_of_one_le_left (norm_nonneg z) ht)
  have hu : (t : ℂ) * z ∈ upperHalf := by
    simpa [upperHalf] using mul_nonneg ht0.le hz
  refine ContinuousLinearMap.ext fun v => ?_
  rw [_root_.smul_apply, h3 z hz hzR, h3 (t * z) hu hz', Complex.arg_real_mul z ht0, map_mul,
    Complex.conj_ofReal, mul_inv, mul_smul, ← Complex.ofReal_inv, Complex.coe_smul,
    smul_inv_smul₀ ht0.ne']

/-- Two operators with the end of one cylinder agree far out. -/
theorem eq_of_le (h : C.IsStaticBeyond J U right left R)
    (h' : C'.IsStaticBeyond J U right left R') :
    (∀ s : ℝ, max R R' ≤ |s| → C.frame s = C'.frame s) ∧
      ∀ z ∈ upperHalf, max R R' ≤ ‖z‖ → C.potential z = C'.potential z := by
  refine ⟨fun s hs => ?_, fun z hz hzR => ContinuousLinearMap.ext fun v =>
    (h.2.2.2 z hz ((le_max_left R R').trans hzR) v).trans
      (h'.2.2.2 z hz ((le_max_right R R').trans hzR) v).symm⟩
  have h1 := (le_max_left R R').trans hs
  have h2 := (le_max_right R R').trans hs
  rcases abs_cases s with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 h2
  · exact (h.2.1 s h1).trans (h'.2.1 s h2).symm
  · exact (h.2.2.1 s (le_neg.1 h1)).trans (h'.2.2.1 s (le_neg.1 h2)).symm

end EndOperator.IsStaticBeyond

end KnotContact
