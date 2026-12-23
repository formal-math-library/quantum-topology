/-
Thin tubes about the binding of an open book with turned pages.
-/
import Canon.Lemmas.Knot.ThinnedTube
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Thin tubes

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.exists_squeeze`: the tube of a turned open book can be
  squeezed into any neighbourhood of the binding.
* `FurtherProofs.ContactClass.exists_isTurnedBook`: the pages of every open book can be turned.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}
  {ρ : M → ℂ}

/-- **Thin tubes.**  The tube can be squeezed into any neighbourhood of the binding. -/
theorem IsTurnedBook.exists_squeeze [T2Space M] {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (h : IsTurnedBook o T ρ H) {O : Set M} (hO : IsOpen O) (hLO : L.carrier ⊆ O) :
    ∃ (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i),
      IsTurnedBook o (T.squeeze s hs) ρ H ∧ ∀ i p, T.squeeze s hs i p ∈ O := by
  obtain ⟨s, hs, hsO⟩ := Export.SphereGluing.exists_squeeze_subset T (fun _ => hO)
    fun i t => hLO (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hpos : ∀ i (w : ℂ), 0 < (√(1 + s i * Complex.normSq w))⁻¹ := fun i w =>
    inv_pos.2 (Real.sqrt_pos.2 (by linarith [mul_nonneg (hs i) (Complex.normSq_nonneg w)]))
  refine ⟨s, hs, { h with
    preservesOrientation := Export.SphereGluing.preservesOrientation_squeeze
      h.preservesOrientation s hs
    angle_tube := fun i t w hw => ?_
    turn_tube := ?_ }, hsO⟩
  · rw [Knot.Tube.squeeze_apply, Knot.radialShrink, h.angle_tube i t _
      (smul_ne_zero (hpos i w).ne' hw), norm_smul, Real.norm_of_nonneg (hpos i w).le,
      Complex.real_smul, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (hpos i w).ne')]
  · rintro i ⟨t, w⟩ hw u
    have h1 : ‖Knot.radialShrink (s i) w‖ ≤ 1 := by
      rw [Knot.radialShrink, norm_smul, Real.norm_of_nonneg (hpos i w).le]
      refine mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)) (norm_nonneg _) hw
      linarith [mul_nonneg (hs i) (Complex.normSq_nonneg w)]
    rw [Knot.Tube.squeeze_apply, Knot.Tube.squeeze_apply, h.turn_tube i _ h1, Knot.radialShrink,
      Knot.radialShrink, Complex.normSq_mul, Circle.normSq_coe, one_mul, mul_smul_comm]

/-- **The pages of every open book can be turned.**  The tube can lie in any neighbourhood of the
binding. -/
theorem exists_isTurnedBook [T2Space M] [CompactSpace M]
    (hb : Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ) {O : Set M} (hO : IsOpen O)
    (hLO : L.carrier ⊆ O) : ∃ (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      IsTurnedBook o T ρ H ∧ ∀ i p, T i p ∈ O := by
  obtain ⟨hsm, -, T, hT, hρT⟩ := hb
  obtain ⟨H, hH, hadd, hturn, htube⟩ := FarFloer.Contact.exists_pageTurn hsm hρT
  have h : IsTurnedBook o T ρ H := ⟨fun x hx => (hsm x hx).1, fun x hx => (hsm x hx).2.1, hT,
    hρT, hH, hadd, hturn, htube⟩
  obtain ⟨s, hs, h', hsO⟩ := h.exists_squeeze hO hLO
  exact ⟨_, H, h', hsO⟩

end FurtherProofs.ContactClass
