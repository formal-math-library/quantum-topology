/-
The index of real one-forms on a manifold with cylindrical ends, modulo two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Cokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Kernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SlopeChange

/-!
# The index of real one-forms modulo two

On an oriented four-manifold with cylindrical ends with connected slices the index of the operator
`(d*, d⁺)` on real one-forms is determined modulo two by the Betti numbers, by the positive part of
the intersection form, and by the harmonic forms on the slices of the outgoing ends.

## Main results

* `FurtherProofs.InstantonKnot.HasFormIndex.eq_bettiNumber`: the index.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Fintype κ] {τ : M → ℝ}
  {Φ : κ → T.End J} {i : ℤ}

/-- **The index of real one-forms modulo two.** -/
theorem HasFormIndex.eq_bettiNumber (hi : HasFormIndex Φ i) (h : IsEndSystem τ Φ)
    (hE : finrank ℝ E = 4) (hc : ∀ k, ConnectedSpace (Φ k).Slice)
    (he : ∀ x : M, ∃ y ∈ connectedComponent x, 0 < τ y) {o : Manifold.Orientation I M}
    (ho : T.IsOriented o) {P N : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)}
    (hPN : IsIntersectionPair o P N) : (i : ZMod 2) = (bettiNumber 0 M).toNat +
      (bettiNumber 1 M).toNat + finrank ℝ P + Nat.card κ +
        ∑ k with (Φ k).sign = 1, ((Φ k).frame.harmonicRank : ZMod 2) := by
  classical
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_finrank_slowForms hE hc he
  obtain ⟨δ₂, hδ₂, h2⟩ := h.exists_finrank_slowValues hc he ho hPN hE
  obtain ⟨δ₃, hδ₃, h3⟩ := h.exists_hasAlternative hE
  obtain ⟨δ₄, hδ₄, h4⟩ := hi.exists_slopes h {k | (Φ k).sign = 1}
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
  simp only [lt_min_iff] at hδ'
  obtain ⟨-, h5⟩ := h3 δ hδ.ne' ((abs_of_pos hδ).trans_lt hδ'.2.1)
  have h6 := h4 δ hδ hδ'.2.2 _ (h.isExponent_lateTime.const_mul δ) ⟨3, fun k p hp j => by
    rw [h.isExponent_lateTime.frameDeriv_const_mul, h.frameDeriv_lateTime k hp, ← smul_eq_mul,
      ← Pi.smul_apply, ← Pi.single_smul, smul_eq_mul]
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with hk | hk
    · rw [if_pos (Finset.mem_filter_univ k |>.2 hk), hk, mul_one]
    · rw [if_neg (mt (Finset.mem_filter_univ k).1 (by rw [hk]; norm_num)), hk, mul_neg_one]⟩
  have h7 := h1 δ hδ hδ'.1.1
  rw [h5, h2 δ hδ hδ'.1.2] at h6
  have h8 := congrArg (Nat.cast : ℕ → ZMod 2) h7
  push_cast at h6 h8
  have h9 : (2 : ZMod 2) = 0 := by decide
  linear_combination -h6 + h8 - ((bettiNumber 0 M).toNat + finrank ℝ P +
    ∑ k with (Φ k).sign = 1, ((Φ k).frame.harmonicRank : ZMod 2)) * h9

end FurtherProofs.InstantonKnot
