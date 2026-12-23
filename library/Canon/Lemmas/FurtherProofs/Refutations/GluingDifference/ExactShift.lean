/-
States of gauge fixings that differ by exact forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.ShiftedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.SixthDifference
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# States of gauge fixings that differ by exact forms

Adding multiples of `dλ` to a propagator gives gauge fixings of the same manifold.  For BF theory on
a manifold without cohomology the sixth difference of their states on three letters on the `A`-part
is `6!` times the sum over graphs with propagator `dλ`, and with further letters on the `B`-part it
vanishes.

## Main definitions

* `FurtherProofs.exactShift`: the gauge fixings.

## Main results

* `FurtherProofs.sum_shiftedState`: the sixth difference of their states.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

section NoCohomology

variable {n : ℕ} {P : PolarisedManifold n} {g : GaugeFixing P}

/-- Without cohomology there are no residual fields. -/
theorem isEmpty_res (hA : ∀ q, Subsingleton (P.cohomologyA q)) (c : ResidualBases g) :
    IsEmpty c.gaugeData.Res :=
  ⟨fun ⟨p, i⟩ => (c.basisA p).ne_zero i (@Subsingleton.elim _ (hA p) _ _)⟩

/-- Without cohomology the bases are unique. -/
theorem subsingleton_residualBases (hA : ∀ q, Subsingleton (P.cohomologyA q))
    (hB : ∀ q, Subsingleton (P.cohomologyB q)) : Subsingleton (ResidualBases g) := by
  refine ⟨fun c c' => ?_⟩
  have h : ∀ c : ResidualBases g, c.rank = 0 := fun c => funext fun p =>
    Nat.eq_zero_of_not_pos fun hp => (isEmpty_res hA c).false ⟨p, ⟨0, hp⟩⟩
  have hr := (h c).trans (h c').symm
  obtain ⟨r, a, b, d⟩ := c
  obtain ⟨r', a', b', d'⟩ := c'
  obtain rfl : r = r' := hr
  obtain rfl : a = a' := funext fun p =>
    Basis.eq_of_apply_eq fun i => @Subsingleton.elim _ (hA p) _ _
  obtain rfl : b = b' := funext fun p =>
    Basis.eq_of_apply_eq fun i => @Subsingleton.elim _ (hB _) _ _
  rfl

end NoCohomology

/-- **A coefficient of the state of BF theory vanishes** if no graph has the right numbers of
fields. -/
theorem coeff_feynmanState_bf_eq_zero {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] {ι 𝔤 : Type} [LieRing 𝔤]
    [LieAlgebra ℝ 𝔤] [Fintype ι] (b : Basis ι ℝ 𝔤) (G : GaugeData n M N)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) {k : ℕ}
    {l : List (G.variables ι).Point}
    (h : ∀ e, e + leafCount G true l = 2 * k + letterCount G false l →
      e + leafCount G false l ≠ k + letterCount G true l) :
    PowerSeries.coeff k (feynmanState (Interaction.bf n M b) G oM oN l) = 0 := by
  classical
  rw [coeff_feynmanState]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ hΓ => ?_)
  have hG := (Finset.mem_filter.1 hΓ).2
  exact absurd (edgeCount_add_leafCount hG false) (h _ (edgeCount_add_leafCount hG true))

section Shift

variable {m : ℕ} {Q : PolarisedManifold (m + 1)} {g : GaugeFixing Q} (c : ResidualBases g)
  {lam : Q.PairForm m} (hlam : IsSmoothOnTwoPoints Q lam)
  (hparts : VanishesOnParts Q Set.univ lam)

/-- **The gauge fixing with `t dλ` added to the propagator.** -/
def exactShift (t : ℝ) : GaugeFixing Q :=
  let W := primitiveShift (ResidualSpace.ofBases c) hlam hparts t
  { g with
    propagator := W.propagator
    isPropagator := by
      obtain ⟨r, eA, eB, hd, h⟩ := g.isPropagator.2.2.2.1
      exact ⟨W.smooth_propagator, W.propagator_aPart, W.propagator_bPart, ⟨r, eA, eB, hd,
        fun x hx w => ((W.extDeriv_propagator x hx w).trans
          ((ResidualSpace.ofBases c).extDeriv_propagator x hx w).symm).trans (h x hx w)⟩,
        W.propagator_sphere⟩ }

variable {ι : Type} {V : Interaction (m + 1) Q.M ι}

/-- **The sixth difference of the states** along `dλ`, for graphs with `e` edges. -/
theorem sum_shiftedState {k e : ℕ} (he : e ≤ 6) (l : List (c.gaugeData.variables ι).Point)
    (hedge : ∀ (τ : Fin k → V.Monomial) Γ, IsGraph V c.gaugeData τ l Γ →
      edgeCount V c.gaugeData τ l Γ = e) :
    ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) • PowerSeries.coeff k (feynmanState V
        (transportedBases c (exactShift c hlam hparts t)).gaugeData Q.orientation
        Q.boundaryOrientation l) =
      if e = 6 then (720 : ℂ) • PowerSeries.coeff k (feynmanState V { c.gaugeData with
        eta := Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam } Q.orientation
        Q.boundaryOrientation l) else 0 :=
  sixthDifference_feynmanState (χ := c.gaugeData.chi) (χ' := c.gaugeData.chiDual) he hedge
    g.propagator _ fun t => feynmanStateConverges
      (ResidualSpace.ofBases (transportedBases c (exactShift c hlam hparts t))) V

/-- **The sixth difference of the states of BF theory** on variables with three letters on the
`A`-part of the boundary: it vanishes if there are letters on the `B`-part too. -/
theorem sum_shiftedState_bf {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι] (b : Basis ι ℝ 𝔤)
    [IsEmpty c.gaugeData.Res] {l : List (c.gaugeData.variables ι).Point}
    (hl : letterCount c.gaugeData true l = 3) (k : ℕ) :
    ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) • PowerSeries.coeff k
        (feynmanState (Interaction.bf (m + 1) Q.M b)
          (transportedBases c (exactShift c hlam hparts t)).gaugeData Q.orientation
          Q.boundaryOrientation l) =
      if letterCount c.gaugeData false l = 0 then (720 : ℂ) • PowerSeries.coeff k
        (feynmanState (Interaction.bf (m + 1) Q.M b) { c.gaugeData with
          eta := Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam } Q.orientation
          Q.boundaryOrientation l) else 0 := by
  refine (sum_shiftedState c hlam hparts (V := Interaction.bf (m + 1) Q.M b)
    (Nat.sub_le 6 (letterCount c.gaugeData false l)) l fun τ Γ hΓ => ?_).trans
      (if_congr (by omega) rfl rfl)
  have h₁ := edgeCount_add_leafCount hΓ true
  have h₂ := edgeCount_add_leafCount hΓ false
  simp only [leafCount_eq_zero, if_true, Bool.false_eq_true, if_false, Bool.not_true,
    Bool.not_false, hl] at h₁ h₂
  omega

end Shift

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
