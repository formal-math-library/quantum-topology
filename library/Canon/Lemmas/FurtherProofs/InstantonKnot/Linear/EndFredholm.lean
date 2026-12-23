/-
Fredholm operators on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndAdjoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Fredholm

/-!
# Operators of Dirac type on manifolds with cylindrical ends

An operator of Dirac type on a manifold with cylindrical ends may have the form `d/dt + D` on the
ends, with an operator `D` on the sections over the slices.  If `d/dt + D` is bounded below on
paths, for example if `D` is symmetric without kernel, then the operator is Fredholm.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.isFredholm_of_isEndOperator`: the operators are
  Fredholm.
* `FurtherProofs.InstantonKnot.isEndOperator_diracOperator`: the form on the ends.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : MetricBundle T V} {F' : MetricBundle T W} {F₁ : ∀ k, MetricBundle (Φ k).frame S}
  {D D' : ∀ k, End ℝ (SmoothSection (F₁ k))} {R c : ℝ} {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S}
  {γ : Fin (n + 1) → V →L[ℝ] W} {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

/-- **The form of an operator on the ends**, when the symbol is the identity in the direction of the
time. -/
theorem isEndOperator_diracOperator (h : IsEndSystem τ Φ) (hR : 0 < R)
    (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (K : ∀ k, SmoothSection (F₁ k) → (Φ k).Slice → S)
    (hD : ∀ k v y, D k v y = ∑ i, σ (γ i.succ (ρ.symm ((F₁ k).deriv i v y))) + K k v y)
    (hB : ∀ (K' : F.jets) (u : M → V), F.IsJet K'.1 u → HasCompactSupport u →
      tsupport u ⊆ {x | R < τ x} → ∀ k
      (hv : (F₁ k).cylinder.IsSmooth fun p => ρ ((Φ k).pull u p)),
        ∀ᵐ p ∂(Φ k).frame.cylinder.volume, R < (Φ k).sign * p.1 →
          σ ((Φ k).pull (B (F.jetValue K')) p) = K k (hv.path p.1) p.2) :
    IsEndOperator τ Φ D R ρ σ (F.diracOperator γ B) := by
  intro K' u hK hu hs k hv
  have h1 : F.diracOperator γ B K' =ᵐ[T.volume]
      fun x => ∑ i, γ i (F.deriv i u x) + B (F.jetValue K') x := by
    rw [MetricBundle.diracOperator_eq_add]
    filter_upwards [hK.coeFn_diracOperator γ,
      Lp.coeFn_add (F.diracOperator γ 0 K') (B (F.jetValue K'))] with x h1 h2
    rw [h2, Pi.add_apply, h1]
  have h0 (p : ℝ × (Φ k).Slice) (hp : p ∈ (Φ k).map.source) (hpR : (Φ k).sign * p.1 ≤ R) :
      u ((Φ k).map p) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx => (hs hx).not_ge ((h.apply_map k p hp).trans_le hpR)
  filter_upwards [(Φ k).isIdentification.ae_comp h1, hB K' u hK hu hs k hv] with p h2 h3 hp
  have hp' : p ∈ (Φ k).map.source := ((Φ k).mem_source_map p).2 (hR.trans hp)
  have h4 (i : Fin (n + 1)) : F.deriv i u ((Φ k).map p) =
      ρ.symm ((F₁ k).cylinder.deriv i (fun p => ρ ((Φ k).pull u p)) p) := by
    rw [(hF k).deriv_pull hK.isSmooth hR h0, ρ.symm_apply_apply, MetricFrame.End.pull_apply _ hp']
  rw [hD, ← h3 hp, MetricFrame.End.pull_apply _ hp', h2 hp', MetricFrame.End.pull_apply _ hp',
    map_add, map_sum, Fin.sum_univ_succ, hσ, ← add_assoc]
  simp only [h4, ρ.apply_symm_apply]
  refine congrArg (_ + · + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [MetricBundle.cylinder_deriv_succ (hv.isDiffAt p)]
  rfl

/-- **Operators on manifolds with cylindrical ends** are Fredholm if they have the form `d/dt + D`
on the ends, and are bounded below there. -/
theorem IsParallelSymbol.isFredholm_of_isEndOperator [FiniteDimensional ℝ W]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Finite κ]
    (hγ : IsParallelSymbol F F' γ) (hγ' : PropertyP.IsDiracSymbol γ) (h : IsEndSystem τ Φ)
    (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ)
    (hB : PropertyP.IsLayered τ B)
    (hL : IsEndOperator τ Φ D R ρ σ (F.diracOperator γ B)) (hR : 0 < R)
    (hD : ∀ k, IsSliceOperator (D k) (D' k) c) (hc : 0 < c) :
    IsFredholm (F.diracOperator γ B) ∧ (F.diracOperator γ B).toLinearMap.index =
      (finrank ℝ (F.diracOperator γ B).ker : ℤ) - finrank ℝ (F'.formalAdjoint γ B).ker := by
  obtain ⟨N, hN⟩ := h.exists_isCurvatureBound hF
  obtain ⟨N', hN'⟩ := h.exists_isCurvatureBound hF'
  refine hγ.isFredholm hγ' hN h.isExhaustion hN' hB (R := R) (C := c⁻¹) (fun K u hK hu hs => ?_)
    fun K u hK hu hs => ?_
  · exact (le_inv_mul_iff₀ hc).2 (hL.mul_norm_jetValue_le h hF hR hD hc.le hK hu hs)
  · exact (le_inv_mul_iff₀ hc).2 (hL.mul_norm_jetValue_le_adjoint h hF hF' hR hD hc.le hK hu hs
      hγ.inner_diracOperator)

end FurtherProofs.InstantonKnot
