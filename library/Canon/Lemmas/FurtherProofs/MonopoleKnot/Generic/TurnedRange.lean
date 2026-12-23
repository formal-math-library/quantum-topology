/-
The range of the linearised problem at a gauge transform.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Charts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance

/-!
# The linearised problem at a gauge transform

The linearised Seiberg-Witten equations at gauge equivalent pairs are conjugate.  So both are onto
over the same parameters, and both take all values which fix the gauge, or none of them does.

## Main results

* `FurtherProofs.MonopoleKnot.exists_apply_eq_zero_iff`: the values which fix the gauge.
* `FurtherProofs.MonopoleKnot.IsGaugeInvariant.index_eq`: the index.
* `FurtherProofs.MonopoleKnot.IsGaugeInvariant.exists_isLinearization`: the comparison.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The components of a pair which the gauge fixing does not change. -/
theorem exists_apply_eq_zero_iff : ∃ A : PairSpace →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ],
    ∀ p, A p = 0 ↔ (∀ i : Fin 3, p.fst i.succ = 0) ∧ p.snd = 0 := by
  let f : PairSpace →L[ℝ] Fin 3 → ℝ := .pi fun i => PiLp.proj 2 (fun _ : Fin 4 => ℝ) i.succ ∘L
    WithLp.fstL 2 ℝ _ _
  exact ⟨f.prod (WithLp.sndL 2 ℝ _ _), fun p => Prod.ext_iff.trans (and_congr funext_iff Iff.rfl)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem S.theory Λ Φ}

/-- The linearised problems at gauge equivalent pairs have the same index. -/
theorem IsGaugeInvariant.index_eq (hP : IsGaugeInvariant P) {l : Λ} {u v : M → PairSpace}
    (hu : S.theory.IsField u) (hv : S.theory.IsField v) (h : IsGaugeEquivalent T u v)
    {L L₁ : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : P.IsLinearization (l, u) L) (hF : (L ∘L .inr ℝ Λ S.pairs.jets).IsFredholm)
    (hL₁ : P.IsLinearization (l, v) L₁) : (L₁ ∘L .inr ℝ Λ S.pairs.jets).toLinearMap.index =
      (L ∘L .inr ℝ Λ S.pairs.jets).toLinearMap.index := by
  obtain ⟨g, rfl⟩ := exists_turn_eq hu hv h
  rw [hL₁.eq (hP.isLinearization hu g hL)]
  exact (FloerAnalysis.isFredholm_equiv_comp hF (turnJets S g).symm
    ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))).2

/-- **The linearised problem at a gauge transform** is onto over the same parameters, and it takes
all values which fix the gauge if the problem at the other pair does. -/
theorem IsGaugeInvariant.exists_isLinearization (hP : IsGaugeInvariant P) {l : Λ}
    {u v : M → PairSpace} (hu : S.theory.IsField u) (hv : S.theory.IsField v)
    (h : IsGaugeEquivalent T u v) {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : P.IsLinearization (l, u) L) (hF : (L ∘L .inr ℝ Λ S.pairs.jets).IsFredholm)
    (hf : ∀ f : Lp PairSpace 2 T.volume,
      (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (f x).fst i.succ = 0) ∧ (f x).snd = 0) →
        (f, 0) ∈ (L ∘L .inr ℝ Λ S.pairs.jets).range) :
    ∃ L₁, P.IsLinearization (l, v) L₁ ∧ (L₁ ∘L .inr ℝ Λ S.pairs.jets).IsFredholm ∧
      (∀ f : Lp PairSpace 2 T.volume,
        (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (f x).fst i.succ = 0) ∧ (f x).snd = 0) →
          (f, 0) ∈ (L₁ ∘L .inr ℝ Λ S.pairs.jets).range) ∧
      ∀ V, IsOntoOver L₁ V → IsOntoOver L V := by
  obtain ⟨g, rfl⟩ := exists_turn_eq hu hv h
  refine ⟨_, hP.isLinearization hu g hL, ?_, fun f h0 => ?_, fun V hV y => ?_⟩
  · exact (FloerAnalysis.isFredholm_equiv_comp hF (turnJets S g).symm
      ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))).1
  · obtain ⟨J, hJ⟩ := hf f h0
    have h1 : turnLp g f = f := Lp.ext <| by
      filter_upwards [h0, coeFn_turnLp g f] with x hx hx'
      rw [hx']
      exact WithLp.ofLp_injective 2 (Prod.ext rfl ((congrArg (phase (g.1 x : ℂ)) hx.2).trans
        ((map_zero _).trans hx.2.symm)))
    refine ⟨turnJets S g J, (congrArg (fun K => (turnLp g).toContinuousLinearEquiv.prodCongr
      (.refl ℝ Φ) (L (0, K))) ((turnJets S g).symm_apply_apply J)).trans ?_⟩
    exact (congrArg _ hJ).trans (Prod.ext h1 rfl)
  · obtain ⟨p, hp, J, hJ⟩ := hV ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ) y)
    exact ⟨p, hp, (turnJets S g).symm J,
      ((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)).injective hJ⟩

end FurtherProofs.MonopoleKnot
