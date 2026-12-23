/-
Symmetric operators of Dirac type over closed orbifolds have compact resolvent.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Rellich
import Canon.Lemmas.SpectralFlow.CompactResolvent.Maximal

/-!
# Compact resolvent over a closed orbifold

An operator of Dirac type with a skew parallel symbol over a closed orbifold, with a bounded
symmetric part of order zero which need not be local, is self-adjoint on the square integrable
sections, with domain the sections of class `L²_1`, and has compact resolvent.

## Main result

* `FurtherProofs.Orbifold.IsParallelSymbol.compactResolvent`: the theorem.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {γ : Fin n → V →L[ℝ] V}

/-- The function one is a bounded cut-off. -/
private theorem isBoundedCutoff_one (T : MetricFrame I X n) :
    T.IsBoundedCutoff fun _ : X => (1 : ℝ) :=
  ⟨contMDiff_const, 1, fun x => ⟨by simp, fun i => by simp [MetricFrame.frameDeriv_fun_const]⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {B : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}

/-- An operator with a skew symbol and a symmetric part of order zero is its own formal adjoint. -/
theorem MetricBundle.formalAdjoint_eq (F : MetricBundle T V)
    (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫) (hB : ∀ f g, ⟪B f, g⟫ = ⟪f, B g⟫) :
    F.formalAdjoint γ B = F.diracOperator γ B := by
  have h1 : (fun i => -ContinuousLinearMap.adjoint (γ i)) = γ := funext fun i =>
    ContinuousLinearMap.ext fun p => ext_inner_left ℝ fun q => by
      rw [_root_.neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hs, neg_neg]
  have h2 : ContinuousLinearMap.adjoint B = B := ContinuousLinearMap.ext fun f =>
    ext_inner_left ℝ fun g => by rw [ContinuousLinearMap.adjoint_inner_right, hB]
  rw [MetricBundle.formalAdjoint, h1, h2]

variable [I.Boundaryless] [CompactSpace X]

/-- The sections of class `L²_1` over a closed orbifold are compactly included in `L²`. -/
theorem MetricBundle.isCompactOperator_jetValue (F : MetricBundle T V) :
    IsCompactOperator F.jetValue := by
  refine (congrArg IsCompactOperator (funext fun J => congrArg F.jetValue ?_)).mp
    (F.isCompactOperator_jetValue_jetSmul (isBoundedCutoff_one T) (.of_compactSpace _))
  exact jetSmul_eq_self (isBoundedCutoff_one T) (S := univ) (fun x _ => .rfl)
    (mem_supportedJets.2 (.of_forall fun x hx => (hx (mem_univ x)).elim))

/-- **Symmetric operators of Dirac type over a closed orbifold have compact resolvent.** -/
theorem IsParallelSymbol.compactResolvent [T2Space X] (h : IsParallelSymbol F F γ)
    (hγ : IsDiracSymbol γ) (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫)
    (hB : ∀ f g, ⟪B f, g⟫ = ⟪f, B g⟫) :
    SpectralFlow.CompactResolvent F.jetValue (F.diracOperator γ B) := by
  refine .of_maximal F.isCompactOperator_jetValue F.injective_jetValue (fun J K => ?_)
    fun p q hpq => ?_
  · rw [h.inner_diracOperator, F.formalAdjoint_eq hs hB]
  · have hw (J : F.jets) : ⟪p, F.diracOperator γ 0 J⟫ = ⟪q - B p, F.jetValue J⟫ := by
      have h1 := hpq J
      rw [F.diracOperator_eq_add, inner_add_right, ← hB] at h1
      rw [inner_sub_left, ← h1, add_sub_cancel_right]
    have h1 := isBoundedCutoff_one T
    have h2 (f : Lp V 2 T.volume) : lpSmul V h1 f = f := Lp.ext <| by
      filter_upwards [coeFn_lpSmul h1 f] with x hx
      rw [hx, one_smul]
    obtain ⟨K, hK⟩ := h.exists_jet_lpSmul hγ hw h1 (.of_compactSpace _)
    refine ⟨K, hK.trans (h2 p), ?_⟩
    have h3 := h.formalAdjoint_of_jetValue_eq hw h1 hK
    rw [F.formalAdjoint_eq hs fun f g => by simp] at h3
    have h4 : T.lpSymbol (fun i => -ContinuousLinearMap.adjoint (γ i)) h1 p = 0 := Lp.ext <| by
      filter_upwards [MetricFrame.coeFn_lpSymbol (γ := fun i => -ContinuousLinearMap.adjoint (γ i))
        h1 p, Lp.coeFn_zero V 2 T.volume] with x hx hx0
      rw [hx, hx0]
      simp [MetricFrame.frameDeriv_fun_const]
    rw [F.diracOperator_eq_add, h3, h4, h2, hK, h2, add_zero, sub_add_cancel]

end FurtherProofs.Orbifold
