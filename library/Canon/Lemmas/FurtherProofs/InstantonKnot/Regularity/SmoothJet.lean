/-
Solutions of class `L²_1` of equations of Dirac type with smooth right sides.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# Smooth solutions of equations of Dirac type

A section of class `L²_1` whose image under an operator of Dirac type is smooth is smooth itself.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.finrank_eq`: the dimension of the model space.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isJet`: smoothness.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The model space has the dimension of the frame. -/
theorem MetricFrame.finrank_eq [Nonempty M] (T : MetricFrame I M n) : finrank ℝ E = n := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let b : Basis (Fin n) ℝ E := (T.isLocalFrameOn _).toBasisAt (T.mem_source_index x)
  simpa using finrank_eq_card_basis b

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {κ : M → W} {J : F.jets}

/-- **Solutions with smooth right sides are smooth.** -/
theorem IsParallelSymbol.exists_isJet (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hE : finrank ℝ E = 4) (hκ : F'.IsSmooth κ) (hJ : F.diracOperator γ 0 J =ᵐ[T.volume] κ) :
    ∃ w, F.IsJet J.1 w ∧ ∀ x, ∑ i, γ i (F.deriv i w x) = κ x := by
  have h1 := MetricBundle.isLocalJet_jet J
  have h2 : ∀ᵐ x ∂T.volume, ∑ i, γ i (F.jetGradient J x i) = κ x := by
    filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := γ) J, hJ] with x h2 h3
    rw [← h2, h3]
  obtain ⟨w, hw, hJw⟩ := h1.exists_isSmooth hE h hγ (Z := 0) (q := 0) (κ := κ)
    (fun x u _ => MetricBundle.isSmooth_zero.isSmoothAt x)
    ⟨fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩ (by simpa using h2) fun m _ => hκ.memLoc _
  have h3 := (h1.congr hJw (ae_eq_refl _)).ae_eq hw.isLocalJet
  refine ⟨w, ⟨hw, hJw, h3⟩, fun x => ?_⟩
  have h4 := (isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hw)
  simp only [ContinuousLinearMap.coe_coe, symbolMap_apply] at h4
  refine MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => h4.isSmoothAt x)
    (fun x _ => hκ.isSmoothAt x) ?_ (mem_univ x)
  filter_upwards [h2, h3] with x h5 h6 _
  rw [← h5, h6]
  rfl

end FurtherProofs.InstantonKnot
