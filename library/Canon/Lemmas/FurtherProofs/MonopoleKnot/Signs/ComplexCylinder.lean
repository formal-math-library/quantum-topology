/-
Complex linear operators over a cylinder in a given frame of the fibres.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCongr
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts

/-!
# Complex structures over a cylinder

A complex structure of the fibres of a bundle over a closed manifold which commutes with the symbol
acts on sections over the cylinder.  The fibres over the cylinder may be written differently, for
example one-forms as a function and a one-form on the slice.

## Main result

* `FurtherProofs.InstantonKnot.IsComplexField.exists_jetMap`: the operators over the cylinder are
  complex linear if their slice terms are.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Maps of the fibres which are intertwined. -/
private theorem compLpL_comm {X : Type*} [MeasurableSpace X] {μ : Measure X} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : V ≃L[ℝ] W} {y : W →L[ℝ] W} {z : V →L[ℝ] V} (h : ∀ p, ρ (z p) = y (ρ p)) (f : Lp V 2 μ) :
    ρ.compLpL μ 2 (z.compLpL 2 μ f) = y.compLpL 2 μ (ρ.compLpL μ 2 f) := Lp.ext <| by
  filter_upwards [ρ.coeFn_compLpL μ 2 (z.compLpL 2 μ f), z.coeFn_compLpL (p := 2) f,
    y.coeFn_compLpL (p := 2) (ρ.compLpL μ 2 f), ρ.coeFn_compLpL μ 2 f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V} {y : V →L[ℝ] V}

/-- The complex structure of the square integrable sections if it is the same at all points. -/
private theorem IsComplexField.lpI_eq (hY : IsComplexField F β fun _ => y) :
    hY.lpI = y.compLpL 2 T.cylinder.volume := ContinuousLinearMap.ext fun f =>
  F.cylinder.denseRange_jetValue.induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) fun K =>
    (hY.jetValue_jetsI K).symm.trans (Lp.ext ((hY.coeFn_jetValue_jetsI K).trans
      (y.coeFn_compLpL (p := 2) _).symm))

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle T V} {F' : MetricBundle T.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {β : Fin n → V →L[ℝ] V} {ρ : V' ≃L[ℝ] V} {σ : W ≃L[ℝ] V}
  {y : V →L[ℝ] V} {y' : V' →L[ℝ] V'} {z : W →L[ℝ] W}

/-- **The complex structures over a cylinder**: the operators over the cylinder are complex linear
if those over the slices are. -/
theorem IsComplexField.exists_jetMap (hY : IsComplexField F β fun _ => y)
    (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel F.cylinder F' ρ.symm.toContinuousLinearMap)
    (hγ : ∀ i p, σ (γ i p) = cylinderSymbol β i (ρ p)) (hy : ∀ p, ρ (y' p) = y (ρ p))
    (hz : ∀ p, σ (z p) = y (σ p)) : ∃ A : F'.jets →L[ℝ] F'.jets,
      (∀ u, F'.jetValue (A u) = y'.compLpL 2 T.cylinder.volume (F'.jetValue u)) ∧
      ∀ b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
        (∀ t, hY.IsLinearTerm h (b t)) → ∀ u, F.pathOperator F' γ ρ σ.symm b (A u) =
          z.compLpL 2 T.cylinder.volume (F.pathOperator F' γ ρ σ.symm b u) := by
  borelize N
  refine (MetricBundle.exists_evolution_eq (Ψ := T.cylinderEnd 1 (one_mul 1)) (F := F) (F' := F')
    (γ := γ) (β := β) (ρ := ρ) (σ := σ) hρ hρ' hγ).elim fun Φ hΦ => ?_
  have h1 := hΦ.2.1
  have h2 := hΦ.2.2
  have h3 (u : F'.jets) : Φ (Φ.symm (hY.jetsI (Φ u))) = hY.jetsI (Φ u) := Φ.apply_symm_apply _
  refine ⟨Φ.symm.toContinuousLinearMap ∘L hY.jetsI ∘L Φ.toContinuousLinearMap, fun u => ?_,
    fun b hb u => ?_⟩
  · refine (ρ.compLpL T.cylinder.volume 2).injective ?_
    refine (h1 _).symm.trans ((congrArg F.cylinder.jetValue (h3 u)).trans
      ((hY.jetValue_jetsI _).trans ((DFunLike.congr_fun hY.lpI_eq _).trans
        ((congrArg _ (h1 u)).trans (compLpL_comm hy _).symm))))
  · refine (σ.compLpL T.cylinder.volume 2).injective ?_
    refine (h2 _ _).symm.trans ((congrArg (F.evolution β b) (h3 u)).trans
      ((hY.evolution_jetsI h hs hcl hb _).trans
        ((DFunLike.congr_fun hY.lpI_eq _).trans
          ((congrArg _ (h2 _ u)).trans (compLpL_comm hz _).symm))))

end FurtherProofs.InstantonKnot
