/-
Fields of complex structures over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts

/-!
# Fields of complex structures over a cylinder

A field of complex structures on the fibres of a bundle over a closed manifold acts on sections over
the cylinder, also if the fibres over the cylinder are written differently, for example one-forms as
a function and a one-form on the slice.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexField.coeFn_lpI`: the structure on square integrable
  sections.
* `FurtherProofs.InstantonKnot.IsComplexField.exists_lineStructure`: the operators over the
  cylinder are complex linear if their slice terms are.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Fields of maps of the fibres which are written differently. -/
theorem ae_eq_of_compLpL {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : V ≃L[ℝ] W} {Y : X → W →L[ℝ] W} {f g : Lp V 2 μ} {g' : Lp W 2 μ}
    (hg : ρ.compLpL μ 2 g = g') (h : g' =ᵐ[μ] fun p => Y p (ρ.compLpL μ 2 f p)) :
    g =ᵐ[μ] fun p => ρ.symm (Y p (ρ (f p))) := by
  subst hg
  filter_upwards [h, ρ.coeFn_compLpL μ 2 g, ρ.coeFn_compLpL μ 2 f] with p h1 h2 h3
  rw [ρ.eq_symm_apply, ← h2, h1, h3]

/-- Fields of maps of the fibres which are written differently act on functions. -/
theorem coeFn_compLpL_conj {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : V ≃L[ℝ] W} {Y : X → W →L[ℝ] W} {K : Lp W 2 μ →L[ℝ] Lp W 2 μ}
    (hK : ∀ f, K f =ᵐ[μ] fun p => Y p (f p)) (f : Lp V 2 μ) :
    ((ρ.compLpL μ 2).symm.toContinuousLinearMap ∘L K ∘L (ρ.compLpL μ 2).toContinuousLinearMap) f
      =ᵐ[μ] fun p => ρ.symm (Y p (ρ (f p))) :=
  ae_eq_of_compLpL ((ρ.compLpL μ 2).apply_symm_apply _) (hK _)

/-- Operators which are carried to complex linear ones. -/
theorem comp_conj {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Φ : E ≃L[ℝ] G} {S : F ≃L[ℝ] H} {J : G →L[ℝ] G}
    {K : H →L[ℝ] H} {D : E →L[ℝ] F} {D' : G →L[ℝ] H} (h : ∀ u, D' (Φ u) = S (D u))
    (h' : ∀ v, D' (J v) = K (D' v)) :
    D ∘L (Φ.symm.toContinuousLinearMap ∘L J ∘L Φ.toContinuousLinearMap) =
      (S.symm.toContinuousLinearMap ∘L K ∘L S.toContinuousLinearMap) ∘L D :=
  ContinuousLinearMap.ext fun u => S.injective <| by simp [← h, h']

namespace IsComplexField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle T V} {F' : MetricBundle T.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {β : Fin n → V →L[ℝ] V} {Y : N → V →L[ℝ] V} {ρ : V' ≃L[ℝ] V}
  {σ : W ≃L[ℝ] V} (hY : IsComplexField F β Y)

/-- **The complex structure of the square integrable sections** acts on the fibres. -/
theorem coeFn_lpI (f : Lp V 2 T.cylinder.volume) :
    hY.lpI f =ᵐ[T.cylinder.volume] fun p => Y p.2 (f p) := by
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 (F.cylinder.denseRange_jetValue f)
  choose K hK using hg
  obtain rfl : (fun m => F.cylinder.jetValue (K m)) = g := funext hK
  have h2 := (hY.lpI.continuous.tendsto f).comp hlim
  obtain ⟨a, ha, h3⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  obtain ⟨b, hb, h4⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h2.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h3, h4, ae_all_iff.2 fun m => hY.coeFn_jetValue_jetsI (K m)] with p h5 h6 h7
  refine tendsto_nhds_unique h6 ((((Y p.2).continuous.tendsto _).comp
    (h5.comp hb.tendsto_atTop)).congr fun m => ?_)
  exact (h7 _).symm.trans (congrArg (fun f : Lp V 2 T.cylinder.volume => f p)
    (hY.jetValue_jetsI (K _)))

/-- Sections over the cylinder as paths of sections. -/
private theorem exists_pathSections (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel F.cylinder F' ρ.symm.toContinuousLinearMap)
    (hγ : ∀ i p, σ (γ i p) = cylinderSymbol β i (ρ p)) :
    ∃ Φ : F'.jets ≃L[ℝ] F.cylinder.jets,
      (∀ u, F.cylinder.jetValue (Φ u) = ρ.compLpL T.cylinder.volume 2 (F'.jetValue u)) ∧
      ∀ b u, F.evolution β b (Φ u) =
        σ.compLpL T.cylinder.volume 2 (F.pathOperator F' γ ρ σ.symm b u) := by
  borelize N
  have h := MetricBundle.exists_evolution_eq (Ψ := T.cylinderEnd 1 (one_mul 1)) (F := F) (F' := F')
    (γ := γ) (β := β) (ρ := ρ) (σ := σ) hρ hρ' hγ
  exact h.imp fun Φ hΦ => hΦ.2

/-- **The complex structures over a cylinder**: the operators over the cylinder are complex linear
if those over the slices are. -/
theorem exists_lineStructure (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel F.cylinder F' ρ.symm.toContinuousLinearMap)
    (hγ : ∀ i p, σ (γ i p) = cylinderSymbol β i (ρ p)) :
    ∃ (A : F'.jets →L[ℝ] F'.jets)
      (A' : Lp W 2 T.cylinder.volume →L[ℝ] Lp W 2 T.cylinder.volume),
      (∀ u, F'.jetValue (A u) =ᵐ[T.cylinder.volume] fun p =>
        ρ.symm (Y p.2 (ρ (F'.jetValue u p)))) ∧
      (∀ f, A' f =ᵐ[T.cylinder.volume] fun p => σ.symm (Y p.2 (σ (f p)))) ∧
      ∀ b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F), hY.IsLinearTerm h b →
        F.pathOperator F' γ ρ σ.symm (.const ℝ b) ∘L A =
          A' ∘L F.pathOperator F' γ ρ σ.symm (.const ℝ b) := by
  obtain ⟨Φ, h1, h2⟩ := exists_pathSections hρ hρ' hγ
  refine ⟨Φ.symm.toContinuousLinearMap ∘L hY.jetsI ∘L Φ.toContinuousLinearMap,
    (σ.compLpL T.cylinder.volume 2).symm.toContinuousLinearMap ∘L hY.lpI ∘L
      (σ.compLpL T.cylinder.volume 2).toContinuousLinearMap, fun u => ?_,
    coeFn_compLpL_conj hY.coeFn_lpI, fun b hb => comp_conj (h2 (.const ℝ b))
      (hY.evolution_jetsI h hs hcl (b := .const ℝ b) fun _ => hb)⟩
  have h3 := hY.coeFn_jetValue_jetsI (Φ u)
  rw [h1] at h3
  refine ae_eq_of_compLpL (Y := fun p => Y p.2)
    (g' := F.cylinder.jetValue (hY.jetsI (Φ u))) ?_ h3
  exact (h1 _).symm.trans (congrArg F.cylinder.jetValue (Φ.apply_symm_apply _))

end IsComplexField

end FurtherProofs.InstantonKnot
