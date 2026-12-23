/-
Operators over the cylinders over two slices which are identified.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts

/-!
# Operators over cylinders and identifications

Two closed manifolds with bundles are identified.  Then the operators over the cylinders over them
correspond to each other, with the terms which are carried along.  In particular these operators do
not depend on the gauges.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.sectionEquiv`: the smooth sections of
  the two bundles.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.isLinearTerm_termCongr`: complex
  linear operators over the slices correspond.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.pathOperator_jetEquiv`: the operators
  over the cylinders correspond.
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle.IsIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N' : Type*} [TopologicalSpace N']
  [ChartedSpace H' N'] [IsManifold I' ∞ N'] [T2Space N'] [CompactSpace N'] [MeasurableSpace N']
  [BorelSpace N'] {n : ℕ} {T : MetricFrame I N n} {T' : MetricFrame I' N' n}
  {σ : OpenPartialHomeomorph N' N} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [I'.Boundaryless] [T2Space N'] [CompactSpace N'] [MeasurableSpace N']
  [BorelSpace N'] in
private theorem isSmooth_comp (h : F'.IsIdentification F σ) (hs : σ.source = univ) {v : N → V}
    (hv : F.IsSmooth v) : F'.IsSmooth (v ∘ σ) :=
  isSmooth_iff.2 fun x => (h.isSmoothAt_comp_iff (hs ▸ mem_univ x)).2 (hv.isSmoothAt _)

/-- The smooth sections of two bundles which are identified. -/
def sectionEquiv (h : F'.IsIdentification F σ) (hs : σ.source = univ) (ht : σ.target = univ) :
    SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F' where
  toFun v := .mk F' (v ∘ σ) (h.isSmooth_comp hs v.isSmooth)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := .mk F (v ∘ σ.symm) (h.symm.isSmooth_comp ht v.isSmooth)
  left_inv v := DFunLike.ext _ _ fun y => congrArg v (σ.right_inv (ht ▸ mem_univ y))
  right_inv v := DFunLike.ext _ _ fun x => congrArg v (σ.left_inv (hs ▸ mem_univ x))
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      SmoothSection.inner_def]
    have h1 := h.toIsIdentification.integral_comp (f := fun y => ⟪v y, v y⟫)
      (v.isSmooth.contMDiff_inner v.isSmooth).continuous.aestronglyMeasurable
    rw [hs, ht, setIntegral_univ, setIntegral_univ] at h1
    exact h1

variable (h : F'.IsIdentification F σ) {hs : σ.source = univ} {ht : σ.target = univ}
  (hs' : ((OpenPartialHomeomorph.refl ℝ).prod σ).source = univ)
  (ht' : ((OpenPartialHomeomorph.refl ℝ).prod σ).target = univ)

/-- Square integrable sections over the cylinders as functions of the time. -/
private theorem sliceEquiv_lpEquiv (f : Lp V 2 T.cylinder.volume) :
    F'.sliceEquiv (h.toIsIdentification.cylinder.lpEquiv V hs' ht' f) =
      (completionCongr (h.sectionEquiv hs ht)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (F.sliceEquiv f) := by
  refine ((denseRange_jetValue F.cylinder).comp denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (by fun_prop) (by fun_prop))
      fun w => Lp.ext ?_
  have hw := isJet_smoothJet w
  have h1 := h.cylinder.isSmooth_comp hs' hw.isSmooth
  filter_upwards [h1.coeFn_sliceEquiv ((h.toIsIdentification.cylinder.coeFn_lpEquiv hs' ht' _).trans
    ((h.toIsIdentification.cylinder.ae_comp hw.fst_ae_eq).mono fun p hp => hp (hs' ▸ mem_univ p))),
    hw.isSmooth.coeFn_sliceEquiv hw.fst_ae_eq, ContinuousLinearMap.coeFn_compLpL (p := 2)
      (completionCongr (h.sectionEquiv hs ht)).toContinuousLinearEquiv.toContinuousLinearMap
        (F.sliceEquiv (F.cylinder.jetValue (F.cylinder.smoothJet w)))] with t h2 h3 h4
  refine h2.trans (Eq.trans ?_ ((congrArg _ h3).symm.trans h4.symm))
  exact (completionCongr_coe (h.sectionEquiv hs ht) (hw.isSmooth.path t)).symm

/-- Terms of order zero over the cylinders which correspond to each other. -/
private theorem sliceTerm_lpEquiv
    {c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {c' : ℝ →ᵇ Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    (hc : ∀ t, c' t = termCongr (h.sectionEquiv hs ht) (c t)) (f : Lp V 2 T.cylinder.volume) :
    F'.sliceTerm c' (h.toIsIdentification.cylinder.lpEquiv V hs' ht' f) =
      h.toIsIdentification.cylinder.lpEquiv V hs' ht' (F.sliceTerm c f) := by
  refine F'.sliceEquiv.injective (Lp.ext ?_)
  have h1 := h.sliceEquiv_lpEquiv (hs := hs) (ht := ht) hs' ht'
  have h2 := (completionCongr (h.sectionEquiv hs ht)).toContinuousLinearEquiv.toContinuousLinearMap
    |>.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ))
  have h3 := F'.coeFn_sliceEquiv_sliceTerm c' (h.toIsIdentification.cylinder.lpEquiv V hs' ht' f)
  rw [h1] at h3 ⊢
  filter_upwards [h3, h2 (F.sliceEquiv f), h2 (F.sliceEquiv (F.sliceTerm c f)),
    F.coeFn_sliceEquiv_sliceTerm c f] with t h4 h5 h6 h7
  rw [h4, h5, h6, h7, hc]
  exact termCongr_apply _ _ _

/-- **Complex linear operators** over the slices correspond to such operators. -/
theorem isLinearTerm_termCongr {β : Fin n → V →L[ℝ] V} {hβ : IsParallelSymbol F F β}
    (hβ' : IsParallelSymbol F' F' β) {Y : N → V →L[ℝ] V} {hY : IsComplexField F β Y}
    {Y' : N' → V →L[ℝ] V} (hY' : IsComplexField F' β Y') (hYY : ∀ x, Y' x = Y (σ x))
    {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : hY.IsLinearTerm hβ b) : hY'.IsLinearTerm hβ' (termCongr (h.sectionEquiv hs ht) b) := by
  have h1 (v : SmoothSection F) :
      hY'.sections (h.sectionEquiv hs ht v) = h.sectionEquiv hs ht (hY.sections v) :=
    DFunLike.ext _ _ fun x => congrArg (fun Z : V →L[ℝ] V => Z (v (σ x))) (hYY x)
  have h2 (v : SmoothSection F) :
      hβ'.operator (h.sectionEquiv hs ht v) = h.sectionEquiv hs ht (hβ.operator v) :=
    DFunLike.ext _ _ fun x => (hβ'.operator_apply _ x).trans ((Finset.sum_congr rfl fun i _ =>
      congrArg (β i) (h.deriv_comp (hs ▸ mem_univ x) (v.isSmooth.isDiffAt _) i)).trans
        (hβ.operator_apply v (σ x)).symm)
  have h3 (v w : SmoothSection F) : termCongr (h.sectionEquiv hs ht) b (h.sectionEquiv hs ht v) +
      (h.sectionEquiv hs ht w : Completion (SmoothSection F')) =
        completionCongr (h.sectionEquiv hs ht) (b v + w) := by
    rw [← completionCongr_coe (h.sectionEquiv hs ht) v, termCongr_apply,
      ← completionCongr_coe (h.sectionEquiv hs ht) w, ← map_add]
  intro w
  obtain ⟨v, rfl⟩ := (h.sectionEquiv hs ht).surjective w
  rw [h1, h2, h2, h3, h3, hb]
  generalize b v + (hβ.operator v : Completion (SmoothSection F)) = u
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [hY.term_coe, completionCongr_coe, completionCongr_coe, hY'.term_coe, h1]

variable {V' W : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {G : MetricBundle T.cylinder V'}
  {G' : MetricBundle T'.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W}

omit [T2Space N] [T2Space N'] in
private theorem compLpL_lpEquiv (h : T'.cylinder.IsIdentification T.cylinder
    ((OpenPartialHomeomorph.refl ℝ).prod σ)) {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    (f : Lp X 2 T.cylinder.volume) :
    L.compLpL 2 T'.cylinder.volume (h.lpEquiv X hs' ht' f) =
      h.lpEquiv Y hs' ht' (L.compLpL 2 T.cylinder.volume f) := Lp.ext <| by
  filter_upwards [L.coeFn_compLpL (p := 2) (h.lpEquiv X hs' ht' f), h.coeFn_lpEquiv hs' ht' f,
    h.coeFn_lpEquiv hs' ht' (L.compLpL 2 T.cylinder.volume f),
    h.ae_comp (L.coeFn_compLpL (p := 2) f)] with p h1 h2 h3 h4
  rw [h1, h2, h3]
  exact (h4 (hs' ▸ mem_univ p)).symm

private theorem diracOperator_jetEquiv (hG : G'.IsIdentification G
    ((OpenPartialHomeomorph.refl ℝ).prod σ)) {K : G.jets} {u : ℝ × N → V'} (hK : G.IsJet K.1 u) :
    G'.diracOperator γ 0 (hG.jetEquiv hs' ht' K) =
      hG.toIsIdentification.lpEquiv W hs' ht' (G.diracOperator γ 0 K) := Lp.ext <| by
  filter_upwards [(hG.isJet_jetEquiv hs' ht' hK).coeFn_diracOperator γ,
    hG.toIsIdentification.coeFn_lpEquiv hs' ht' (G.diracOperator γ 0 K),
    hG.toIsIdentification.ae_comp (hK.coeFn_diracOperator γ)] with p h1 h2 h3
  have hp : p ∈ ((OpenPartialHomeomorph.refl ℝ).prod σ).source := hs' ▸ mem_univ p
  rw [h1, h2, Function.comp_apply, h3 hp]
  exact Finset.sum_congr rfl fun i _ => congrArg (γ i) (hG.deriv_comp hp (hK.isSmooth.isDiffAt _) i)

/-- **The operators over the cylinders** correspond to each other. -/
theorem pathOperator_jetEquiv (hG : G'.IsIdentification G ((OpenPartialHomeomorph.refl ℝ).prod σ))
    {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
    {c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {c' : ℝ →ᵇ Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
    (hc : ∀ t, c' t = termCongr (h.sectionEquiv hs ht) (c t)) (K : G.jets) :
    F'.pathOperator G' γ L L' c' (hG.jetEquiv hs' ht' K) =
      hG.toIsIdentification.lpEquiv W hs' ht' (F.pathOperator G γ L L' c K) := by
  refine jets_induction (P := fun K => F'.pathOperator G' γ L L' c' (hG.jetEquiv hs' ht' K) =
    hG.toIsIdentification.lpEquiv W hs' ht' (F.pathOperator G γ L L' c K))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun K u _ hK => ?_) K
  refine (diracOperator_eq_add _).trans (Eq.trans ?_ (congrArg _ (diracOperator_eq_add _).symm))
  refine Eq.trans ?_ (map_add (hG.toIsIdentification.lpEquiv W hs' ht') _ _).symm
  refine congrArg₂ (· + ·) (diracOperator_jetEquiv hs' ht' hG hK) ?_
  have h1 := hG.jetValue_jetEquiv hs' ht' K
  refine Eq.trans ?_ (compLpL_lpEquiv hs' ht' hG.toIsIdentification L' _)
  refine congrArg (L'.compLpL 2 _) (Eq.trans ?_ (h.sliceTerm_lpEquiv hs' ht' hc _))
  refine congrArg (F'.sliceTerm c') ?_
  exact (congrArg (L.compLpL 2 _) h1).trans (compLpL_lpEquiv hs' ht' hG.toIsIdentification L _)

end FurtherProofs.InstantonKnot.MetricBundle.IsIdentification
