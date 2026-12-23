/-
Sections of a sum of two bundles are cut in a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Sums

/-!
# Sums of bundles and necks

A section of a sum of two bundles is a pair of sections.  In a neck both are cut in the same way.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

section Lp

variable (W W')

/-- The inclusion of the first part. -/
def lpInl : W →L[ℝ] WithLp 2 (W × W') :=
  (prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap ∘L .inl ℝ W W'

/-- The inclusion of the second part. -/
def lpInr : W' →L[ℝ] WithLp 2 (W × W') :=
  (prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap ∘L .inr ℝ W W'

variable {W W'} {μ : Measure M}

theorem lpInl_add_lpInr (p : WithLp 2 (W × W')) :
    lpInl W W' p.fst + lpInr W W' p.snd = p :=
  ofLp_injective 2 (Prod.ext (add_zero p.fst) (zero_add p.snd))

variable (W W' μ)

/-- Square-integrable pairs are pairs of square-integrable functions. -/
def lpProd : Lp (WithLp 2 (W × W')) 2 μ ≃L[ℝ] Lp W 2 μ × Lp W' 2 μ :=
  .equivOfInverse (((fstL 2 ℝ W W').compLpL 2 μ).prod ((sndL 2 ℝ W W').compLpL 2 μ))
    (((lpInl W W').compLpL 2 μ).coprod ((lpInr W W').compLpL 2 μ))
    (fun f => Lp.ext <| by
      filter_upwards [Lp.coeFn_add ((lpInl W W').compLpL 2 μ ((fstL 2 ℝ W W').compLpL 2 μ f))
        ((lpInr W W').compLpL 2 μ ((sndL 2 ℝ W W').compLpL 2 μ f)),
        (lpInl W W').coeFn_compLpL (p := 2) ((fstL 2 ℝ W W').compLpL 2 μ f),
        (lpInr W W').coeFn_compLpL (p := 2) ((sndL 2 ℝ W W').compLpL 2 μ f),
        (fstL 2 ℝ W W').coeFn_compLpL (p := 2) f, (sndL 2 ℝ W W').coeFn_compLpL (p := 2) f]
        with x h1 h2 h3 h4 h5
      refine h1.trans ((congrArg₂ (· + ·) (h2.trans (congrArg _ h4)) (h3.trans
        (congrArg _ h5))).trans (lpInl_add_lpInr (f x)))) fun f => by
      have h1 := Lp.coeFn_add ((lpInl W W').compLpL 2 μ f.1) ((lpInr W W').compLpL 2 μ f.2)
      have h2 := (lpInl W W').coeFn_compLpL (p := 2) f.1
      have h3 := (lpInr W W').coeFn_compLpL (p := 2) f.2
      refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
      · filter_upwards [(fstL 2 ℝ W W').coeFn_compLpL (p := 2)
          ((lpInl W W').compLpL 2 μ f.1 + (lpInr W W').compLpL 2 μ f.2), h1, h2, h3]
          with x h h1 h2 h3
        refine h.trans ?_
        rw [h1, Pi.add_apply, h2, h3]
        exact add_zero _
      · filter_upwards [(sndL 2 ℝ W W').coeFn_compLpL (p := 2)
          ((lpInl W W').compLpL 2 μ f.1 + (lpInr W W').compLpL 2 μ f.2), h1, h2, h3]
          with x h h1 h2 h3
        refine h.trans ?_
        rw [h1, Pi.add_apply, h2, h3]
        exact zero_add _

end Lp

variable {F : MetricBundle T V} {F' : MetricBundle T V'}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] in
theorem isParallel_lpInl : IsParallel F (F.prod F') (lpInl V V').toLinearMap :=
  IsParallel.toLp_prod ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] in
theorem isParallel_lpInr : IsParallel F' (F.prod F') (lpInr V V').toLinearMap :=
  IsParallel.toLp_prod ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

namespace MetricBundle

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

variable (F F') in
/-- Sections of class `L²_1` of a sum are pairs of such sections. -/
def prodJets : (F.prod F').jets ≃L[ℝ] F.jets × F'.jets :=
  .equivOfInverse ((mapJets isParallel_fstL).prod (mapJets isParallel_sndL))
    ((mapJets isParallel_lpInl).coprod (mapJets isParallel_lpInr))
    (fun J => (F.prod F').injective_jetValue
      ((lpProd V V' T.volume).symm_apply_apply ((F.prod F').jetValue J)))
    fun J => by
      have h := Prod.ext_iff.1 ((lpProd V V' T.volume).apply_symm_apply
        (F.jetValue J.1, F'.jetValue J.2))
      exact Prod.ext (F.injective_jetValue h.1) (F'.injective_jetValue h.2)

end MetricBundle

section Cut

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  [IsManifold I₁ ∞ N₁] [MeasurableSpace N₁] [BorelSpace N₁] [BoundarylessManifold I₁ N₁]
  [SigmaCompactSpace N₁] [T2Space N₁] {T₁ : MetricFrame I₁ N₁ n} {j : OpenPartialHomeomorph N₁ M}
  {δ : ℝ} {χ : N₁ → ℝ} {χ' : M → ℝ} {F₁ : MetricBundle T₁ V} {F₁' : MetricBundle T₁ V'}

/-- Parallel maps commute with cutting off. -/
theorem MetricFrame.IsSharedCutoff.cutJets_mapJets (h : T₁.IsSharedCutoff T j δ χ χ')
    (hF : F₁.IsIdentification F j) (hF' : F₁'.IsIdentification F' j) {L : V →L[ℝ] V'}
    (hL : IsParallel F F' L.toLinearMap) (hL₁ : IsParallel F₁ F₁' L.toLinearMap) (J : F.jets) :
    h.cutJets hF' (MetricBundle.mapJets hL J) = MetricBundle.mapJets hL₁ (h.cutJets hF J) := by
  refine F₁'.injective_jetValue ?_
  rw [h.jetValue_cutJets, MetricBundle.jetValue_mapJets, MetricBundle.jetValue_mapJets,
    h.jetValue_cutJets, h.cutLp_compLpL]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  [IsManifold I₂ ∞ N₂] [MeasurableSpace N₂] [BorelSpace N₂] [BoundarylessManifold I₂ N₂]
  [SigmaCompactSpace N₂] [T2Space N₂] {T₂ : MetricFrame I₂ N₂ n} {s₁ : N₁ → ℝ} {s₂ : N₂ → ℝ} {r : ℝ}
  {F₂ : MetricBundle T₂ V} {F₂' : MetricBundle T₂ V'}

/-- **Pairs of sections are cut in a neck** part by part. -/
theorem LongNeck.isCarried_pieces_prod (X : LongNeck T₁ s₁ T₂ s₂ T r)
    (h₁ : F₁.IsIdentification F X.left) (h₂ : F₂.IsIdentification F X.right)
    (h₁' : F₁'.IsIdentification F' X.left) (h₂' : F₂'.IsIdentification F' X.right) :
    (X.pieces (WithLp 2 (W × W')) (h₁.prod h₁') (h₂.prod h₂')).IsCarried
      ((X.pieces W h₁ h₂).beside (X.pieces W' h₁' h₂')) (MetricBundle.prodJets F F')
        (lpProd W W' T.volume)
        ((MetricBundle.prodJets F₁ F₁').prodCongr (MetricBundle.prodJets F₂ F₂'))
          ((lpProd W W' T₁.volume).prodCongr (lpProd W W' T₂.volume)) where
  cut J := Prod.ext
    (Prod.ext (X.isSharedCutoff.cutJets_mapJets (h₁.prod h₁') h₁ isParallel_fstL isParallel_fstL J)
      (X.isSharedCutoff.cutJets_mapJets (h₁.prod h₁') h₁' isParallel_sndL isParallel_sndL J))
    (Prod.ext
      (X.swap.isSharedCutoff.cutJets_mapJets (h₂.prod h₂') h₂ isParallel_fstL isParallel_fstL J)
      (X.swap.isSharedCutoff.cutJets_mapJets (h₂.prod h₂') h₂' isParallel_sndL isParallel_sndL J))
  cutF f := Prod.ext
    (Prod.ext (X.isSharedCutoff.cutLp_compLpL _ f) (X.isSharedCutoff.cutLp_compLpL _ f))
    (Prod.ext (X.swap.isSharedCutoff.cutLp_compLpL _ f) (X.swap.isSharedCutoff.cutLp_compLpL _ f))
  glue J := by
    have h := X.isSharedCutoff.symm
    have h' := X.swap.isSharedCutoff.symm
    refine Prod.ext ?_ ?_
    · have e := map_add (MetricBundle.mapJets (isParallel_fstL (F := F) (F' := F')))
        (h.cutJets (h₁.prod h₁').symm J.1) (h'.cutJets (h₂.prod h₂').symm J.2)
      refine Eq.trans ?_ e.symm
      exact congrArg₂ (· + ·)
        (h.cutJets_mapJets (h₁.prod h₁').symm h₁.symm isParallel_fstL isParallel_fstL J.1)
        (h'.cutJets_mapJets (h₂.prod h₂').symm h₂.symm isParallel_fstL isParallel_fstL J.2)
    · have e := map_add (MetricBundle.mapJets (isParallel_sndL (F := F) (F' := F')))
        (h.cutJets (h₁.prod h₁').symm J.1) (h'.cutJets (h₂.prod h₂').symm J.2)
      refine Eq.trans ?_ e.symm
      exact congrArg₂ (· + ·)
        (h.cutJets_mapJets (h₁.prod h₁').symm h₁'.symm isParallel_sndL isParallel_sndL J.1)
        (h'.cutJets_mapJets (h₂.prod h₂').symm h₂'.symm isParallel_sndL isParallel_sndL J.2)
  glueF f := by
    have h := X.isSharedCutoff.symm
    have h' := X.swap.isSharedCutoff.symm
    refine Prod.ext ?_ ?_
    · have e := map_add ((fstL 2 ℝ W W').compLpL 2 T.volume) (h.cutLp _ f.1) (h'.cutLp _ f.2)
      exact (congrArg₂ (· + ·) (h.cutLp_compLpL _ f.1) (h'.cutLp_compLpL _ f.2)).trans e.symm
    · have e := map_add ((sndL 2 ℝ W W').compLpL 2 T.volume) (h.cutLp _ f.1) (h'.cutLp _ f.2)
      exact (congrArg₂ (· + ·) (h.cutLp_compLpL _ f.1) (h'.cutLp_compLpL _ f.2)).trans e.symm

end Cut

end FurtherProofs.InstantonKnot
