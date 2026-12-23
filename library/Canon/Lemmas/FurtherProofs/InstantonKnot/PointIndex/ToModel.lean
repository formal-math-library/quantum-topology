/-
Operators on the sections of a bundle near a point and over a model.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Homotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Chart
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Exchange

/-!
# Operators near a point and over a model

Let a chart identify an open set in the domain of a gauge with an open set in a framed manifold, the
model.  An operator of first order on the sections of a bundle and one over the model with the same
symbol agree near the point up to terms of order zero.  So cutting off and carrying sections to the
model carries one operator to the other one, up to a compact operator.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.cutField`: the terms of order zero which arise.

## Main results

* `FurtherProofs.InstantonKnot.carries_toModel`: from the manifold to the model.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (diracOperator coeFn_diracOperator_zero diracOperator_eq_add lpSmul
  coeFn_lpSmul injective_jetValue)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {e : Fin n → (x : X) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {c : OpenPartialHomeomorph X (T.piece k)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {φ : X → ℝ}

/-- A continuous map on the target of a chart, cut off in its source. -/
private theorem continuous_smul_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {c : OpenPartialHomeomorph X Y} {φ : X → ℝ}
    (hφ : Continuous φ) (hφs : tsupport φ ⊆ c.source) {A : Y → Z} (hA : Continuous A) :
    Continuous fun y => φ y • A (c y) :=
  continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact hφ.continuousAt.smul (hA.continuousAt.comp (c.continuousAt (hφs hx)))
    · refine (continuousAt_const (y := (0 : Z))).congr ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- A continuous field of linear maps with compact support is bounded. -/
private theorem memLp_top_of_forall_continuous {X V Z : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {φ : X → ℝ} (hφ : HasCompactSupport φ) {f : X → V →L[ℝ] Z}
    (hf : ∀ v, Continuous fun y => f y v) (h0 : ∀ y ∉ tsupport φ, f y = 0) : MemLp f ∞ μ :=
  (continuous_clm_apply.2 hf).memLp_top_of_hasCompactSupport (.intro hφ h0) μ

namespace MetricBundle

/-- The terms of order zero which arise when sections are read in a gauge and cut off. -/
def cutField (F : MetricBundle T V) (e : Fin n → (x : X) → TangentSpace I x)
    (c : OpenPartialHomeomorph X (T.piece k)) (φ : X → ℝ) (s : ℝ) (y : X) :
    V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
    .pi fun i => frameDeriv e i φ y • .id ℝ V + s • φ y • F.piecePotential k i (c y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X] in
theorem cutField_apply (F : MetricBundle T V) (s : ℝ) (y : X) (v : V) (i : Fin n) :
    F.cutField e c φ s y v i =
      frameDeriv e i φ y • v + s • φ y • F.piecePotential k i (c y) v := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X] in
theorem cutField_eq_zero (F : MetricBundle T V) {y : X} (hy : y ∉ tsupport φ) (s : ℝ) :
    F.cutField e c φ s y = 0 := by
  ext v i
  rw [cutField_apply, frameDeriv_eq_zero_of_notMem_tsupport e i hy,
    image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul, smul_zero, add_zero]
  rfl

theorem memLp_cutField [T2Space X] [MeasurableSpace X] [BorelSpace X] (F : MetricBundle T V)
    (he : IsLocalFrameOn I E ∞ e univ) (hφ : IsBoundedCutoff e φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ c.source) (s : ℝ) : MemLp (F.cutField e c φ s) ∞ (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 (i : Fin n) : Continuous (frameDeriv e i φ) := continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hφ.contMDiff (by simp)
  have h2 (i : Fin n) (v : V) : Continuous fun y => φ y • F.piecePotential k i (c y) v :=
    continuous_smul_comp hφ.contMDiff.continuous hφs
      ((F.contMDiff_piecePotential k i).continuous.clm_apply continuous_const)
  refine memLp_top_of_forall_continuous hφc (fun v => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_)) fun y hy => F.cutField_eq_zero hy s
  exact ((h1 i).smul continuous_const).add ((h2 i v).const_smul s)

end MetricBundle

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {D : F.jets →L[ℝ] Lp W 2 T.volume} {β : X → V →L[ℝ] W}

/-- A cut-off which is `1` where it matters does not change a product. -/
private theorem fieldMulL_toModel_lpSmul (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {B : X → V →L[ℝ] Z}
    (hB : MemLp B ∞ (frameVolume e)) {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ)
    (h : ∀ y ∈ c.source, B y = 0 ∨ θ (c y) = 1) (f : Lp V 2 T.volume) :
    fieldMulL (frameVolume e) B hB (F.toModel hc (lpSmul V hθ f)) =
      fieldMulL (frameVolume e) B hB (F.toModel hc f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hB (F.toModel hc (lpSmul V hθ f)),
    coeFn_fieldMulL hB (F.toModel hc f), F.coeFn_toModel hc (lpSmul V hθ f), F.coeFn_toModel hc f,
    MetricBundle.ae_comp_chart hc (coeFn_lpSmul hθ f)] with y h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4]
  by_cases hy : y ∈ c.source
  · rw [indicator_of_mem hy, indicator_of_mem hy, MetricBundle.read, h5 hy]
    rcases h y hy with h0 | h0
    · rw [h0, zero_apply, zero_apply]
    · rw [h0, one_smul, MetricBundle.read]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]

/-- Parallel symbols commute with reading sections over the model. -/
private theorem symbolMap_toModel (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hF : IsParallelSymbol F F' γ) (g : Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume) :
    (symbolMap γ).compLpL 2 (frameVolume e) (F.forms.toModel hc g) =
      F'.toModel hc ((symbolMap γ).compLpL 2 T.volume g) := by
  refine Lp.ext ?_
  filter_upwards [(symbolMap γ).coeFn_compLp (F.forms.toModel hc g), F.forms.coeFn_toModel hc g,
    F'.coeFn_toModel hc ((symbolMap γ).compLpL 2 T.volume g),
    MetricBundle.ae_comp_chart hc ((symbolMap γ).coeFn_compLp g)] with y h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2]
  by_cases hy : y ∈ c.source
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    exact ((isParallelSymbol_iff.1 hF).turn (c y).2 (g (c y))).symm.trans
      (congrArg (F'.turn k (c y)) (h4 hy).symm)
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, map_zero]

omit [BoundarylessManifold I X] [SigmaCompactSpace X] in
/-- Symbols commute with cut-offs. -/
theorem symbolMap_lpSmul (hφ : IsBoundedCutoff e φ)
    (g : Lp (PiLp 2 fun _ : Fin n => V) 2 (frameVolume e)) :
    (symbolMap γ).compLpL 2 (frameVolume e) (lpSmul _ hφ g) =
      lpSmul W hφ ((symbolMap γ).compLpL 2 (frameVolume e) g) := by
  refine Lp.ext ?_
  filter_upwards [(symbolMap γ).coeFn_compLp (lpSmul _ hφ g), coeFn_lpSmul hφ g,
    coeFn_lpSmul hφ ((symbolMap γ).compLpL 2 (frameVolume e) g), (symbolMap γ).coeFn_compLp g]
    with y h1 h2 h3 h4
  exact h1.trans (((congrArg _ h2).trans (map_smul _ _ _)).trans
    ((congrArg _ h4.symm).trans h3.symm))

variable [T2Space M] [T2Space X]

/-- The image of a section of class `L²_1` over the model. -/
private theorem exists_jet_toModel (he : IsLocalFrameOn I E ∞ e univ)
    (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hφ : IsBoundedCutoff e φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ c.source)
    (J : F.jets) : ∃ J' : ↥(frameSobolevJets V he), J'.1 =ᵐ[frameVolume e] fun y =>
      (lpSmul V hφ (F.toModel hc (F.jetValue J)) y,
        ((lpSmul _ hφ (F.forms.toModel hc (F.jetGradient J)) + fieldMulL (frameVolume e) _
          (F.memLp_cutField he hφ hφc hφs (-1)) (F.toModel hc (F.jetValue J)) :
            Lp (PiLp 2 fun _ : Fin n => V) 2 (frameVolume e)) y).ofLp) := by
  have := T.sigmaCompactSpace_piece k
  have := isLocallyFiniteMeasure_frameVolume (T.isLocalFrameOn_gaugeFrame k)
  set f := F.toModel hc (F.jetValue J)
  set g := F.forms.toModel hc (F.jetGradient J)
  set a := fieldMulL (frameVolume e) _ (F.memLp_cutField he hφ hφc hφs (-1)) f
  have h1 : MemLp (fun y => (lpSmul V hφ f y, ((lpSmul _ hφ g + a :
      Lp (PiLp 2 fun _ : Fin n => V) 2 (frameVolume e)) y).ofLp)) 2 (frameVolume e) :=
    memLp_prod_iff.2 ⟨Lp.memLp _, memLp_pi_iff.2 fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i).comp_memLp' (Lp.memLp _)⟩
  refine ⟨⟨h1.toLp, fun i => ?_⟩, h1.coeFn_toLp⟩
  refine (hc.isWeakFrameDeriv_cut (he' := he) hφ.contMDiff hφs i (F.isWeakFrameDeriv_read J k i)
    ((F.memLp_read k (Lp.memLp _)).locallyIntegrable (by norm_num))).congr ?_ ?_
  · filter_upwards [h1.coeFn_toLp, F.coeFn_toModel hc (F.jetValue J), coeFn_lpSmul hφ f]
      with y h2 h3 h4
    rw [h2]
    refine Eq.trans ?_ h4.symm
    rw [h3]
    by_cases hy : y ∈ c.source
    · rw [indicator_of_mem hy]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hφs h), zero_smul, zero_smul]
  · filter_upwards [h1.coeFn_toLp, F.coeFn_toModel hc (F.jetValue J),
      F.forms.coeFn_toModel hc (F.jetGradient J), Lp.coeFn_add (lpSmul _ hφ g) a, coeFn_lpSmul hφ g,
      coeFn_fieldMulL (F.memLp_cutField he hφ hφc hφs (-1)) f] with y h2 h3 h4 h5 h6 h7
    rw [h2]
    change _ = (lpSmul _ hφ g + a : Lp (PiLp 2 fun _ : Fin n => V) 2 (frameVolume e)) y i
    rw [h5, Pi.add_apply, h6, h7, h3, h4, PiLp.add_apply, F.cutField_apply]
    by_cases hy : y ∈ c.source
    · rw [indicator_of_mem hy, indicator_of_mem hy, neg_one_smul, smul_sub, PiLp.smul_apply]
      abel
    · have hy' : y ∉ tsupport φ := fun h => hy (hφs h)
      simp [image_eq_zero_of_notMem_tsupport hy', frameDeriv_eq_zero_of_notMem_tsupport e i hy']

/-- **Operators near a point and over the model**: sections are carried to the model. -/
theorem carries_toModel (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hF : IsParallelSymbol F F' γ) (hφ : IsBoundedCutoff e φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ c.source) (hD : F.IsLowerTerm (D - F.diracOperator γ 0))
    (hβ : MemLp β ∞ (frameVolume e)) :
    Carries F.jetValue (jetValue he V) (lpSmul V hφ ∘L F.toModel hc) D
      (diracOperator he γ (fieldMulL (frameVolume e) β hβ)) (lpSmul W hφ ∘L F'.toModel hc) := by
  have := completeSpace_frameSobolevJets (V := V) he
  have hK : IsCompact (Subtype.val '' (c '' tsupport φ) : Set M) :=
    (hφc.isCompact.image_of_continuousOn (c.continuousOn.mono hφs)).image continuous_subtype_val
  obtain ⟨θ, hθ, hθc, hθ1⟩ := T.exists_isBoundedCutoff hK
  have h1 (y : X) (hy : y ∈ tsupport φ) : θ (c y) = 1 :=
    (hθ1 _ (mem_image_of_mem _ (mem_image_of_mem _ hy))).self_of_nhds
  set a := fieldMulL (frameVolume e) _ (F.memLp_cutField he hφ hφc hφs (-1))
  set b := fieldMulL (frameVolume e) β hβ
  set Q := (symbolMap γ).compLpL 2 (frameVolume e) ∘L a + b ∘L lpSmul V hφ
  have hQ (f : Lp V 2 T.volume) : Q (F.toModel hc (lpSmul V hθ f)) = Q (F.toModel hc f) :=
    congrArg₂ (fun u v => (symbolMap γ).compLpL 2 (frameVolume e) u + b v)
      (fieldMulL_toModel_lpSmul hc _ hθ (fun y _ => (em (y ∈ tsupport φ)).elim
        (fun hy => .inr (h1 y hy)) fun hy => .inl (F.cutField_eq_zero hy _)) f)
      (fieldMulL_toModel_lpSmul hc _ hθ (fun y _ => (em (y ∈ tsupport φ)).elim
        (fun hy => .inr (h1 y hy)) fun hy => .inl (by
          rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])) f)
  have hR (f : Lp W 2 T.volume) : lpSmul W hφ (F'.toModel hc (lpSmul W hθ f)) =
      lpSmul W hφ (F'.toModel hc f) :=
    fieldMulL_toModel_lpSmul hc _ hθ (fun y _ => (em (y ∈ tsupport φ)).elim
      (fun hy => .inr (h1 y hy)) fun hy => .inl (by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])) f
  refine Carries.of_forall (injective_jetValue he) (κ := Q ∘L F.toModel hc ∘L F.jetValue -
    lpSmul W hφ ∘L F'.toModel hc ∘L (D - F.diracOperator γ 0)) ?_ fun J => ?_
  · refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
      (((F.isCompactOperator_jetValue_jetSmul hθ hθc).clm_comp (Q ∘L F.toModel hc)).sub
        ((hD.isCompactOperator_lpSmul_comp hθ hθc).clm_comp (lpSmul W hφ ∘L F'.toModel hc)))
    show Q (F.toModel hc (F.jetValue (F.jetSmul hθ J))) -
      lpSmul W hφ (F'.toModel hc (lpSmul W hθ ((D - F.diracOperator γ 0) J))) = _
    rw [MetricBundle.jetValue_jetSmul, hQ, hR]
    rfl
  · obtain ⟨J', hJ'⟩ := exists_jet_toModel he hc hφ hφc hφs J
    have h2 : jetValue he V J' = lpSmul V hφ (F.toModel hc (F.jetValue J)) := Lp.ext (by
      filter_upwards [coeFn_jetValue he J', hJ'] with y h2 h3
      rw [h2, h3])
    have h3 : diracOperator he γ 0 J' = (symbolMap γ).compLpL 2 (frameVolume e)
        (lpSmul _ hφ (F.forms.toModel hc (F.jetGradient J)) + a (F.toModel hc (F.jetValue J))) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_diracOperator_zero (γ := γ) J', hJ', (symbolMap γ).coeFn_compLp
        (lpSmul _ hφ (F.forms.toModel hc (F.jetGradient J)) + a (F.toModel hc (F.jetValue J)))]
        with y h3 h4 h5
      rw [h3, h4]
      exact (symbolMap_apply γ _).symm.trans h5.symm
    have h4 : F.diracOperator γ 0 J = (symbolMap γ).compLpL 2 T.volume (F.jetGradient J) :=
      add_eq_left.2 rfl
    have h5 := (symbolMap_lpSmul (γ := γ) hφ (F.forms.toModel hc (F.jetGradient J))).trans
      (congrArg (lpSmul W hφ) ((symbolMap_toModel hc hF (F.jetGradient J)).trans
        (congrArg (F'.toModel hc) h4.symm)))
    refine ⟨J', h2, (diracOperator_eq_add J').trans
      ((congrArg₂ (· + ·) (h3.trans ((map_add ((symbolMap γ).compLpL 2 (frameVolume e)) _ _).trans
        (congrArg (· + _) h5))) (congrArg b h2)).trans ?_)⟩
    have h6 := map_sub (lpSmul W hφ ∘L F'.toModel hc) (D J) (F.diracOperator γ 0 J)
    have h7 (x y z w : Lp W 2 (frameVolume e)) : x + y + z = w + (y + z - (w - x)) := by abel
    exact (h7 _ _ _ _).trans (congrArg (fun v => _ + (_ - v)) h6.symm)

end FurtherProofs.InstantonKnot
