/-
Operators over a model and on the sections of a bundle near a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.ToModel
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Local

/-!
# Operators over a model and near a point

Let a chart identify an open set in the domain of a gauge with an open set in a framed manifold, the
model.  Cutting off functions over the model and carrying them to sections near the point carries an
operator of first order over the model to one on the manifold with the same symbol, up to a compact
operator.

## Main results

* `FurtherProofs.InstantonKnot.carries_ofModel`: from the model to the manifold.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (diracOperator coeFn_diracOperator_zero diracOperator_eq_add lpSmul
  coeFn_lpSmul)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {e : Fin n → (x : X) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {c : OpenPartialHomeomorph X (T.piece k)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {φ : X → ℝ}
  {D : F.jets →L[ℝ] Lp W 2 T.volume} {β : X → V →L[ℝ] W}

omit [T2Space M] [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X]
  [FiniteDimensional ℝ V] in
/-- Functions over the model which agree almost everywhere. -/
private theorem ofPiece_congr (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (F : MetricBundle T V) {a b : X → V} (h : a =ᵐ[frameVolume e] b) :
    F.ofPiece k (c.target.indicator (a ∘ c.symm)) =ᵐ[T.volume]
      F.ofPiece k (c.target.indicator (b ∘ c.symm)) := by
  filter_upwards [MetricBundle.ae_comp_chart_symm hc h] with x hx
  by_cases hxk : x ∈ T.source k
  · lift x to T.piece k using hxk
    rw [F.ofPiece_apply, F.ofPiece_apply]
    by_cases hxc : x ∈ c.target
    · rw [indicator_of_mem hxc, indicator_of_mem hxc]
      exact congrArg _ (hx x.2 hxc)
    · rw [indicator_of_notMem hxc, indicator_of_notMem hxc]
  · rw [F.ofPiece_eq_zero _ hxk, F.ofPiece_eq_zero _ hxk]

/-- The weak derivatives of a function over the model as a square integrable function. -/
private def modelGradient (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets V he) →L[ℝ] Lp (PiLp 2 fun _ : Fin n => V) 2 (frameVolume e) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.snd ℝ V (Fin n → V)).compLpL 2 (frameVolume e) ∘L
      (frameSobolevJets V he).subtypeL

omit [SigmaCompactSpace X] [T2Space X] in
private theorem coeFn_modelGradient (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets V he)) :
    modelGradient he J =ᵐ[frameVolume e] fun y => WithLp.toLp 2 (J.1 y).2 :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.snd ℝ V (Fin n → V)).coeFn_compLp J.1

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ X] [BoundarylessManifold I X]
  [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace H X] in
/-- A cut-off on the domain of the gauge. -/
private theorem exists_cutoff [SigmaCompactSpace (T.piece k)] (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ c.source) : ∃ χ : T.piece k → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧
      tsupport χ ⊆ c.target ∧ ∀ x ∈ c '' tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := T.piece k)
  have hK : IsCompact (c '' tsupport φ) :=
    hφc.isCompact.image_of_continuousOn (c.continuousOn.mono hφs)
  obtain ⟨L, hL, hKL, hLc⟩ := exists_compact_between hK c.open_target
    (image_subset_iff.2 fun x hx => c.map_source (hφs hx))
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have h0 : tsupport χ ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (hχ0 x h)) hL.isClosed
  exact ⟨χ, χ.contMDiff, h0.trans hLc, fun x hx => hχ1.filter_mono (nhds_le_nhdsSet hx)⟩

omit [SigmaCompactSpace X] in
/-- The image of a function of class `L²_1` over the model. -/
private theorem exists_jet_ofModel (he : IsLocalFrameOn I E ∞ e univ)
    (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hφ : IsBoundedCutoff e φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ c.source)
    (J : ↥(frameSobolevJets V he)) : ∃ J' : F.jets,
      F.jetValue J' = F.ofModel hc (lpSmul V hφ (jetValue he V J)) ∧
      F.jetGradient J' = F.forms.ofModel hc (lpSmul _ hφ (modelGradient he J) +
        fieldMulL (frameVolume e) _ (F.memLp_cutField he hφ hφc hφs 1) (jetValue he V J)) := by
  have := T.sigmaCompactSpace_piece k
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_cutoff (I := I) hφc hφs
  set f : X → V := fun y => φ y • (J.1 y).1
  set g : Fin n → X → V := fun i y => φ y • (J.1 y).2 i + frameDeriv e i φ y • (J.1 y).1
  have hf0 (y : X) (hy : y ∉ tsupport φ) : f y = 0 := by
    simp only [f, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hg0 (i : Fin n) (y : X) (hy : y ∉ tsupport φ) : g i y = 0 := by
    simp only [g, image_eq_zero_of_notMem_tsupport hy, frameDeriv_eq_zero_of_notMem_tsupport e i hy,
      zero_smul, add_zero]
  have h0 := coeFn_jetSmul he hφ J
  have hJ : MemLp (fun y => (f y, fun i => g i y)) 2 (frameVolume e) := (Lp.memLp _).ae_eq h0
  have hf : MemLp f 2 (frameVolume e) := (memLp_prod_iff.1 hJ).1
  have hg (i : Fin n) : MemLp (g i) 2 (frameVolume e) := memLp_pi_iff.1 (memLp_prod_iff.1 hJ).2 i
  have hfg (i : Fin n) : IsWeakFrameDeriv he i f (g i) :=
    ((jetSmul he hφ J).2 i).congr (h0.mono fun y hy => congrArg Prod.fst hy)
      (h0.mono fun y hy => congrArg (fun v => v.2 i) hy)
  have hK0 {x : T.piece k} (hx : x ∉ c '' tsupport φ) (hxc : x ∈ c.target) :
      c.symm x ∉ tsupport φ := fun h => hx ⟨_, h, c.right_inv hxc⟩
  have hχ0 {x : T.piece k} (hx : x ∉ c.target) : x ∉ tsupport χ := fun h => hx (hχs h)
  have hw (i : Fin n) : IsWeakFrameDeriv (T.isLocalFrameOn_gaugeFrame k) i
      (c.target.indicator (f ∘ c.symm)) (c.target.indicator (g i ∘ c.symm)) := by
    refine (hc.symm.isWeakFrameDeriv_cut (he' := T.isLocalFrameOn_gaugeFrame k) hχ hχs i (hfg i)
      (hf.locallyIntegrable (by norm_num))).congr (ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)
    all_goals
      beta_reduce
      by_cases hx : x ∈ c.target
    · rw [indicator_of_mem hx, Function.comp_apply]
      by_cases hy : c.symm x ∈ tsupport φ
      · rw [(hχ1 x ⟨_, hy, c.right_inv hx⟩).self_of_nhds, one_smul]
      · rw [hf0 _ hy, smul_zero]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (hχ0 hx), zero_smul]
    · rw [indicator_of_mem hx, Function.comp_apply]
      by_cases hy : c.symm x ∈ tsupport φ
      · have h1 := hχ1 x ⟨_, hy, c.right_inv hx⟩
        have h2 : frameDeriv (T.gaugeFrame k) i χ x = 0 := by
          rw [frameDeriv, EventuallyEq.mfderiv_eq (f := fun _ => (1 : ℝ)) h1]
          exact frameDeriv_fun_const _ _ _ _
        rw [h1.self_of_nhds, one_smul, h2, zero_smul, add_zero]
      · rw [hf0 _ hy, hg0 i _ hy, smul_zero, smul_zero, add_zero]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (hχ0 hx),
        frameDeriv_eq_zero_of_notMem_tsupport _ i (hχ0 hx), zero_smul, zero_smul, add_zero]
  obtain ⟨J', h1, h2⟩ := F.exists_jet_ofPiece
    (hφc.isCompact.image_of_continuousOn (c.continuousOn.mono hφs))
    (hc.symm.memLp_indicator_comp hf).1 (fun i => (hc.symm.memLp_indicator_comp (hg i)).1) hw
    (fun x hx => indicator_apply_eq_zero.2 fun hxc => hf0 _ (hK0 hx hxc))
    (fun i x hx => indicator_apply_eq_zero.2 fun hxc => hg0 i _ (hK0 hx hxc))
  refine ⟨J', Lp.ext (h1.trans ((ofPiece_congr hc F ?_).trans (F.coeFn_ofModel hc _).symm)),
    Lp.ext (h2.trans ?_)⟩
  · filter_upwards [coeFn_lpSmul hφ (jetValue he V J), coeFn_jetValue he J] with y h3 h4
    rw [h3, h4]
  · set G : X → PiLp 2 fun _ : Fin n => V := fun y => F.pieceGradient k (c y) (f y, fun i => g i y)
    have h3 : (fun x => F.pieceGradient k x (c.target.indicator (f ∘ c.symm) x, fun i =>
        c.target.indicator (g i ∘ c.symm) x)) = c.target.indicator (G ∘ c.symm) := by
      funext x
      by_cases hx : x ∈ c.target
      · simp only [indicator_of_mem hx, Function.comp_apply, G, c.right_inv hx]
      · simp only [indicator_of_notMem hx]
        exact map_zero _
    refine (EventuallyEq.of_eq (congrArg (F.forms.ofPiece k) h3)).trans
      ((ofPiece_congr hc F.forms ?_).trans (F.forms.coeFn_ofModel hc _).symm)
    filter_upwards [Lp.coeFn_add (lpSmul _ hφ (modelGradient he J)) (fieldMulL (frameVolume e) _
      (F.memLp_cutField he hφ hφc hφs 1) (jetValue he V J)), coeFn_lpSmul hφ (modelGradient he J),
      coeFn_fieldMulL (F.memLp_cutField he hφ hφc hφs 1) (jetValue he V J), coeFn_jetValue he J,
      coeFn_modelGradient he J] with y h4 h5 h6 h7 h8
    rw [h4, Pi.add_apply, h5, h6, h7, h8]
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, F.cutField_apply, one_smul, ← map_smul, ← add_assoc]
    rfl

omit [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [T2Space M] in
/-- Parallel symbols commute with carrying functions over the model to sections. -/
private theorem symbolMap_ofModel (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hF : IsParallelSymbol F F' γ) (g : Lp (PiLp 2 fun _ : Fin n => V) 2 (frameVolume e)) :
    (symbolMap γ).compLpL 2 T.volume (F.forms.ofModel hc g) =
      F'.ofModel hc ((symbolMap γ).compLpL 2 (frameVolume e) g) := by
  refine Lp.ext ?_
  filter_upwards [(symbolMap γ).coeFn_compLp (F.forms.ofModel hc g), F.forms.coeFn_ofModel hc g,
    F'.coeFn_ofModel hc ((symbolMap γ).compLpL 2 (frameVolume e) g),
    ofPiece_congr hc F' ((symbolMap γ).coeFn_compLp g)] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ (h4.symm.trans h3.symm))
  rw [h2]
  by_cases hx : x ∈ T.source k
  · lift x to T.piece k using hx
    rw [F.forms.ofPiece_apply, F'.ofPiece_apply]
    refine (F'.turn k x).injective (((isParallelSymbol_iff.1 hF).turn x.2 _).trans ?_)
    refine (congrArg (symbolMap γ) ((F.forms.turn k x).apply_symm_apply _)).trans
      (Eq.trans ?_ ((F'.turn k x).apply_symm_apply _).symm)
    by_cases hxc : x ∈ c.target
    · rw [indicator_of_mem hxc, indicator_of_mem hxc, Function.comp_apply, Function.comp_apply]
    · rw [indicator_of_notMem hxc, indicator_of_notMem hxc, map_zero]
  · rw [F.forms.ofPiece_eq_zero _ hx, F'.ofPiece_eq_zero _ hx, map_zero]

omit [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [T2Space M] in
/-- A cut-off which is `1` where it matters does not change a section from the model. -/
private theorem lpSmul_ofModel (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hφ : IsBoundedCutoff e φ) {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ)
    (h1 : ∀ x ∈ (Subtype.val '' (c '' tsupport φ) : Set M), θ x = 1)
    (f : Lp V 2 (frameVolume e)) :
    lpSmul V hθ (F.ofModel hc (lpSmul V hφ f)) = F.ofModel hc (lpSmul V hφ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hθ (F.ofModel hc (lpSmul V hφ f)), F.coeFn_ofModel hc
    (lpSmul V hφ f), ofPiece_congr hc F (coeFn_lpSmul hφ f)] with x h2 h3 h4
  rw [h2, h3, h4]
  by_cases hx : x ∈ T.source k
  · lift x to T.piece k using hx
    rw [F.ofPiece_apply]
    by_cases hxc : x ∈ c.target
    · rw [indicator_of_mem hxc, Function.comp_apply]
      by_cases hy : c.symm x ∈ tsupport φ
      · rw [h1 x ⟨x, ⟨_, hy, c.right_inv hxc⟩, rfl⟩, one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, map_zero, smul_zero]
    · rw [indicator_of_notMem hxc, map_zero, smul_zero]
  · rw [F.ofPiece_eq_zero _ hx, smul_zero]

omit [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] in
/-- A cut-off which is `1` where it matters does not change a product. -/
private theorem fieldMulL_lpSmul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : X → V →L[ℝ] Z} (hB : MemLp B ∞ (frameVolume e)) {η : X → ℝ} (hη : IsBoundedCutoff e η)
    (h : ∀ y, B y = 0 ∨ η y = 1) (f : Lp V 2 (frameVolume e)) :
    fieldMulL (frameVolume e) B hB (lpSmul V hη f) = fieldMulL (frameVolume e) B hB f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hB (lpSmul V hη f), coeFn_fieldMulL hB f, coeFn_lpSmul hη f]
    with y h1 h2 h3
  rw [h1, h2, h3]
  rcases h y with h0 | h0
  · rw [h0, zero_apply, zero_apply]
  · rw [h0, one_smul]

omit [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] in
/-- Fields of linear maps commute with cut-offs. -/
private theorem fieldMulL_lpSmul_comm (hφ : IsBoundedCutoff e φ) (hβ : MemLp β ∞ (frameVolume e))
    (f : Lp V 2 (frameVolume e)) : fieldMulL (frameVolume e) β hβ (lpSmul V hφ f) =
      lpSmul W hφ (fieldMulL (frameVolume e) β hβ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hβ (lpSmul V hφ f), coeFn_lpSmul hφ f,
    coeFn_lpSmul hφ (fieldMulL (frameVolume e) β hβ f), coeFn_fieldMulL hβ f] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

omit [SigmaCompactSpace X] in
/-- The map of sections. -/
private theorem exists_map_ofModel (he : IsLocalFrameOn I E ∞ e univ)
    (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hφ : IsBoundedCutoff e φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ c.source) :
    ∃ Φ : ↥(frameSobolevJets V he) →L[ℝ] F.jets, ∀ J,
      F.jetValue (Φ J) = F.ofModel hc (lpSmul V hφ (jetValue he V J)) ∧
      F.jetGradient (Φ J) = F.forms.ofModel hc (lpSmul _ hφ (modelGradient he J) +
        fieldMulL (frameVolume e) _ (F.memLp_cutField he hφ hφc hφs 1) (jetValue he V J)) := by
  have := completeSpace_frameSobolevJets (V := V) he
  have h (J : ↥(frameSobolevJets V he)) := exists_jet_ofModel (F := F) he hc hφ hφc hφs J
  obtain ⟨Φ, hΦ, -⟩ : Carries (jetValue he V) F.jetValue (F.ofModel hc ∘L lpSmul V hφ)
      (0 : ↥(frameSobolevJets V he) →L[ℝ] ℝ) (0 : F.jets →L[ℝ] ℝ) 0 :=
    .of_forall F.injective_jetValue (κ := 0) isCompactOperator_zero fun J =>
      let ⟨J', h, _⟩ := h J
      ⟨J', h, by simp⟩
  refine ⟨Φ, fun J => ?_⟩
  obtain ⟨J', h1, h2⟩ := h J
  rw [F.injective_jetValue ((hΦ J).trans h1.symm)]
  exact ⟨h1, h2⟩

omit [SigmaCompactSpace X] [T2Space X] [T2Space M] in
/-- The principal part of the operator at a section from the model. -/
private theorem diracOperator_eq_ofModel (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hF : IsParallelSymbol F F' γ) (hφ : IsBoundedCutoff e φ) {J : ↥(frameSobolevJets V he)}
    {J' : F.jets} {g : Lp (PiLp 2 fun _ : Fin n => V) 2 (frameVolume e)}
    (h : F.jetGradient J' = F.forms.ofModel hc (lpSmul _ hφ (modelGradient he J) + g)) :
    F.diracOperator γ 0 J' = F'.ofModel hc (lpSmul W hφ (diracOperator he γ 0 J) +
      (symbolMap γ).compLpL 2 (frameVolume e) g) := by
  have h1 : F.diracOperator γ 0 J' = (symbolMap γ).compLpL 2 T.volume (F.jetGradient J') :=
    add_eq_left.2 rfl
  have h2 : (symbolMap γ).compLpL 2 (frameVolume e) (modelGradient he J) =
      diracOperator he γ 0 J := by
    refine Lp.ext ?_
    filter_upwards [(symbolMap γ).coeFn_compLp (modelGradient he J), coeFn_modelGradient he J,
      coeFn_diracOperator_zero (γ := γ) J] with y h3 h4 h5
    exact h3.trans (((congrArg _ h4).trans (symbolMap_apply γ _)).trans h5.symm)
  rw [h1, h, symbolMap_ofModel hc hF]
  exact congrArg (F'.ofModel hc) ((map_add _ _ _).trans (congrArg (· + _)
    ((symbolMap_lpSmul hφ _).trans (congrArg (lpSmul W hφ) h2))))

/-- **Operators over the model and near a point**: functions are carried to sections. -/
theorem carries_ofModel (hc : IsFrameIdentification e (T.gaugeFrame k) c)
    (hF : IsParallelSymbol F F' γ) (hφ : IsBoundedCutoff e φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ c.source) (hD : F.IsLowerTerm (D - F.diracOperator γ 0))
    (hβ : MemLp β ∞ (frameVolume e)) :
    Carries (jetValue he V) F.jetValue (F.ofModel hc ∘L lpSmul V hφ)
      (diracOperator he γ (fieldMulL (frameVolume e) β hβ)) D (F'.ofModel hc ∘L lpSmul W hφ) := by
  have := completeSpace_frameSobolevJets (V := V) he
  set b := fieldMulL (frameVolume e) β hβ
  set a := fieldMulL (frameVolume e) _ (F.memLp_cutField he hφ hφc hφs 1)
  obtain ⟨Φ, hΦ⟩ := exists_map_ofModel (F := F) he hc hφ hφc hφs
  have hK : IsCompact (Subtype.val '' (c '' tsupport φ) : Set M) :=
    (hφc.isCompact.image_of_continuousOn (c.continuousOn.mono hφs)).image continuous_subtype_val
  obtain ⟨θ, hθ, hθc, hθ1⟩ := T.exists_isBoundedCutoff hK
  obtain ⟨η, hη, hηc, hη1⟩ := PropertyP.exists_isBoundedCutoff he hφc.isCompact
  refine ⟨Φ, fun J => (hΦ J).1, ?_⟩
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    (((PropertyP.isCompactOperator_jetValue_jetSmul hη hηc).clm_comp (F'.ofModel hc ∘L
      ((symbolMap γ).compLpL 2 (frameVolume e) ∘L a - b ∘L lpSmul V hφ))).add
        ((hD.isCompactOperator_comp_jetSmul hθ hθc).comp_clm Φ))
  set f := jetValue he V J
  have h1 : F.jetSmul hθ (Φ J) = Φ J := F.injective_jetValue
    ((MetricBundle.jetValue_jetSmul hθ (Φ J)).trans (((congrArg (lpSmul V hθ) (hΦ J).1).trans
      (lpSmul_ofModel hc hφ hθ (fun x hx => (hθ1 x hx).self_of_nhds) f)).trans (hΦ J).1.symm))
  have h2 : a (jetValue he V (jetSmul he hη J)) = a f :=
    (congrArg a (PropertyP.jetValue_jetSmul hη J)).trans (fieldMulL_lpSmul _ hη (fun y =>
      (em (y ∈ tsupport φ)).elim (fun hy => .inr (hη1 y hy)) fun hy =>
        .inl (F.cutField_eq_zero hy _)) f)
  have h3 : lpSmul V hφ (jetValue he V (jetSmul he hη J)) = lpSmul V hφ f :=
    (congrArg (lpSmul V hφ) (PropertyP.jetValue_jetSmul hη J)).trans (fieldMulL_lpSmul _ hη
      (fun y => (em (y ∈ tsupport φ)).elim (fun hy => .inr (hη1 y hy)) fun hy =>
        .inl (by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])) f)
  have h4 := diracOperator_eq_ofModel hc hF hφ (hΦ J).2
  have h5 : lpSmul W hφ (diracOperator he γ 0 J) + b (lpSmul V hφ f) =
      lpSmul W hφ (diracOperator he γ b J) :=
    (congrArg (_ + ·) (fieldMulL_lpSmul_comm hφ hβ f)).trans ((map_add (lpSmul W hφ) _ _).symm.trans
      (congrArg (lpSmul W hφ) (diracOperator_eq_add J).symm))
  have h6 (s t x : Lp W 2 (frameVolume e)) (d : Lp W 2 T.volume) :
      F'.ofModel hc (s - t) + (d - F'.ofModel hc (x + s)) = d - F'.ofModel hc (x + t) := by
    rw [map_sub, map_add, map_add]
    abel
  exact (congrArg₂ (· + ·) (congrArg (F'.ofModel hc) (congrArg₂ (· - ·) (congrArg _ h2)
    (congrArg b h3))) (congrArg₂ (· - ·) (congrArg D h1) ((congrArg (F.diracOperator γ 0) h1).trans
      h4))).trans ((h6 _ _ _ _).trans (congrArg (D (Φ J) - ·) (congrArg (F'.ofModel hc) h5)))

end FurtherProofs.InstantonKnot
