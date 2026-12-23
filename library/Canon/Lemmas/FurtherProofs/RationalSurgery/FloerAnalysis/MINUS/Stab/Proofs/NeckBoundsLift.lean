/-
The lift of the sum in the torus along a disc of a long neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Joining
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit

/-!
# The sum in the torus along a disc

On the tori of the model all old points are pinched to the centre, so the sum in the torus is the
point on the new circle.  Along a disc it lifts to a function that is imaginary on `s = 0` and
real on `s = 1`, bounded, and smooth where the points are distinct.  If the sum is nearly
holomorphic with constant `C` against the density of the area, the Dirichlet integral of the lift
is at most `C` times the area.

## Main results

* `FloerAnalysis.Stab.exists_torusSum_eq_of_mem_torus`: the sum on a torus of the model.
* `FloerAnalysis.Stab.exists_neck_lift`: the lift.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab

variable {D : PointedDiagram} {c c₀ : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {B r l : ℝ}
  (hsh : IsShrunkCoordinate c c₀ l) (hβ : IsNeckCutoff β B r) (hlr : 4 * l ≤ r)

include hsh hβ hlr

/-- A point of the old piece at which the cut-off vanishes goes to the centre. -/
theorem pinchMap_oldMap_eq_center {x : D.Surface} (hx : x ∈ (oldMap c).source)
    (h : x ∈ (c₀.coord 0).source → 2 * r ≤ ‖c₀.coord 0 x‖) :
    pinchMap c (neckFunction c₀ β l) (oldMap c x) = torusCenter := by
  have h0 : neckFunction c₀ β l x = 0 := by
    rw [neckFunction]
    split_ifs with hx₀
    · simp [hβ.eq_zero _ (h hx₀)]
    · rfl
  rw [(hsh.isPinchFunction hβ hlr).pinchMap_oldMap hx, h0,
    ← torusCoordinates.coord_point 0, (torusCoordinates.coord 0).left_inv
      (torusCoordinates.point_mem 0)]
  rfl

/-- **The sum on a torus of the model** is a point of the new circle. -/
theorem exists_torusSum_eq_of_mem_torus {γ : Fin D.d → Circle → D.Surface}
    {δ : Circle → AngleTorus} (hγ : ∀ i, range (γ i) ⊆ (c₀.coord 0).sourceᶜ)
    (hγc : ∀ i t, γ i t ∈ (oldMap c).source) (hδ : range δ ⊆ (newMap c).source)
    {q : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hq : q ∈ torus (range ∘ modelCircles D c γ δ)) :
    ∃ t, torusSum (pinchMap c (neckFunction c₀ β l)) q = δ t := by
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨t, ht⟩ : p (Fin.last D.d) ∈ range (newMap c ∘ δ) := by
    simpa [modelCircles] using hp (Fin.last D.d)
  refine ⟨t, ?_⟩
  rw [torusSum_eq_of_forall_eq (k := Fin.last D.d) fun j hj => ?_, ← ht]
  · exact pinchMap_newMap c _ (hδ (mem_range_self t))
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    obtain ⟨s, hs⟩ : p i.castSucc ∈ range (oldMap c ∘ γ i) := by
      simpa [modelCircles] using hp i.castSucc
    rw [← hs]
    exact pinchMap_oldMap_eq_center hsh hβ hlr (hγc i s) fun h =>
      absurd h (hγ i (mem_range_self s))

/-- **The lift.**  Along a disc of a path of the data the sum lifts to a function with imaginary
and real edges, bounded and smooth where the points are distinct, whose Dirichlet integral and
square integral of `∂F/∂s + i ∂F/∂t` are at most `C` times the area, if the sum is nearly
holomorphic with constant `C`. -/
theorem exists_neck_lift (hc₀ : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (A' : AnalyticData (modelDiagram D c hc hdis)) {J' : MinusContinuation.DiagramPath
        (modelDiagram D c hc hdis)}
    (hJ' : A'.IsPath J') {C : ℝ} (hC : 0 ≤ C)
    (hdbar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (D.d + 1) → ModelSurface c)
      (v w : Fin (D.d + 1) → ℂ), Function.Injective p →
      J' s (mk p) (mkDeriv p v) = mkDeriv p w →
      ‖∑ k, torusDeriv (pinchMap c (neckFunction c₀ β l)) (p k) (v k) +
          Complex.I * ∑ k, torusDeriv (pinchMap c (neckFunction c₀ β l)) (p k) (w k)‖ ^ 2 ≤
        C * factorArea A'.metric p v w)
    {x y : (modelDiagram D c hc hdis).Generator}
    {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ) {N : ℝ≥0∞} (hN : N ≠ ⊤)
    (harea : ∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip, ENNReal.ofReal
      (areaDensity A'.metric (stripForm u ∘ Complex.equivRealProdCLM) z) ≤ N) :
    ∃ (F : ℝ × ℝ → ℂ) (E : Set (ℝ × ℝ)),
      ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) ∧ E.Finite ∧ E ⊆ Pinch.openStrip ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ E → (points (stripForm u z)).Nodup) ∧
      ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
        torusSum (pinchMap c (neckFunction c₀ β l)) (stripForm u z)) ∧
      (∀ s, (F (0, s)).re = 0) ∧ (∀ s, (F (1, s)).im = 0) ∧
      (∃ b : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F z‖ ≤ b) ∧
      ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) ≤ ENNReal.ofReal C * N ∧
      ∫⁻ z in Pinch.openStrip,
        ENNReal.ofReal (‖Pinch.partialS F z + Complex.I * Pinch.partialT F z‖ ^ 2) ≤
          ENNReal.ofReal C * N := by
  set π : ModelSurface c → AngleTorus := pinchMap c (neckFunction c₀ β l) with hπdef
  set e := Complex.equivRealProdCLM with he
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  have hπs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π := (hsh.isPinchFunction hβ hlr).contMDiff
  obtain ⟨hv, ⟨E, hEf, hEO, hnd⟩, hrel⟩ := exists_strip_facts A' hJ' hu
  have hW : IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower)) (torus (range ∘
      (modelDiagram D c hc hdis).upper)) x.1 y.1 u :=
    hu.2.1
  obtain ⟨hl, hup, -⟩ := notMem_coord_source D c₀ hc₀
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hsnd : ∀ q ∈ torus (range ∘ (modelDiagram D c hc hdis).lower),
      (torusSum π q).2 = 1 := fun q hq => by
    obtain ⟨t, ht⟩ := exists_torusSum_eq_of_mem_torus hsh hβ hlr
      (γ := D.lower) (δ := torusLower) (fun i => range_subset_iff.2 (hl i))
      (fun i s => oldPiece_source_subset c (hls i (mem_range_self s)))
      (subset_union_left.trans (torusCircles_subset_source c hc)) hq
    exact (congrArg Prod.snd ht).trans rfl
  have hfst : ∀ q ∈ torus (range ∘ (modelDiagram D c hc hdis).upper),
      (torusSum π q).1 = 1 := fun q hq => by
    obtain ⟨t, ht⟩ := exists_torusSum_eq_of_mem_torus hsh hβ hlr
      (γ := D.upper) (δ := torusUpper) (fun i => range_subset_iff.2 (hup i))
      (fun i s => oldPiece_source_subset c (hus i (mem_range_self s)))
      (subset_union_right.trans (torusCircles_subset_source c hc)) hq
    exact (congrArg Prod.fst ht).trans rfl
  have hvc : ContinuousOn (stripForm u) T := StripDisc.continuousOn_stripForm u
  -- the lift, from that of the sum with the two angles exchanged
  have hTSc : ContinuousOn (fun z => torusSum π (stripForm u z)) T :=
    (continuous_torusSum hπs.continuous).comp_continuousOn hvc
  obtain ⟨θ, hθc, hθ, hθ0⟩ := exists_angle (AngleTorus.continuous_fst.comp_continuousOn hTSc)
    (left_mem_Icc.2 zero_le_one) fun t => hfst _ (StripDisc.stripForm_mem_of_zero hW t)
  obtain ⟨η, hηc, hη, hη1⟩ := exists_angle (AngleTorus.continuous_snd.comp_continuousOn hTSc)
    (right_mem_Icc.2 zero_le_one) fun t => hsnd _ (StripDisc.stripForm_mem_of_one hW t)
  set F : ℝ × ℝ → ℂ := fun z => (θ z : ℂ) + η z * Complex.I with hFdef
  have hFc : ContinuousOn F T := (Complex.continuous_ofReal.comp_continuousOn hθc).add
    ((Complex.continuous_ofReal.comp_continuousOn hηc).mul continuousOn_const)
  have hF : ∀ z ∈ T, AngleTorus.proj (F z) = torusSum π (stripForm u z) := fun z hz => by
    simp only [hFdef, AngleTorus.proj, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add, hθ z hz, hη z hz]
    rfl
  -- boundedness
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ z ∈ T, ‖F z‖ ≤ b := by
    have hexp : Circle.exp Real.pi ≠ 1 := fun h => by
      have := congrArg (fun w : Circle => (w : ℂ)) h
      simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
      norm_num at this
    set W : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1)) :=
      {q | (torusSum π q).1 ≠ Circle.exp Real.pi ∧ (torusSum π q).2 ≠ Circle.exp Real.pi}
    have hWo : IsOpen W :=
      ((isOpen_ne.preimage AngleTorus.continuous_fst).preimage
        (continuous_torusSum hπs.continuous)).inter
        ((isOpen_ne.preimage AngleTorus.continuous_snd).preimage
          (continuous_torusSum hπs.continuous))
    have hgen : ∀ g : (modelDiagram D c hc hdis).Generator, W ∈ 𝓝 g.1 := fun g =>
      hWo.mem_nhds ⟨fun h => hexp (h.symm.trans (hfst _ g.2.2)),
        fun h => hexp (h.symm.trans (hsnd _ g.2.1))⟩
    obtain ⟨R₁, hR₁⟩ := StripDisc.exists_mapsTo_halfStrip_top hW (hgen y)
    obtain ⟨R₂, hR₂⟩ := StripDisc.exists_mapsTo_halfStrip_bot hW (hgen x)
    have hend : ∀ z ∈ T, max R₁ R₂ + 1 ≤ |z.2| → stripForm u z ∈ W := by
      intro z hz h
      rcases le_or_gt 0 z.2 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        exact hR₁ ⟨hz.1, show R₁ ≤ z.2 by linarith [le_max_left R₁ R₂]⟩
      · rw [abs_of_neg h0] at h
        have := hR₂ (x := (z.1, -z.2)) ⟨hz.1, show R₂ ≤ -z.2 by linarith [le_max_right R₁ R₂]⟩
        simp only [neg_neg, Prod.mk.eta] at this
        exact this
    obtain ⟨b₁, hb₁⟩ := exists_abs_angle_le hθc fun z hz h => by
      rw [hθ z hz]; exact (hend z hz h).1
    obtain ⟨b₂, hb₂⟩ := exists_abs_angle_le hηc fun z hz h => by
      rw [hη z hz]; exact (hend z hz h).2
    refine ⟨b₁ + b₂, fun z hz => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa using hb₁ z hz
    · simpa using hb₂ z hz
  have hvs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ (stripForm u) T :=
    hv.contMDiffOn.mono fun z hz => ⟨mem_univ _, hz⟩
  have hsmooth : ContDiffOn ℝ 2 F (T ∩ Eᶜ) :=
    (contDiffOn_lift hπs inter_subset_left (fun z hz => hnd z hz.1 hz.2) hvs hF hFc).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hF0 : ∀ s, (F (0, s)).re = 0 := fun s => by simp [hFdef, hθ0]
  have hF1 : ∀ s, (F (1, s)).im = 0 := fun s => by simp [hFdef, hη1]
  -- the integrals
  have hEn : volume E = 0 := by
    rw [Measure.volume_eq_prod]
    exact hEf.measure_zero _
  have hEnd : ∀ z ∈ Pinch.openStrip, z ∉ E → (points (stripForm u z)).Nodup := fun z hz =>
    hnd z (prod_mono Ioo_subset_Icc_self Subset.rfl hz)
  have hsub : ∀ (G : ℝ × ℝ → ℝ≥0∞),
      ∫⁻ z in Pinch.openStrip, G z = ∫⁻ w in e ⁻¹' Pinch.openStrip, G (e w) := fun G => by
    rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    rfl
  have hscale : ∀ C' : ℝ, 0 ≤ C' → ∫⁻ z in Pinch.openStrip, ENNReal.ofReal
      (C' * areaDensity A'.metric (stripForm u ∘ e) (e.symm z)) ≤ ENNReal.ofReal C' * N := by
    intro C' hC'
    rw [hsub]
    simp only [ContinuousLinearEquiv.symm_apply_apply, ENNReal.ofReal_mul hC']
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl harea
  have hdb : ∫⁻ z in Pinch.openStrip,
      ENNReal.ofReal (‖Pinch.partialS F z + Complex.I * Pinch.partialT F z‖ ^ 2) ≤
        ENNReal.ofReal C * N := by
    refine le_trans (lintegral_sq_lift_le hπs hvs hF hFc hEn hEnd
      (Φ := fun a b => ‖a + Complex.I * b‖ ^ 2) fun z hz hzE p a b hl => ?_) (hscale C hC)
    exact (ENNReal.ofReal_le_ofReal
      (hdbar z.1 (Ioo_subset_Icc_self hz.1) p a b hl.2.1 (hrel z hz p a b hl))).trans_eq
        (congrArg (fun r => ENNReal.ofReal (C * r)) (areaDensity_eq_of_lift hl).symm)
  have hfin : ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) ≠ ⊤ := by
    obtain ⟨J₀, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A'.exists_isNearlySymmetric
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_sum_sq_le_taming_of_path A'.metric hV hdiag hg hJ'
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_sq_torusDeriv_le A'.metric hπs
    set C' : ℝ := (D.d + 1) * C₂ * C₁ with hC'
    have hC'0 : 0 ≤ C' := by positivity
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN)
      (le_trans (lintegral_sq_lift_le hπs hvs hF hFc hEn hEnd
        (Φ := fun a b => ‖a‖ ^ 2 + ‖b‖ ^ 2) fun z hz hzE p a b hl => ?_) (hscale C' hC'0))
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (congrArg (fun r => ENNReal.ofReal (C' * r)) (areaDensity_eq_of_lift hl).symm)
    obtain ⟨-, hle⟩ := hC₁ z.1 (Ioo_subset_Icc_self hz.1) p hl.2.1 a b (hrel z hz p a b hl).symm
    have hsum : ∀ ξ : Fin (D.d + 1) → ℂ, ‖∑ k, torusDeriv π (p k) (ξ k)‖ ^ 2 ≤
        (D.d + 1) * C₂ * ∑ k, A'.metric.inner (p k) (ξ k) (ξ k) := by
      intro ξ
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (sq_sum_le_card_mul_sum_sq.trans ?_)
      rw [mul_assoc, Finset.mul_sum _ _ C₂]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hC₂ (p k) (ξ k))
        (by positivity)
    refine (add_le_add (hsum a) (hsum b)).trans ?_
    rw [← mul_add, ← Finset.sum_add_distrib, hC', mul_assoc _ C₁]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨F, E, hFc, hEf, hEO, hnd, hsmooth, hF, hF0, hF1, ⟨b, hb⟩, ?_, hdb⟩
  exact (dirichlet_eq_of_imag_real hEf hEO hFc hsmooth hF0 hF1 hb hfin).trans_le hdb

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
