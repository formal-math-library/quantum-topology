/-
The Dirichlet integral of a lift of the sum in the torus along a disc of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsArea
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeBands
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeLimits

/-!
# Lifts of the sum along a disc

Along a holomorphic disc of a diagram let the sum of a map of the surface to the torus be nearly
holomorphic, and let it lift to the plane with edges on the imaginary axis or near the real one.
The Dirichlet integral of the lift is then at most a small multiple of the area of the disc and
twice the area that the edges enclose.  The latter comes from the band about the real axis alone.

## Main definitions

* `FurtherProofs.NeckTriangles.HasEdgeArea`: edges near the axes that enclose a given area.

## Main results

* `FurtherProofs.NeckTriangles.exists_lift_bounds`: the bounds.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Pinch

/-- Each edge of a function on the strip is on the imaginary axis or within `b` of the real one, and
the imaginary part times the differential of the real part has along the edges primitives whose
growths differ by `a`. -/
structure HasEdgeArea (b a : ℝ) (F : ℝ × ℝ → ℂ) : Prop where
  /-- The edges. -/
  edge : ∀ r t : ℝ, r = 0 ∨ r = 1 → (F (r, t)).re = 0 ∨ |(F (r, t)).im| ≤ b
  /-- The primitives. -/
  exists_primitive : ∃ (P : ℝ → ℝ → ℝ) (l u : ℝ → ℝ),
    (∀ r t : ℝ, r = 0 ∨ r = 1 → ∀ x : ℝ, HasDerivAt (fun s => (F (r, s)).re) x t →
      HasDerivAt (P r) ((F (r, t)).im * x) t) ∧
    (∀ r, r = 0 ∨ r = 1 → Tendsto (P r) atBot (𝓝 (l r)) ∧ Tendsto (P r) atTop (𝓝 (u r))) ∧
    u 0 - l 0 - (u 1 - l 1) = a

/-- On the closed strip the strip form of a map of the disc takes its values. -/
theorem stripForm_eq_apply {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    stripForm u z = u ⟨stripMap (Complex.equivRealProdCLM.symm z),
      StripDisc.stripMap_mem_closedBall
        ((StripDisc.re_equivRealProdCLM_symm z).symm ▸ hz.1)⟩ := by
  rw [StripDisc.stripForm_eq, StripDisc.diskExtension_apply]

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **The Dirichlet integral of a lift** along a disc: its square integral of `∂F/∂s + i ∂F/∂t` is
at most `C` times the area, and the rest is twice the area that the edges enclose. -/
theorem exists_lift_bounds (hJ : A.IsPath J) {π : D.Surface → AngleTorus}
    (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π) {C : ℝ} (hC : 0 ≤ C)
    (hdbar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin D.d → D.Surface) (v w : Fin D.d → ℂ),
      Function.Injective p → J s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
      ‖∑ k, torusDeriv π (p k) (v k) + Complex.I * ∑ k, torusDeriv π (p k) (w k)‖ ^ 2 ≤
        C * factorArea A.metric p v w)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) {N : ℝ≥0}
    (harea : ∫⁻ z in Complex.equivRealProdCLM ⁻¹' openStrip, ENNReal.ofReal
      (areaDensity A.metric (stripForm u ∘ Complex.equivRealProdCLM) z) ≤ N)
    {L : C(closedBall (0 : ℂ) 1, ℂ)} (hL : ∀ z, AngleTorus.proj (L z) = torusSum π (u z))
    {b a : ℝ} (hb : 0 < b) (hedge : HasEdgeArea b a (stripForm L)) :
    ∃ E : Set (ℝ × ℝ), E.Finite ∧ E ⊆ openStrip ∧
      ContDiffOn ℝ 2 (stripForm L) (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ) ∧ 0 ≤ C * N + 2 * a ∧
      ∫⁻ z in openStrip, ENNReal.ofReal (sqLength (stripForm L) z) ≤
        ENNReal.ofReal (C * N + 2 * a) ∧
      ∫⁻ z in openStrip ∩ {z | 2 * b ≤ |(stripForm L z).im|},
        ENNReal.ofReal (sqLength (stripForm L) z) ≤ ENNReal.ofReal (C * N) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  set e := Complex.equivRealProdCLM with he
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  set F := stripForm L with hFdef
  have hFc : ContinuousOn F T := StripDisc.continuousOn_stripForm _
  have hF : ∀ z ∈ T, AngleTorus.proj (F z) = torusSum π (stripForm u z) := fun z hz => by
    rw [hFdef, stripForm_eq_apply L hz, stripForm_eq_apply u hz, hL]
  obtain ⟨hv, ⟨E, hEf, hEO, hnd⟩, hrel⟩ := exists_strip_facts A hJ hu
  have hvs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (stripForm u) T :=
    hv.contMDiffOn.mono fun z hz => ⟨mem_univ _, hz⟩
  have hEn : volume E = 0 := by
    rw [Measure.volume_eq_prod]
    exact hEf.measure_zero _
  have hEnd : ∀ z ∈ openStrip, z ∉ E → (points (stripForm u z)).Nodup := fun z hz =>
    hnd z (prod_mono Ioo_subset_Icc_self Subset.rfl hz)
  have hscale : ∀ C' : ℝ, 0 ≤ C' → ∫⁻ z in openStrip, ENNReal.ofReal
      (C' * areaDensity A.metric (stripForm u ∘ e) (e.symm z)) ≤ ENNReal.ofReal (C' * N) := by
    intro C' hC'
    rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    simp only [ENNReal.ofReal_mul hC', ENNReal.ofReal_coe_nnreal]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl (le_of_eq_of_le (lintegral_congr fun w => ?_) harea)
    rw [show Complex.measurableEquivRealProd w = e w from rfl, e.symm_apply_apply]
  have hsm : ContDiffOn ℝ 2 F (T ∩ Eᶜ) := (contDiffOn_lift hπ inter_subset_left
    (fun z hz => hnd z hz.1 hz.2) hvs hF hFc).of_le (WithTop.coe_le_coe.2 le_top)
  have hfin : ∫⁻ z in openStrip, ENNReal.ofReal (sqLength F z) ≠ ⊤ := by
    obtain ⟨J₀, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_sum_sq_le_taming_of_path A.metric hV hdiag hg hJ
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_sq_torusDeriv_le A.metric hπ
    set C' : ℝ := D.d * C₂ * C₁ with hC'
    have hC'0 : 0 ≤ C' := by positivity
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((lintegral_sq_lift_le hπ hvs hF hFc hEn hEnd
        (Φ := fun a b => ‖a‖ ^ 2 + ‖b‖ ^ 2) fun z hz hzE p a b hl => ?_).trans (hscale C' hC'0))
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (congrArg (fun r => ENNReal.ofReal (C' * r)) (areaDensity_eq_of_lift hl).symm)
    obtain ⟨-, hle⟩ := hC₁ z.1 (Ioo_subset_Icc_self hz.1) p hl.2.1 a b (hrel z hz p a b hl).symm
    have hsum : ∀ ξ : Fin D.d → ℂ, ‖∑ k, torusDeriv π (p k) (ξ k)‖ ^ 2 ≤
        D.d * C₂ * ∑ k, A.metric.inner (p k) (ξ k) (ξ k) := by
      intro ξ
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        (sq_sum_le_card_mul_sum_sq.trans ?_)
      rw [mul_assoc, Finset.mul_sum _ _ C₂, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hC₂ (p k) (ξ k))
        (by positivity)
    refine (add_le_add (hsum a) (hsum b)).trans ?_
    rw [← mul_add, ← Finset.sum_add_distrib, hC', mul_assoc _ C₁]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hdb : ∫⁻ z in openStrip,
      ENNReal.ofReal (‖partialS F z + Complex.I * partialT F z‖ ^ 2) ≤ ENNReal.ofReal (C * N) := by
    refine (lintegral_sq_lift_le hπ hvs hF hFc hEn hEnd
      (Φ := fun a b => ‖a + Complex.I * b‖ ^ 2) fun z hz hzE p a b hl => ?_).trans (hscale C hC)
    exact (ENNReal.ofReal_le_ofReal
      (hdbar z.1 (Ioo_subset_Icc_self hz.1) p a b hl.2.1 (hrel z hz p a b hl))).trans_eq
        (congrArg (fun r => ENNReal.ofReal (C * r)) (areaDensity_eq_of_lift hl).symm)
  -- the edges
  obtain ⟨M, hM⟩ := (isCompact_range L.continuous).exists_bound_of_continuousOn continuousOn_id
  have hM' : ∀ z ∈ T, ‖F z‖ ≤ M := fun z hz => by
    rw [hFdef, stripForm_eq_apply L hz]
    exact hM _ (mem_range_self _)
  obtain ⟨P, l, r, hP, hlim, ha⟩ := hedge.exists_primitive
  have hdir := dirichlet_eq_add hEf hEO hFc hsm hP (fun s hs => (hlim s hs).1)
    (fun s hs => (hlim s hs).2) hM' hfin
  have hle := ENNReal.toReal_le_of_le_ofReal (by positivity) hdb
  refine ⟨E, hEf, hEO, hsm, ?_, ?_, (lintegral_sqLength_off_band_le hEf
    (hEO.trans subset_union_right) hFc hsm hb hedge.edge hM' hfin).trans hdb⟩
  · rw [ha] at hdir
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ z in openStrip, ENNReal.ofReal (sqLength F z))]
  · rw [← ENNReal.ofReal_toReal hfin, hdir, ha]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end FurtherProofs.NeckTriangles

end
