/-
The kernels at the curves of a cell for the complex structure move by translation.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.CentredTransfer
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Proofs.DeformedValues
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Proofs.Vanishing
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Slope

/-!
# Regularity at the curves of a cell

At a curve of a cell for the complex structure a vector of the kernel of any model, completed by
finitely many directions, is the velocity of curves of structures nearer the complex one than the
time.  Over the disc these are maps of the cell, whose velocity is a constant imaginary number, and
elsewhere they are the common points of the generators, so the vector is a translation.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_shift`: the translation of moving values.
* `FloerTheory.BorderedNice.Cell.exists_zero_path`: the curves of nearby structures.
* `FloerTheory.BorderedNice.Cell.movesByTranslation`: **the kernels move by translation**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Asymptotics Function HeegaardFloer BorderedFloer BorderedFloer.Strips
  FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerTheory.BorderedNice.Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)
  {V : Set H.Surface}

/-- **Zeros with the velocity of the parameters zero.**  A vector that the derivative takes to
zero, where finitely many directions complete it, is the velocity of zeros for parameters with
velocity zero. -/
theorem exists_zeros_frozen {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → W → L} {D : W →L[ℝ] L} [FiniteDimensional ℝ D.ker]
    {B : Fin m → L} {w₀ : W}
    (hsmooth : ∃ O : Set (EuclideanSpace ℝ (Fin m) × W), IsOpen O ∧
      ((0 : EuclideanSpace ℝ (Fin m)), w₀) ∈ O ∧ ContDiffOn ℝ ∞ (fun z => Φ z.1 z.2) O ∧
      ∀ (c : EuclideanSpace ℝ (Fin m)) (ξ : W),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) × W => Φ z.1 z.2) (0, w₀) (c, ξ) =
          D ξ + ∑ i, c i • B i)
    (hdir : ∀ l, ∃ (c : Fin m → ℝ) (a : W), D a + ∑ i, c i • B i = l) (h0 : Φ 0 w₀ = 0)
    {v : W} (hv : D v = 0) :
    ∃ (c : ℝ → EuclideanSpace ℝ (Fin m)) (z : ℝ → W), c 0 = 0 ∧ z 0 = w₀ ∧ HasDerivAt c 0 0 ∧
      HasDerivAt z v 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), Φ (c s) (z s) = 0 := by
  obtain ⟨O, hOo, hO, hF, hderiv⟩ := hsmooth
  set F := fun z : EuclideanSpace ℝ (Fin m) × W => Φ z.1 z.2
  set F' := fderiv ℝ F (0, w₀)
  have hD : F'.comp (ContinuousLinearMap.inr ℝ _ _) = D := ContinuousLinearMap.ext fun b => by
    show F' (0, b) = D b
    rw [hderiv 0 b]
    simp
  have hsurj : Surjective F' := fun l => by
    obtain ⟨c, b, hb⟩ := hdir l
    exact ⟨(WithLp.toLp 2 c, b), (hderiv _ b).trans hb⟩
  have : FiniteDimensional ℝ (F'.comp (ContinuousLinearMap.inr ℝ _ _)).ker := by
    rw [hD]
    infer_instance
  have : FiniteDimensional ℝ F'.ker := finiteDimensional_ker_of_comp_inr _
  obtain ⟨Zs, hZ0, hd, hz⟩ := exists_zeros_of_ker (F := F) (z₀ := (0, w₀))
    ((hF.contDiffAt (hOo.mem_nhds hO)).hasStrictFDerivAt (by simp)) hsurj h0
    (v := ((0 : EuclideanSpace ℝ (Fin m)), v)) ((hderiv 0 v).trans (by simp [hv]))
  refine ⟨fun s => (Zs s).1, fun s => (Zs s).2, by simp only [hZ0], by simp only [hZ0], ?_, ?_, hz⟩
  · exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) W).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hd
  · exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) W).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hd

/-- The velocities of the two parts of a path in a product with a subspace. -/
theorem hasDerivAt_components {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Submodule ℝ E} {z : ℝ → A × S} {v : A × S}
    (h : HasDerivAt z v 0) :
    HasDerivAt (fun s => (z s).1) v.1 0 ∧ HasDerivAt (fun s => ((z s).2 : E)) (v.2 : E) 0 :=
  ⟨(ContinuousLinearMap.fst ℝ A S).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h,
    (S.subtypeL.comp (ContinuousLinearMap.snd ℝ A S)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h⟩

section Shift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {j : H.StructureFamily} {x' y' : H.Generator}
  {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {U : ℝ → X → H.Surface} {d : ℝ → X → ℂ} {K : ℝ → H.StructureFamily} {ε : ℝ → ℝ}

/-- **The translation of moving values.**  Values and projections with velocities, that over the
disc are maps of the cell for structures nearer the complex one than the time and elsewhere are
common points of the generators, are translates of the curve up to less than the time. -/
theorem exists_shift
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (w : ℂ), (show ℂ from j s a w) = Complex.I * w)
    (hc : H.IsEmbeddedCurve j x' y' ρs' Pm Pp E u v)
    (hJ : (j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hU0 : U 0 = u) (hd0 : d 0 = v) (hK0 : K 0 = j)
    (hε : ε =o[𝓝[≠] (0 : ℝ)] fun s : ℝ => s) (hε0 : ∀ s, 0 ≤ ε s)
    (hKε : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (w : ℂ),
      ‖(show ℂ from K s t a w) - Complex.I * w‖ ≤ ε s * ‖w‖)
    (hpW : H.puncture ∉ C.param '' ball 0 1)
    (hUc : ∀ r, ContinuousAt (fun t : ℝ × X => U t.1 t.2) (0, r))
    (hdc : ∀ r, Tendsto (fun s => d s r) (𝓝 0) (𝓝 (v r)))
    (hUs : ∀ r₀ ∉ (𝓡∂ 2).boundary X, r₀ ∉ E →
      ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r₀ ∈ ψ.source →
        ∃ h : ℂ, Tendsto (fun t : ℝ × X => t.1⁻¹ • (ψ (U t.1 t.2) - ψ (u t.2)))
          (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀) (𝓝 h))
    (hds : ∀ r₀ ∉ Pm ∪ Pp, ∃ h : ℂ, Tendsto (fun t : ℝ × X => t.1⁻¹ • (d t.1 t.2 - v t.2))
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀) (𝓝 h))
    (hval : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ f, C.IsDiscMap (K s) f ∧
      (∀ r, U s r ∈ C.param '' ball 0 1 → r ∉ Pm ∪ Pp ∧ d s r = f (U s r)) ∧
      (∀ a ∈ C.param '' ball 0 1, ∃ r, U s r = a) ∧
      ∀ r ∉ Pm ∪ Pp, (d s r).re ∈ Ioo (0 : ℝ) 1 → U s r ∈ C.param '' ball 0 1 ∪ x.1 ∩ y.1) :
    ∃ θ : ℝ, ∀ c : StripChart v, Disjoint c.source (Pm ∪ Pp) → EqOn c.toFun v c.source →
      ∀ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ φ.source →
          (fun s => φ (U s r) - φ (u (c.invFun (d s r + ((-θ * s : ℝ) : ℂ) * Complex.I)))) =o[𝓝 0]
            fun s : ℝ => s := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hv := CurveProjection.isStripMap hc
  obtain ⟨f, hf⟩ := hval.choice
  obtain ⟨hf₀, h1₀, h2₀, h3₀⟩ := hf.self_of_nhds
  simp only [hK0] at hf₀
  simp only [hU0, hd0] at h1₀ h2₀ h3₀
  set W := C.param '' ball 0 1
  have hinside : ∀ r, u r ∈ W → r ∉ (𝓡∂ 2).boundary X ∧ r ∉ E ∧ r ∉ Pm ∪ Pp := fun r hr => by
    obtain ⟨hP, he⟩ := h1₀ r hr
    refine ⟨fun hb => ?_, fun hE => hpW ((hc.eq_puncture_iff r).2 hE ▸ hr), hP⟩
    have h1 := hf₀.re_mem _ hr
    rw [← he] at h1
    rcases hv.boundary r hb hP with h0 | h0 <;> simp [h0] at h1
  have hinj : ∀ r r', u r ∈ W → u r' = u r → r' = r := fun r r' hr e => by
    obtain ⟨hP, he⟩ := h1₀ r hr
    obtain ⟨hP', he'⟩ := h1₀ r' (e ▸ hr)
    refine eq_of_completion_eq hc e ?_ fun hE => (hinside r' (e ▸ hr)).2.1 hE
    rw [IsStripMap.completion_of_notMem hP', IsStripMap.completion_of_notMem hP, he', he, e]
  have huc : Continuous u := hc.continuous.1
  -- the difference quotient of the maps of the cell has limits
  have hlim : ∀ a ∈ W, ∃ h : ℂ, Tendsto (fun t : ℝ × H.Surface => (f t.1 t.2 - f 0 t.2) /
      (t.1 : ℂ)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 a) (𝓝 h) := by
    intro a ha
    obtain ⟨r₀, rfl⟩ := h2₀ a ha
    obtain ⟨hrb, hrE, hrP⟩ := hinside r₀ ha
    set l := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 (u r₀)
    have hfst : Tendsto Prod.fst l (𝓝 (0 : ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have hW : ∀ᶠ t in l, t.2 ∈ W := tendsto_snd.eventually (C.isOpen_image.mem_nhds ha)
    obtain ⟨R, hR⟩ := (show ∀ᶠ t in l, ∃ r, U t.1 r = t.2 from
      ((hfst.eventually hf).and hW).mono fun t h => h.1.2.2.1 _ h.2).choice
    have hRt : Tendsto R l (𝓝 r₀) := tendsto_of_value_eq (U := fun z : ℝ × X => U z.1 z.2) hUc
      (fun r e => hinj r₀ r ha (by simpa [hU0] using e)) hfst tendsto_snd hR
    have hT : Tendsto (fun t => (t.1, R t)) l (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 r₀) :=
      tendsto_fst.prodMk hRt
    let ψ := chartAt ℂ (u r₀)
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
      IsManifold.chart_mem_maximalAtlas _
    have hψr : u r₀ ∈ ψ.source := mem_chart_source ℂ _
    obtain ⟨h₁, hh₁⟩ := hUs r₀ hrb hrE ψ hψ hψr
    obtain ⟨h₂, hh₂⟩ := hds r₀ hrP
    have hg : ContDiffAt ℝ ∞ (fun z => f 0 (ψ.symm z)) (ψ (u r₀)) :=
      contMDiffAt_iff_contDiffAt.1 ((hf₀.smooth.contMDiffAt (by
        rw [ψ.left_inv hψr]; exact C.isOpen_image.mem_nhds ha)).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
            (ψ.open_target.mem_nhds (ψ.map_source hψr))))
    have hUR : Tendsto (fun t => U t.1 (R t)) l (𝓝 (u r₀)) :=
      tendsto_snd.congr' (hR.mono fun t h => h.symm)
    have huR : Tendsto (fun t => u (R t)) l (𝓝 (u r₀)) := (huc.tendsto r₀).comp hRt
    have hA : Tendsto (fun t => ψ (U t.1 (R t))) l (𝓝 (ψ (u r₀))) :=
      (ψ.continuousAt hψr).tendsto.comp hUR
    have hB : Tendsto (fun t => ψ (u (R t))) l (𝓝 (ψ (u r₀))) :=
      (ψ.continuousAt hψr).tendsto.comp huR
    have hAB : Tendsto (fun t => t.1⁻¹ • (ψ (U t.1 (R t)) - ψ (u (R t)))) l (𝓝 h₁) :=
      hh₁.comp hT
    have hd : Tendsto (fun t => t.1⁻¹ • (d t.1 (R t) - v (R t))) l (𝓝 h₂) := hh₂.comp hT
    have hcomp := tendsto_slope_comp (σ := fun t : ℝ × H.Surface => t.1)
      (hg.hasStrictFDerivAt (by simp)) hA hB hAB
    refine ⟨_, (hd.sub hcomp).congr' ?_⟩
    filter_upwards [hfst.eventually hf, hW, hR, hUR.eventually (ψ.open_source.mem_nhds hψr),
      huR.eventually (ψ.open_source.mem_nhds hψr),
      huR.eventually (C.isOpen_image.mem_nhds ha)] with t hft hW' hR' hs hs' hsW
    simp only [ψ.left_inv hs, ψ.left_inv hs']
    rw [hR', (h1₀ _ hsW).2, (hft.2.1 _ (by rwa [hR'])).2, hR', ← smul_sub, div_eq_inv_mul,
      Complex.real_smul, Complex.ofReal_inv]
    ring
  obtain ⟨θ, hθ⟩ := exists_velocity_eq hf₀ hj
    (((hf.and hKε).filter_mono nhdsWithin_le_nhds).mono fun s h => ⟨h.1.1, h.2⟩) hε hε0 hlim
  refine ⟨θ, fun c hcP hcv r hr hrb φ hφ hφr => ?_⟩
  set z := fun s : ℝ => d s r + ((-θ * s : ℝ) : ℂ) * Complex.I with hzdef
  have hrP : r ∉ Pm ∪ Pp := disjoint_left.1 hcP hr
  have hz : Tendsto z (𝓝 0) (𝓝 (v r)) := by
    have h1 : Tendsto (fun s : ℝ => ((-θ * s : ℝ) : ℂ) * Complex.I) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    simpa [hzdef] using (hdc r).add h1
  have hre : (c.toFun r).re ∈ Ioo (0 : ℝ) 1 :=
    not_not.1 fun h' => hrb ((c.mem_boundary_iff r hr).2 h')
  have hcr : c.toFun r = v r := hcv hr
  have hinv : Tendsto c.invFun (𝓝 (v r)) (𝓝 r) := by
    have ht : c.target ∈ 𝓝 (c.toFun r) := by
      rw [c.target_eq]
      exact mem_of_superset ((c.open_region.inter isOpen_openStrip).mem_nhds
        ⟨(c.target_eq.subset (c.map_source' hr)).1, hre⟩)
        (inter_subset_inter_right _ openStrip_subset_closedStrip)
    have h := (c.continuousOn_invFun.continuousAt ht).tendsto
    rwa [show c.invFun (c.toFun r) = r from c.left_inv' hr, hcr] at h
  have hUr : Tendsto (fun s => U s r) (𝓝 0) (𝓝 (u r)) := by
    have := (hUc r).tendsto.comp
      (show Tendsto (fun s : ℝ => (s, r)) (𝓝 0) (𝓝 (0, r)) from
        (continuous_id.prodMk continuous_const).tendsto 0)
    simpa [hU0, comp_def] using this
  suffices h : (fun s => φ (U s r) - φ (u (c.invFun (z s)))) =o[𝓝[≠] (0 : ℝ)] fun s : ℝ => s by
    have hz0 : z 0 = c.toFun r := by simp [hzdef, hd0, hcr]
    have h00 : φ (U 0 r) - φ (u (c.invFun (z 0))) = 0 := by
      rw [hz0, show c.invFun (c.toFun r) = r from c.left_inv' hr, hU0, sub_self]
    have h' := h.sup ((isLittleO_pure (f'' := fun s => φ (U s r) - φ (u (c.invFun (z s))))
      (g'' := fun s : ℝ => s)).2 h00)
    rwa [nhdsNE_sup_pure] at h'
  by_cases hW : u r ∈ W
  · -- over the disc the values move along the curve
    have hWs : ∀ᶠ s in 𝓝 (0 : ℝ), U s r ∈ W := hUr.eventually (C.isOpen_image.mem_nhds hW)
    obtain ⟨R, hR⟩ := (hWs.mono fun s h => h2₀ _ h).choice
    have hRt : Tendsto R (𝓝 0) (𝓝 r) :=
      tendsto_of_value_eq (U := fun z : ℝ × X => U z.1 z.2) (y := fun _ : ℝ => (0 : ℝ)) hUc
        (fun r' e => hinj r r' hW (by simpa [hU0] using e)) tendsto_const_nhds hUr
        (hR.mono fun s h => by simpa [hU0] using h)
    have hslope := (hθ _ hW).comp
      (tendsto_id.prodMk (hUr.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))))
    have hdiff : (fun s => f 0 (U s r) - z s) =o[𝓝[≠] (0 : ℝ)] fun s : ℝ => s := by
      refine isLittleO_iff.2 fun η hη => ?_
      filter_upwards [hslope (ball_mem_nhds _ hη), nhdsWithin_le_nhds hWs,
        nhdsWithin_le_nhds hf, self_mem_nhdsWithin] with s hs hsW hfs hs0
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
      have e : f 0 (U s r) - z s =
          -((s : ℂ) * ((f s (U s r) - f 0 (U s r)) / (s : ℂ) - (θ : ℂ) * Complex.I)) := by
        rw [mul_sub, mul_div_cancel₀ _ hs']
        simp only [hzdef, (hfs.2.1 r hsW).2, Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      rw [e, norm_neg, norm_mul, Complex.norm_real, mul_comm η]
      exact mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hs).le (norm_nonneg _)
    have hG := (contDiffAt_reading hJ (isSimpleCurve_of_isCurve hc) hcP hr hrb hφ
      hφr).hasStrictFDerivAt (by simp)
    rw [hcr] at hG
    have hf0 : Tendsto (fun s => f 0 (U s r)) (𝓝 0) (𝓝 (v r)) := by
      rw [(h1₀ r hW).2]
      exact ((hf₀.smooth.continuousOn.continuousAt (C.isOpen_image.mem_nhds hW)).tendsto).comp hUr
    refine ((hG.isBigO_sub.comp_tendsto ((hf0.prodMk_nhds hz).mono_left nhdsWithin_le_nhds))
      |>.trans_isLittleO hdiff).congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds hR, nhdsWithin_le_nhds hWs,
      nhdsWithin_le_nhds (hRt.eventually (c.open_source.mem_nhds hr))] with s hRs hsW hsc
    have e : c.invFun (f 0 (U s r)) = R s := by
      rw [← hRs, ← (h1₀ (R s) (by rwa [hRs])).2, ← hcv hsc]
      exact c.left_inv' hsc
    simp only [comp_apply, e, hRs]
  · -- elsewhere they stand still
    have hvr : (v r).re ∈ Ioo (0 : ℝ) 1 := hcr ▸ hre
    have ha : u r ∈ x.1 ∩ y.1 := (h3₀ r hrP hvr).resolve_left hW
    have hN := C.eq_of_mem_disc_or_common ha
    have hI : {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 (v r) :=
      (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hvr
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), U s r = u r := by
      filter_upwards [hUr.eventually hN, (hdc r).eventually hI, hf] with s hs hd hfs
      exact hs (hfs.2.2.2 r hrP hd)
    have h2 : ∀ᶠ r' in 𝓝 r, u r' = u r := by
      filter_upwards [(huc.tendsto r).eventually hN,
        ((hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hrP)).tendsto
          ).eventually hI, hv.finite.isClosed.isOpen_compl.mem_nhds hrP] with r' hs hd hP
      exact hs (h3₀ r' hP hd)
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds ((hinv.comp hz).eventually h2)]
      with s hs hs'
    rw [hs, comp_apply] at *
    rw [hs', sub_self]

end Shift

section Path

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P} {u : X → H.Surface}
  {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hp : 2 < p) (hp' : p ≠ ⊤)
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L') {j : H.structuresSplitOver V}
  {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
  (hdom : ((0 : M.data.Parameter), ξ) ∈
    M.structureDomain hv (M.isFrame hbd hv) (ContinuousLinearMap.id ℝ M.data.Parameter))
  (hzero : M.structureEquation hv (M.isFrame hbd hv) hL' hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) j (0, ξ) = 0)
  (hfred : ((M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) j (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ M.data.Parameter _)).IsFredholm)
  {m : ℕ} (Y : Fin m → DirectionOf H V)
  (hdir : ∀ l, ∃ (c : Fin m → ℝ)
    (a : M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p),
      M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) j (0, ξ) a +
        ∑ i, c i • M.structureDirection hv (M.isFrame hbd hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) (Y i) j (0, ξ) = l)

include hp hdom hzero hfred hdir in
/-- **The curves of nearby structures.**  A vector of the kernel of a zero completed by finitely
many directions is the velocity of zeros for parameters of the directions with velocity zero. -/
theorem exists_zero_path {a : M.data.Parameter ×
      (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (ha : M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) j (0, ξ) a = 0) :
    ∃ (c : ℝ → EuclideanSpace ℝ (Fin m))
      (z : ℝ → M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p),
      c 0 = 0 ∧ z 0 = (0, ξ) ∧ HasDerivAt c 0 0 ∧ HasDerivAt z a 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), M.structureEquation hv (M.isFrame hbd hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) (directionFamily j Y (c s)) (z s) = 0 := by
  obtain ⟨-, -, hfam0, -, -⟩ := directionFamily_spec j Y
  have := (M.cover.system hv (M.isFrame hbd hv)).completeSpace_sections hp hp'
  have := (M.cover.system hv hL').completeSpace_values (p := p) hp'
  have : CompleteSpace M.data.Parameter := FiniteDimensional.complete ℝ _
  have := hfred.finite_ker
  have : FiniteDimensional ℝ (M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) j (0, ξ)).ker :=
    finiteDimensional_ker_of_comp_inr _
  exact exists_zeros_frozen
    (W := M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p)
    (L := (M.cover.system hv hL').values p)
    (Φ := fun c => M.structureEquation hv (M.isFrame hbd hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) (directionFamily j Y c))
    (M.exists_smooth_structureEquation (hv := hv) (hL := M.isFrame hbd hv) (hL' := hL')
      (hp' := hp') (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) hp j Y hdom)
    hdir (by rw [hfam0]; exact hzero) ha

end Path

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 400000 in
include C in
/-- **The kernels at the curves of a cell for the complex structure move by translation.** -/
theorem movesByTranslation {j : H.structuresSplitOver V}
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (w : ℂ),
      (show ℂ from j.1 s a w) = Complex.I * w)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} :
    MovesByTranslation (fun K : H.structuresSplitOver V =>
      tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) p j w := by
  intro X _ cs _ _ P _ _ J U₀ p₀ u v Pm Pp E ι κ _ _ M x' y' ρs' hc hv hp' L' hL' δ δ₁ hδ hδ₁ hlt ξ
    hread hu hw hdom hzero hfred m Y hdir hsol a ha
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨c, z, hc0, hz0, hcd, hzd, hz⟩ :=
    exists_zero_path M hv hc.boundary hp hp' hL' hdom hzero hfred Y hdir ha
  obtain ⟨-, -, hfam0, hfamc, -⟩ := directionFamily_spec j Y
  obtain ⟨Cb, hCb⟩ := exists_norm_directionFamily_sub_le j Y hj
  obtain ⟨hbd, hηd⟩ := hasDerivAt_components hzd
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ → M.data.Parameter, ∀ s, b s = (z s).1 := ⟨_, fun _ => rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ → Fin M.cover.size → TR.StripSections 1 p,
      ∀ s, η s = (z s).2.1 := ⟨_, fun _ => rfl⟩
  replace hbd : HasDerivAt b a.1 0 := (funext hbdef).symm ▸ hbd
  replace hηd : HasDerivAt η a.2.1 0 := (funext hηdef).symm ▸ hηd
  have hb0 : b 0 = 0 := by rw [hbdef, hz0]
  have hη0 : η 0 = ξ.1 := by rw [hηdef, hz0]
  have hct : Tendsto c (𝓝 0) (𝓝 0) := hc0 ▸ hcd.continuousAt.tendsto
  have hbt : Tendsto b (𝓝 0) (𝓝 0) := hb0 ▸ hbd.continuousAt.tendsto
  have hηt : Tendsto η (𝓝 0) (𝓝 ξ.1) := hη0 ▸ hηd.continuousAt.tendsto
  have hzt : Tendsto (fun s => (directionFamily j Y (c s), z s)) (𝓝 0)
      (𝓝 (j, ((0 : M.data.Parameter), ξ))) :=
    ((hfam0 ▸ hfamc.tendsto).comp hct).prodMk_nhds (hz0 ▸ hzd.continuousAt.tendsto)
  have hcont := M.eventually_continuous_curve hv hc.boundary hp hδ hδ₁ hlt hread hp'
  have hsol' : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ w'', w'' ∈ tautMaps H
      ((directionFamily j Y (c s)).1 : H.StructureFamily) x y n ρs ∧
      IsTautological H Pm Pp (M.curve (η s)) (M.data.deform (b s)) w'' := by
    filter_upwards [hzt.eventually (hsol univ univ_mem), hz] with s hs hs0
    rw [hbdef, hηdef]
    obtain ⟨w'', -, h1, h2⟩ := hs hs0
    exact ⟨w'', h1, h2⟩
  have hPm : Pm.ncard = H.genus := by
    rw [← hc.asymptotic.1.1.ncard_image, hc.asymptotic.1.2, CurveProjection.ncard_generator]
  have hval : ∀ᶠ s in 𝓝 (0 : ℝ), H.puncture ∉ C.param '' ball 0 1 ∧ ∃ f,
      C.IsDiscMap ((directionFamily j Y (c s)).1 : H.StructureFamily) f ∧
      (∀ r, M.curve (η s) r ∈ C.param '' ball 0 1 →
        r ∉ Pm ∪ Pp ∧ M.data.deform (b s) r = f (M.curve (η s) r)) ∧
      (∀ a ∈ C.param '' ball 0 1, ∃ r, M.curve (η s) r = a) ∧
      ∀ r ∉ Pm ∪ Pp, (M.data.deform (b s) r).re ∈ Ioo (0 : ℝ) 1 →
        M.curve (η s) r ∈ C.param '' ball 0 1 ∪ x.1 ∩ y.1 := by
    filter_upwards [hsol', hbt.eventually (M.data.eventually_exists_adapted hv),
      hηt.eventually hcont] with s ⟨w'', hw''S, hw''T⟩ hs hcs
    exact C.exists_discMap_deform M.data hPm hs hcs.1 (directionFamily j Y (c s)).2 hw''T
      hw''S
  have hUc : ∀ r, ContinuousAt (fun t : ℝ × X => M.curve (η t.1) t.2) (0, r) := fun r =>
    (hcont.self_of_nhds.2 r).comp_of_eq
      ((hηd.continuousAt.comp (f := Prod.fst) (x := ((0 : ℝ), r)) continuousAt_fst).prodMk
        continuousAt_snd) (by simp only [Function.comp_apply, hη0])
  obtain ⟨L, hL⟩ := M.data.exists_norm_deform_sub_le
  have hdc : ∀ r, Tendsto (fun s => M.data.deform (b s) r) (𝓝 0) (𝓝 (v r)) := fun r => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_)
      (by simpa using (hbt.norm.const_mul L))
    simpa [M.data.deform_zero] using hL (b s) 0 r
  have hε : (fun s => |Cb| * ‖c s‖) =o[𝓝[≠] (0 : ℝ)] fun s : ℝ => s := by
    have h := (hasDerivAt_iff_isLittleO.1 hcd).norm_left.const_mul_left |Cb|
    simpa [hc0] using h.mono nhdsWithin_le_nhds
  obtain ⟨θ, hθ⟩ := C.exists_shift (U := fun s => M.curve (η s))
    (d := fun s => M.data.deform (b s))
    (K := fun s => ((directionFamily j Y (c s)).1 : H.StructureFamily)) hj hc j.2
    (by simp only [hη0, hu]) (by simp only [hb0, M.data.deform_zero])
    (by simp only [hc0, hfam0]; rfl)
    hε (fun s => by positivity)
    ((hct.eventually hCb).mono fun s h t ht q w' => (h t ht q w').trans
      (by gcongr; exact le_abs_self _))
    hval.self_of_nhds.1 hUc hdc
    (fun r₀ hr hrE ψ hψ hψr => by
      obtain ⟨h, hh⟩ := exists_tendsto_slope_curve M hv hc.boundary hp hp' hδ hδ₁ hlt hread hηd hη0
        hr hrE hψ (by rwa [hu])
      exact ⟨h, by simpa only [hu] using hh⟩)
    (fun r₀ hr => ⟨_, tendsto_slope_deform M hv hbd hb0 hr⟩)
    (hval.mono fun s h => h.2)
  exact ⟨b, η, fun s => -θ * s, hb0, hη0, by simp, by fun_prop, hbd, hηd,
    (hηt.eventually (M.eventually_curve_eq hv hc.boundary hp hp' hδ hδ₁ hlt hread)).mono
      fun s h i q hq => (h i q hq).1, hθ⟩

end FloerTheory.BorderedNice.Cell
