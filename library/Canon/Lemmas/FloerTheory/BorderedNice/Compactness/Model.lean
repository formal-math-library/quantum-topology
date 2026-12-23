/-
The disc model of a curve of a cell.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.FloerTheory.BorderedNice.ClassificationMap
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Edges
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.TautologicalLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# The model

The projection to the strip of a curve of a cell, read on a parametrisation of the closed disc of
the cell, extends off the corners to a disc model: its dilatation is that of the structure, and
its limits at the circle exist as its real part tends to the values of the edges.  It goes to the
ends at the corners in the middle of the strip and reads the tautological map.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_model`: the model.
* `FloerTheory.BorderedNice.dense_nodup`: distinct points over a dense set.
-/

open Set Filter Metric HeegaardFloer BorderedFloer SymmetricProductSpace DiscBranchedCover
open scoped Real Topology Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

/-- An almost complex linear map from a bound on the structure it intertwines with `i`. -/
theorem norm_apply_sub_le {A : ℂ →L[ℝ] ℂ} {μ : ℂ} {ε : ℝ} (hμ : ‖μ‖ ≤ ε) (hε : ε ≤ 1 / 4)
    (h : A Complex.I - Complex.I * A 1 = A μ) :
    ‖A Complex.I - Complex.I * A 1‖ ≤ 3 * ε * ‖A 1‖ := by
  have hv : ‖A μ‖ ≤ ε * (‖A 1‖ + ‖A Complex.I‖) := by
    have e : A μ = μ.re • A 1 + μ.im • A Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg A (by simp [Complex.re_add_im] : μ = μ.re • (1 : ℂ) + μ.im • Complex.I)
    rw [e, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm μ).trans hμ) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm μ).trans hμ) (norm_nonneg _)
  have hε0 : 0 ≤ ε := (norm_nonneg μ).trans hμ
  have hI : ‖A Complex.I‖ ≤ ‖A 1‖ + ‖A μ‖ := by
    rw [← h]
    refine (norm_le_norm_add_norm_sub' (A Complex.I) (Complex.I * A 1)).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [h]
  nlinarith [norm_nonneg (A 1), norm_nonneg (A Complex.I), mul_le_mul_of_nonneg_right hε
    (norm_nonneg (A Complex.I))]

namespace Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}
  (C : Cell H x y ρs n) {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ)
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {J : H.StructureFamily} {V : Set H.Surface} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)

include hΦ h hn hJ in
/-- At the circle and at the corners: a point of the source over the limit of points of the open
disc, with the limit of their strip coordinates. -/
theorem exists_source_point {f : H.Surface → ℂ}
    (hfu : ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q) {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    {l : Filter ℂ} [l.NeBot] (hl : l ≤ 𝓝[ball 0 1] p) :
    ∃ q, u q = Φ p ∧ u q ∈ C.param '' closedBall 0 1 ∧ q ∈ (𝓡∂ 2).boundary X ∧
      ∃ U : Ultrafilter ℂ, (U : Filter ℂ) ≤ l ∧ ∃ γ : ℂ → X,
        Tendsto γ (U : Filter ℂ) (𝓝[≠] q) ∧
        ∀ᶠ z in (U : Filter ℂ), f (Φ z) = v (γ z) := by
  obtain ⟨q₁, -⟩ : (Pm ∩ u ⁻¹' (C.param '' closedBall 0 1)).Nonempty := by
    obtain ⟨q, hq, -⟩ := (C.bijOn_punctures h).1.surjOn
      (C.bot_eq ▸ mem_image_of_mem _ (mem_Iio.2 C.sides_pos))
    exact ⟨q, hq⟩
  have : Nonempty X := ⟨q₁⟩
  set U := Ultrafilter.of l
  have hU : (U : Filter ℂ) ≤ 𝓝[ball 0 1] p := (Ultrafilter.of_le l).trans hl
  have hW := C.bijOn_interior h hn hJ
  set γ : ℂ → X := fun z => Function.invFunOn u (u ⁻¹' (C.param '' ball 0 1)) (Φ z)
  have hball : ∀ᶠ z in (U : Filter ℂ), z ∈ ball (0 : ℂ) 1 := hU self_mem_nhdsWithin
  have hγ : ∀ z ∈ ball (0 : ℂ) 1, u (γ z) = Φ z := fun z hz =>
    Function.invFunOn_eq (hW.surjOn (hΦ.bijOn_ball.mapsTo hz))
  obtain ⟨q, -, hq⟩ := (isCompact_univ (X := X)).ultrafilter_le_nhds (U.map γ) (by simp)
  have hq' : Tendsto γ (U : Filter ℂ) (𝓝 q) := hq
  have huq : u q = Φ p := by
    refine tendsto_nhds_unique (((h.continuous.1.tendsto q).comp hq').congr'
      (hball.mono fun z hz => hγ z hz)) ?_
    exact ((hΦ.continuousOn p (sphere_subset_closedBall hp)).mono
      ball_subset_closedBall).mono_left hU
  have hmem : u q ∈ C.param '' closedBall 0 1 :=
    huq ▸ hΦ.bijOn.mapsTo (sphere_subset_closedBall hp)
  have hb : q ∈ (𝓡∂ 2).boundary X := by_contra fun hb =>
    (hΦ.mem_edges hp).2 (huq ▸ (C.mem_disc_iff h hn hJ).2 ⟨hmem, hb⟩)
  refine ⟨q, huq, hmem, hb, U, Ultrafilter.of_le l, γ, tendsto_nhdsWithin_iff.2 ⟨hq', ?_⟩, ?_⟩
  · filter_upwards [hball] with z hz hzq
    exact (hΦ.mem_edges hp).2
      (huq ▸ (mem_singleton_iff.1 hzq) ▸ (hγ z hz).symm ▸ hΦ.bijOn_ball.mapsTo hz)
  · filter_upwards [hball] with z hz
    rw [← hγ z hz]
    exact hfu _ ((hγ z hz).symm ▸ hΦ.bijOn_ball.mapsTo hz)

include hΦ h hn hJ in
/-- The real part tends to the values of the edges. -/
theorem tendsto_re {f : H.Surface → ℂ}
    (hfu : ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q) {p : ℂ}
    (hp : p ∈ sphere (0 : ℂ) 1 \ C.cornerSet Φ) :
    Tendsto (fun z => (f (Φ z)).re) (𝓝[ball 0 1] p) (𝓝 (C.edgeValue Φ p)) := by
  refine tendsto_def.2 fun N hN => by_contra fun hbad => ?_
  have : NeBot (𝓝[ball (0 : ℂ) 1] p ⊓ 𝓟 {z | (f (Φ z)).re ∉ N}) :=
    frequently_mem_iff_neBot.1 (not_eventually.1 hbad)
  obtain ⟨q, huq, hmem, hb, U, hU, γ, hγ, hval⟩ :=
    C.exists_source_point hΦ h hn hJ hfu hp.1
      (l := 𝓝[ball (0 : ℂ) 1] p ⊓ 𝓟 {z | (f (Φ z)).re ∉ N}) inf_le_left
  have hP : q ∉ Pm ∪ Pp := by
    rintro (hq | hq)
    · exact hp.2 ⟨hp.1, huq ▸ .inl ((C.bijOn_punctures h).1.mapsTo ⟨hq, hmem⟩)⟩
    · exact hp.2 ⟨hp.1, huq ▸ .inr ((C.bijOn_punctures h).2.mapsTo ⟨hq, hmem⟩)⟩
  have hval' : (v q).re = C.edgeValue Φ p := by
    rcases C.boundary_mem_edges h hn hJ hmem hP hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [edgeValue, if_pos (huq ▸ h2), h1]
    · rw [edgeValue, if_neg fun hα => hp.2 ⟨hp.1, C.mem_corner_of_mem_both hα (huq ▸ h2)⟩, h1]
  have hcont : ContinuousAt v q := h.continuous.2.continuousAt
    ((h.punctures.1.subset subset_union_left).isClosed.isOpen_compl.mem_nhds hP)
  have hlim : Tendsto (fun z => (f (Φ z)).re) (U : Filter ℂ) (𝓝 (C.edgeValue Φ p)) :=
    hval' ▸ (((Complex.continuous_re.tendsto _).comp
      (hcont.tendsto.comp (hγ.mono_right nhdsWithin_le_nhds))).congr'
        (hval.mono fun z hz => congrArg Complex.re hz.symm))
  obtain ⟨z, hz, hz'⟩ := ((hlim.eventually_mem hN).and
    (hU.trans inf_le_right (mem_principal_self _))).exists
  exact hz' hz

include hΦ h hn hJ in
/-- In the middle of the strip the model goes to the ends at the corners. -/
theorem isEndAt {f : H.Surface → ℂ}
    (hfu : ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q) {p : ℂ} (hp : p ∈ C.cornerSet Φ) :
    IsEndAt (f ∘ Φ) (C.cornerSign Φ p) p := by
  intro ε hε M
  by_contra hbad
  set A := {z | (f (Φ z)).re ∈ Icc ε (1 - ε) ∧ M ≤ C.cornerSign Φ p * (f (Φ z)).im}
  have : NeBot (𝓝[ball (0 : ℂ) 1] p ⊓ 𝓟 A) := frequently_mem_iff_neBot.1
    ((not_eventually.1 hbad).mono fun z hz => by
      simpa [A, Classical.not_imp, and_assoc] using hz)
  obtain ⟨q, huq, hmem, hb, U, hU, γ, hγ, hval⟩ :=
    C.exists_source_point hΦ h hn hJ hfu hp.1 (l := 𝓝[ball (0 : ℂ) 1] p ⊓ 𝓟 A) inf_le_left
  have hA : ∀ᶠ z in (U : Filter ℂ), (v (γ z)).re ∈ Icc ε (1 - ε) ∧
      M ≤ C.cornerSign Φ p * (v (γ z)).im :=
    ((show ∀ᶠ z in (U : Filter ℂ), z ∈ A from
      hU.trans inf_le_right (mem_principal_self A)).and hval).mono fun z hz => hz.2 ▸ hz.1
  have hends : (Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot ∧ C.cornerSign Φ p = 1) ∨
      (Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop ∧ C.cornerSign Φ p = -1) := by
    by_cases hP : q ∈ Pm ∪ Pp
    · rcases hP with hq | hq
      · exact .inl ⟨h.tendsto.1 q hq,
          if_pos (huq ▸ (C.bijOn_punctures h).1.mapsTo ⟨hq, hmem⟩)⟩
      · exact .inr ⟨h.tendsto.2 q hq, if_neg fun hx =>
          ((C.bijOn_punctures h).2.mapsTo ⟨hq, hmem⟩).2 (huq.symm ▸ hx.1)⟩
    · exfalso
      have hcont : ContinuousAt v q := h.continuous.2.continuousAt
        ((h.punctures.1.subset subset_union_left).isClosed.isOpen_compl.mem_nhds hP)
      have hre : (v q).re ∈ Icc ε (1 - ε) := isClosed_Icc.mem_of_tendsto
        ((Complex.continuous_re.tendsto _).comp
          (hcont.tendsto.comp (hγ.mono_right nhdsWithin_le_nhds))) (hA.mono fun z hz => hz.1)
      rcases C.boundary_mem_edges h hn hJ hmem hP hb with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [hre.1, hre.2]
  rcases hends with ⟨ht, hs⟩ | ⟨ht, hs⟩
  · obtain ⟨z, h1, h2⟩ := (((ht.comp hγ).eventually (eventually_lt_atBot M)).and hA).exists
    rw [hs, one_mul] at h2
    exact (h2.2.trans_lt h1).false
  · obtain ⟨z, h1, h2⟩ := (((ht.comp hγ).eventually (eventually_gt_atTop (-M))).and hA).exists
    rw [hs] at h2
    simp only [Function.comp_apply] at h1
    linarith [h2.2]

include hΦ h hn hJ in
/-- **The model of a curve.** -/
theorem exists_model {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : Strips.IsTautological H Pm Pp u v w) {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hdil : ∀ a ∈ C.param '' closedBall 0 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ξ : ℂ,
      let η : ℂ := J s a ξ
      ‖η - Complex.I * ξ‖ ≤ ε * ‖ξ‖) :
    ∃ f : ℂ → ℂ, IsDiscModel (C.cornerSet Φ) (C.edgeValue Φ) (3 * ε) f ∧
      (∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Ioo (0 : ℝ) 1) ∧
      (∀ p ∈ C.cornerSet Φ, IsEndAt f (C.cornerSign Φ p) p) ∧
      IsReadBy (x.1 ∩ y.1) Φ w f := by
  obtain ⟨f, hfu, hfs, hfeq⟩ := C.exists_map h hn hJ
  set fd : ℂ → ℂ := f ∘ Φ
  have hWm : ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ C.param '' ball 0 1 := hΦ.bijOn_ball.mapsTo
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (fd z).re ∈ Ioo (0 : ℝ) 1 := fun z hz => (hfeq _ (hWm z hz)).1
  have hfd : ContDiffOn ℝ 2 fd (ball 0 1) :=
    (contMDiffOn_iff_contDiffOn.1 (hfs.comp
      (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball hΦ.holomorphic)
      hWm)).of_le (WithTop.coe_le_coe.2 le_top)
  have halmost : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ fd z Complex.I - Complex.I * fderiv ℝ fd z 1‖ ≤
      3 * ε * ‖fderiv ℝ fd z 1‖ := by
    intro z hz
    set a := Φ z
    have hΦd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ z :=
      hΦ.holomorphic.mdifferentiableAt (isOpen_ball.mem_nhds hz)
    have hψ : DifferentiableAt ℂ (chartAt ℂ a ∘ Φ) z := by
      have h2 := (mdifferentiableAt_iff _ _).1 hΦd
      simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq,
        differentiableWithinAt_univ] using h2.2
    set c := deriv (chartAt ℂ a ∘ Φ) z
    have hΦr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z :=
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball
        hΦ.holomorphic).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hfr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a :=
      (hfs.contMDiffAt (C.isOpen_image.mem_nhds (hWm z hz))).mdifferentiableAt (by simp)
    set T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a
    have hd : ∀ μ : ℂ, fderiv ℝ fd z μ = T (μ * c) := fun μ => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp z hfr hΦr]
      refine congrArg T ?_
      refine (Strips.Adjunction.mfderiv_eq_fderiv_chart hΦr μ).trans ?_
      rw [(hψ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      show μ • c = μ * c
      rw [smul_eq_mul]
    by_cases hc : c = 0
    · simp [hd, hc]
    have hs : (f a).re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hre z hz)
    set η : ℂ := J (f a).re a c
    set μ : ℂ := (Complex.I * c - η) / c
    have hμ : ‖μ‖ ≤ ε := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hc), norm_sub_rev]
      exact hdil a (hΦ.bijOn.mapsTo (ball_subset_closedBall hz)) _ hs c
    refine norm_apply_sub_le hμ (by linarith) ?_
    simp only [hd, one_mul, μ, div_mul_cancel₀ _ hc, map_sub]
    exact congrArg (fun e => T (Complex.I * c) - e) ((hfeq a (hWm z hz)).2 c).symm
  have hedge : ∀ p ∈ sphere (0 : ℂ) 1 \ C.cornerSet Φ,
      Tendsto (fun z => (fd z).re) (𝓝[ball 0 1] p) (𝓝 (C.edgeValue Φ p)) :=
    fun p hp => C.tendsto_re hΦ h hn hJ hfu hp
  have hF : C.cornerSet Φ ⊆ sphere 0 1 := sep_subset _ _
  have hext : ∀ p ∈ closedBall (0 : ℂ) 1 \ C.cornerSet Φ,
      ∃ L, Tendsto fd (𝓝[ball 0 1] p) (𝓝 L) := by
    rintro p ⟨hp, hpF⟩
    rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with hlt | heq
    · exact ⟨_, (hfd.continuousOn p (mem_ball_zero_iff.2 hlt)).tendsto⟩
    have hp' : p ∈ sphere (0 : ℂ) 1 \ C.cornerSet Φ := ⟨mem_sphere_zero_iff_norm.2 heq, hpF⟩
    have hg : ∀ᶠ z in 𝓝 p, z ∈ sphere (0 : ℂ) 1 → z ∉ C.cornerSet Φ ∧
        C.edgeValue Φ z = C.edgeValue Φ p := by
      have h1 := eventually_nhdsWithin_iff.1 ((hΦ.continuousOn_edgeValue p hp').eventually
        (ball_mem_nhds _ one_half_pos))
      filter_upwards [h1, hΦ.finite_cornerSet.isClosed.isOpen_compl.mem_nhds hpF] with z hz hzF hzS
      refine ⟨hzF, ?_⟩
      have hd := hz ⟨hzS, hzF⟩
      simp only [edgeValue] at hd ⊢
      split_ifs with a b b <;> first | rfl | norm_num [a, b, Real.dist_eq] at hd
    exact exists_tendsto_of_re_tendsto hfd (fun z hz => (halmost z hz).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) heq
      (Eventually.of_forall fun z hz => Ioo_subset_Icc_self (hre z hz))
      (c := C.edgeValue Φ p) (by unfold edgeValue; split_ifs <;> simp)
      (hg.mono fun z hz hzS => (hz hzS).2 ▸ hedge z ⟨hzS, (hz hzS).1⟩)
  set fb := extendFrom (ball (0 : ℂ) 1) fd
  have hcl : closedBall (0 : ℂ) 1 \ C.cornerSet Φ ⊆ closure (ball 0 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact sdiff_subset
  have heq : EqOn fb fd (ball 0 1) := fun z hz => extendFrom_extends hfd.continuousOn z hz
  have hev : ∀ z ∈ ball (0 : ℂ) 1, fb =ᶠ[𝓝 z] fd := fun z hz =>
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq
  refine ⟨fb, ⟨hfd.congr heq, continuousOn_extendFrom hcl hext, fun z hz => ?_,
    fun z hz => heq hz ▸ Ioo_subset_Icc_self (hre z hz), fun z hz => ?_⟩,
    fun z hz => heq hz ▸ hre z hz, fun p hp δ hδ M => ?_, fun z hz a => ?_⟩
  · rw [(hev z hz).fderiv_eq]
    exact halmost z hz
  · have hmem : z ∈ closedBall (0 : ℂ) 1 \ C.cornerSet Φ :=
      ⟨sphere_subset_closedBall hz.1, hz.2⟩
    have : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hmem)
    exact tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp
      (tendsto_extendFrom (hext z hmem))) (hedge z hz)
  · filter_upwards [C.isEndAt hΦ h hn hJ hfu hp δ hδ M, eventually_mem_nhdsWithin] with z h1 h2
    rw [heq h2]
    exact h1
  · obtain ⟨w', hw', hpts, -⟩ := (Strips.isSimpleCurve_of_isCurve h).exists_isTautological
    have hz' : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 hz
    set c := stripInv (z : ℂ)
    have hc : c.re ∈ Ioo (0 : ℝ) 1 :=
      ⟨HeegaardFloer.re_stripInv_pos hz', HeegaardFloer.re_stripInv_lt_one hz'⟩
    have hval : w z = FloerAnalysis.stripForm w' (c.re, c.im) := by
      rw [hw'.unique hw, FloerAnalysis.stripForm, show ((c.re : ℂ) + c.im * Complex.I) = c from
        Complex.re_add_im c, HeegaardFloer.stripMap_stripInv hz',
        FloerAnalysis.StripDisc.diskExtension_apply z.2]
    rw [hval, hpts (c.re, c.im) (Ioo_subset_Icc_self hc) a]
    simp only [Complex.re_add_im]
    constructor
    · rintro ⟨q, hq, hvq, rfl⟩
      by_cases hmem : u q ∈ C.param '' closedBall 0 1
      · have hb : q ∉ (𝓡∂ 2).boundary X := fun hb => by
          rcases C.boundary_mem_edges h hn hJ hmem hq hb with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
            rw [hvq] at h1 <;> linarith [hc.1, hc.2]
        have hW := (C.mem_disc_iff h hn hJ).2 ⟨hmem, hb⟩
        obtain ⟨ζ, hζ, hζq⟩ := hΦ.bijOn_ball.surjOn hW
        refine .inr ⟨ζ, hζ, ?_, hζq⟩
        rw [heq hζ, show fd ζ = f (Φ ζ) from rfl, hζq, hfu q hW, hvq]
        exact HeegaardFloer.stripMap_stripInv hz'
      · obtain ⟨b, hb, hcomp, -⟩ := C.trivial_of_notMem h hn hJ hmem
        exact .inl (by rw [hcomp mem_connectedComponent]; exact hb)
    · rintro (hcom | ⟨ζ, hζ, hst, rfl⟩)
      · obtain ⟨q, hq, rfl⟩ : a ∈ u '' Pm := h.asymptotic.1.2 ▸ hcom.1
        obtain ⟨b, -, hcomp, hbij⟩ := C.trivial_of_notMem h hn hJ (C.common _ hcom)
        obtain ⟨r, hr, hvr⟩ := hbij.surjOn (show c ∈ StripCover.closedStrip from
          Ioo_subset_Icc_self hc)
        exact ⟨r, hr.2, hvr, by rw [hcomp hr.1, hcomp mem_connectedComponent]⟩
      · obtain ⟨q, hq, hqu⟩ := (C.bijOn_interior h hn hJ).surjOn (hWm ζ hζ)
        obtain ⟨hqD, hqb⟩ := (C.mem_disc_iff h hn hJ).1 hq
        refine ⟨q, fun hP => hqb (h.punctures.2.1 (.inl hP)), ?_, hqu⟩
        rw [← hfu q hq, hqu]
        have e : stripInv (stripMap (fd ζ)) = c := by
          rw [← heq hζ, hst]
        rw [← e, FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self (hre ζ hζ))]
        rfl

omit [CompactSpace X] [BorderedRiemannSurface X] in
include h in
/-- **Over a dense set the points are distinct.** -/
theorem _root_.FloerTheory.BorderedNice.dense_nodup
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : Strips.IsTautological H Pm Pp u v w) :
    Dense {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1 ∧ (points (w z)).Nodup} := by
  obtain ⟨B, hB, hBw⟩ := hw
  set B' : Set ℂ := (fun p : ℝ × ℝ => stripMap (p.1 + p.2 * Complex.I)) '' B
  have hsub : ball (0 : ℂ) 1 \ B' ⊆ Subtype.val ''
      {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1 ∧ (points (w z)).Nodup} := by
    rintro z ⟨hz, hzB⟩
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    refine ⟨⟨z, ball_subset_closedBall hz⟩, ⟨hz, ?_⟩, rfl⟩
    set c := stripInv z
    have hc : c.re ∈ Ioo (0 : ℝ) 1 :=
      ⟨HeegaardFloer.re_stripInv_pos hz', HeegaardFloer.re_stripInv_lt_one hz'⟩
    obtain ⟨s, hs, hsw⟩ := hBw (c.re, c.im) (fun hB' => hzB ⟨_, hB', by
      simp only [Complex.re_add_im]; exact HeegaardFloer.stripMap_stripInv hz'⟩) hc
    have hval : w ⟨z, ball_subset_closedBall hz⟩ = FloerAnalysis.stripForm w (c.re, c.im) := by
      rw [FloerAnalysis.stripForm, show ((c.re : ℂ) + c.im * Complex.I) = c from
        Complex.re_add_im c, HeegaardFloer.stripMap_stripInv hz',
        FloerAnalysis.StripDisc.diskExtension_apply (ball_subset_closedBall hz)]
    rw [hval, hsw]
    refine s.nodup.map_on fun q hq q' hq' e => h.embedded ?_ ?_ (Prod.ext e
      (((hs q).1 hq).2.trans ((hs q').1 hq').2.symm))
    · exact fun hP => hP.elim ((hs q).1 hq).1 fun hE => by
        have h1 := CurveProjection.re_east h hE
        rw [((hs q).1 hq).2] at h1
        simp at h1
        linarith [hc.2]
    · exact fun hP => hP.elim ((hs q').1 hq').1 fun hE => by
        have h1 := CurveProjection.re_east h hE
        rw [((hs q').1 hq').2] at h1
        simp at h1
        linarith [hc.2]
  intro z
  rw [closure_subtype]
  refine closure_mono hsub ?_
  have hd : Dense (B'ᶜ : Set ℂ) := Set.Countable.dense_compl ℂ (hB.image _).countable
  refine closure_minimal (hd.open_subset_closure_inter isOpen_ball) isClosed_closure ?_
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact z.2

end Cell

end FloerTheory.BorderedNice
