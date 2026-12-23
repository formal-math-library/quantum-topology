/-
The directions along a disc in which a constant point moves.
-/
import Canon.Lemmas.FloerAnalysis.REG.EquationCalculus
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Bridge
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.CarriedSheet

/-!
# The line of a constant sheet

Along a disc in a symmetric product all of whose tuples contain one point, the directions in which
this point moves form a complex line.  In a chart family along the disc the line is continuous up to
the edges, bounded, smooth inside, and has its derivatives in `L^p` on bounded pieces of the strip.

## Main results

* `FurtherProofs.FloerNaturality.exists_constantLine`: the line.
-/

open MeasureTheory Set Filter Topology Polynomial SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The derivative of the product of a monic polynomial with the factor `X - a` in the root `a` is a
smooth function of the coefficients of the product. -/
theorem exists_linearQuotient (m : ℕ) (a : ℂ) :
    ∃ E : (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂ, ContDiff ℝ ∞ E ∧
      ∀ b : Fin m → ℂ, HasDerivAt (fun s => appendCoefficients m (b, s))
        (E (appendCoefficients m (b, a))) a := by
  refine ⟨fun c i => -(∑ j ∈ Finset.Icc ((i : ℕ) + 1) (m + 1),
    a ^ (j - ((i : ℕ) + 1)) * (monicPolynomial c).coeff j), ?_, fun b => ?_⟩
  · refine contDiff_pi.2 fun i => (ContDiff.sum fun j _ => contDiff_const.mul ?_).neg
    simp only [monicPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
    refine contDiff_const.add (ContDiff.sum fun k _ => ?_)
    split_ifs
    exacts [contDiff_apply ℝ ℂ k, contDiff_const]
  · have h1 : ∀ n : ℕ, ∑ j ∈ Finset.Icc (n + 1) (m + 1), a ^ (j - (n + 1)) *
        (monicPolynomial (appendCoefficients m (b, a))).coeff j = (monicPolynomial b).coeff n := by
      intro n
      have h2 := coeff_divByMonic_X_sub_C (monicPolynomial (appendCoefficients m (b, a))) a n
      rw [natDegree_monicPolynomial] at h2
      rw [← h2, monicPolynomial_appendCoefficients, mul_comm,
        mul_divByMonic_cancel_left _ (monic_X_sub_C a)]
    simp only [h1]
    refine hasDerivAt_pi.2 fun i => ?_
    simp only [appendCoefficients, mul_sub, coeff_sub, coeff_mul_C]
    simpa using ((hasDerivAt_id a).const_mul ((monicPolynomial b).coeff i)).const_sub
      ((monicPolynomial b * X).coeff i)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}

/-- The derivative of a tuple in one of its points, in the coordinates given by a chart of the
surface. -/
theorem mfderiv_chart_appendDeriv {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {e : S} (he : e ∈ φ.source)
    {E : (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂ} (hE : ∀ b : Fin m → ℂ,
      HasDerivAt (fun s => appendCoefficients m (b, s)) (E (appendCoefficients m (b, φ e))) (φ e))
    {x : SymmetricProductSpace S m} (hx : appendPoint (x, e) ∈ (chart φ).source) (τ : ℂ) :
    (mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (chart φ) (appendPoint (x, e))
        (appendDeriv (x, e) (0, τ)) : Fin (m + 1) → ℂ) =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ e) τ • E (chart φ (appendPoint (x, e))) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (chart φ)
      (appendPoint (x, e)) :=
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞)
      (chart_mem_atlas_symmetricProduct hφ))).contMDiffAt
        ((chart φ).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ e :=
    ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
      (φ.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have h3 := ((contMDiffAt_appendPoint_real (S := S) (x, e)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, ℂ)) (fun z : S => (x, z)) e
      (ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ) :=
    (hasMFDerivAt_const x e).prodMk (hasMFDerivAt_id e)
  let A : (Fin (m + 1) → ℂ) →L[ℝ] (Fin (m + 1) → ℂ) :=
    mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (chart φ) (appendPoint (x, e))
  let K : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ e
  have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ)
      (fun z : S => chart φ (appendPoint (x, z))) e
      (A.comp ((appendDeriv (x, e)).comp (ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ))) :=
    h1.hasMFDerivAt.comp e (h3.comp e h4)
  have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ)
      (fun z : S => appendCoefficients m (chart φ x, φ z)) e
      (((ContinuousLinearMap.toSpanSingleton ℂ (E (appendCoefficients m
        (chart φ x, φ e)))).restrictScalars ℝ).comp K) :=
    ((hE (chart φ x)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp e h2.hasMFDerivAt
  have h7 : (fun z : S => chart φ (appendPoint (x, z))) =
      fun z => appendCoefficients m (chart φ x, φ z) :=
    funext fun z => coefficients_appendPoint φ (x, z)
  rw [← h7] at h6
  have h8 : chart φ (appendPoint (x, e)) = appendCoefficients m (chart φ x, φ e) :=
    coefficients_appendPoint φ (x, e)
  rw [← h8] at h6
  exact ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique h5 h6) τ

/-- Near every point of a chart family the directions in which one point of a tuple moves are the
values of a smooth map. -/
theorem exists_localLine {Φ : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → SymmetricProductSpace S (m + 1)}
    {V : Set ((ℝ × ℝ) × (Fin (m + 1) → ℂ))} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (m + 1) → ℂ)) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞ Φ V)
    (hinv : ∀ z ∈ V, (fibreDeriv Φ z).IsInvertible) (e : S) {z₀ : (ℝ × ℝ) × (Fin (m + 1) → ℂ)}
    (hz₀ : z₀ ∈ V) :
    ∃ (U : Set ((ℝ × ℝ) × (Fin (m + 1) → ℂ)))
      (G : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → ℂ →L[ℝ] (Fin (m + 1) → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
      ContDiffOn ℝ ∞ G U ∧ ∀ z ∈ U, ∀ x : SymmetricProductSpace S m, appendPoint (x, e) = Φ z →
        ∀ L : ℂ →L[ℝ] (Fin (m + 1) → ℂ),
          (∀ τ, fibreDeriv Φ z (L τ) = appendDeriv (x, e) (0, τ)) → L = G z := by
  obtain ⟨φ, hφ, h₁, h₂, -⟩ := exists_chart_appendPoint (Φ z₀, e)
  obtain ⟨E, hE, hE'⟩ := exists_linearQuotient m (φ e)
  set U := V ∩ Φ ⁻¹' (chart φ).source
  have hU : IsOpen U := hΦ.continuousOn.isOpen_inter_preimage hV (chart φ).open_source
  set g : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → Fin (m + 1) → ℂ := fun z => chart φ (Φ z)
  have hc := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞)
    (I := 𝓘(ℝ, Fin (m + 1) → ℂ)) (chart_mem_atlas_symmetricProduct (d := m + 1) hφ))
  have hg : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1 (hc.comp (hΦ.mono inter_subset_left) fun z hz => hz.2)
  set A : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ) →L[ℝ] (Fin (m + 1) → ℂ) := fun z =>
    (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin (m + 1) → ℂ))
  have hA : ContDiffOn ℝ ∞ A U := (hg.fderiv_of_isOpen hU le_rfl).clm_comp contDiffOn_const
  let K : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ e
  let B : SymmetricProductSpace S (m + 1) → (Fin (m + 1) → ℂ) →L[ℝ] (Fin (m + 1) → ℂ) := fun y =>
    mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) (chart φ) y
  have hAB : ∀ z ∈ U, A z = (B (Φ z)).comp (fibreDeriv Φ z) := fun z hz => by
    have h3 : HasFDerivAt g ((B (Φ z)).comp (flatDeriv Φ z)) z :=
      hasMFDerivAt_iff_hasFDerivAt.1 (((hc.contMDiffAt ((chart φ).open_source.mem_nhds
        hz.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
          ((hΦ.contMDiffAt (hV.mem_nhds hz.1)).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact congrArg (·.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin (m + 1) → ℂ))) h3.fderiv
  have hcd : (chart (d := m + 1) φ).MDifferentiable 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) :=
    mdifferentiable_of_mem_atlas (chart_mem_atlas_symmetricProduct hφ)
  have hAi : ∀ z ∈ U, (A z).IsInvertible := fun z hz => by
    have hB : (B (Φ z)).IsInvertible := ⟨hcd.mfderiv hz.2, rfl⟩
    exact hAB z hz ▸ hB.comp (hinv z hz.1)
  refine ⟨U, fun z => (A z).inverse.comp
    (((ContinuousLinearMap.lsmul ℝ ℂ).flip (E (g z))).comp K), hU, ⟨hz₀, h₁⟩, ?_, ?_⟩
  · refine ContDiffOn.clm_comp (fun z hz => ContDiffAt.comp_contDiffWithinAt
      (g := ContinuousLinearMap.inverse) z (hAi z hz).contDiffAt_map_inverse (hA z hz)) ?_
    exact ((ContinuousLinearMap.contDiff _).comp_contDiffOn (hE.comp_contDiffOn hg)).clm_comp
      contDiffOn_const
  · intro z hz x hx L hL
    refine ContinuousLinearMap.ext fun τ => (hAi z hz).bijective.1 ?_
    have h3 : B (Φ z) (appendDeriv (x, e) (0, τ)) = K τ • E (g z) := by
      have h4 := mfderiv_chart_appendDeriv hφ h₂ hE' (x := x) (by rw [hx]; exact hz.2) τ
      rwa [hx] at h4
    have h5 : A z (L τ) = B (Φ z) (fibreDeriv Φ z (L τ)) := DFunLike.congr_fun (hAB z hz) _
    rw [hL τ, h3] at h5
    exact h5.trans ((hAi z hz).self_apply_inverse _).symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative of a section that is smooth inside the strip bounds maps in `L^p`. -/
theorem memLp_of_norm_le_fderiv {F : Type*} [NormedAddCommGroup F] {d : ℕ} {ξ : StripSections d p}
    (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) {f : ℝ × ℝ → F} (hf : ContinuousOn f openStrip)
    {C T : ℝ} (hC : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-T) T, q ∈ openStrip →
      ‖f q‖ ≤ C * (1 + ‖fderiv ℝ (CR.rep ξ) q‖)) :
    MemLp f p (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T)) := by
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict
      (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T)) :=
    isFiniteMeasure_restrict.2 ((isBounded_Ioo 0 1).prod (isBounded_Icc (-T) T)).measure_lt_top.ne
  have hle : (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T) ≤
      volume.restrict strip :=
    Measure.restrict_mono (Set.prod_mono Ioo_subset_Icc_self (subset_univ _)) le_rfl
  have hm : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T) := measurableSet_Ioo.prod measurableSet_Icc
  have h0 := ((Lp.memLp (CR.jet ξ)).mono_measure hle).norm
  have hg : MemLp (fun q => 1 + 2 * ‖CR.jet ξ q‖) p
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T)) :=
    (memLp_const (1 : ℝ)).add (h0.const_mul 2)
  refine hg.of_le_mul (c := |C|)
    ((hf.mono (prod_mono_right (subset_univ _))).aestronglyMeasurable hm) ?_
  filter_upwards [ae_mono hle (jet_ae_eq_fderiv (hξ.of_le (by simp))), ae_restrict_mem hm]
    with q h1 h2
  have h3 := norm_clm_plane_le (fderiv ℝ (CR.rep ξ) q)
  have h4 : ‖fderiv ℝ (CR.rep ξ) q (1, 0)‖ ≤ ‖CR.jet ξ q‖ ∧
      ‖fderiv ℝ (CR.rep ξ) q (0, 1)‖ ≤ ‖CR.jet ξ q‖ := by
    rw [h1]
    exact ⟨(norm_fst_le (_, _)).trans (norm_snd_le (_, _, _)),
      (norm_snd_le (_, _)).trans (norm_snd_le (_, _, _))⟩
  refine (hC q ⟨Ioo_subset_Icc_self h2.1, h2.2⟩ ⟨h2.1, trivial⟩).trans ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (le_abs_self C) (by linarith [h4.1, h4.2]) (by positivity) (abs_nonneg C)

/-- A map of the strip that is near every point a smooth map of the graph of a section is smooth
inside the strip, with derivatives in `L^p` on its bounded pieces. -/
theorem contDiffOn_and_memLp_of_graph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}
    {ξ : StripSections d p} (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) {H : ℝ × ℝ → F}
    (hH : ∀ q₀ ∈ strip, ∃ G : (ℝ × ℝ) × (Fin d → ℂ) → F,
      ContDiffAt ℝ ∞ G (q₀, CR.rep ξ q₀) ∧ H =ᶠ[𝓝[strip] q₀] fun q => G (q, CR.rep ξ q)) :
    ContinuousOn H strip ∧ ContDiffOn ℝ ∞ H openStrip ∧
      ∀ T : ℝ, MemLp (fderiv ℝ H) p (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T)) := by
  have hξc : ContinuousOn (fun q => (q, CR.rep ξ q)) strip :=
    continuousOn_id.prodMk (CR.continuousOn_rep ξ)
  have hnhds : ∀ q ∈ openStrip, 𝓝[strip] q = 𝓝 q := fun q hq =>
    nhdsWithin_eq_nhds.2 (mem_of_superset (isOpen_openStrip.mem_nhds hq) openStrip_subset_strip)
  have hHs : ContDiffOn ℝ ∞ H openStrip := fun q₀ hq₀ => by
    obtain ⟨G, hG, hHG⟩ := hH q₀ (openStrip_subset_strip hq₀)
    exact ((hG.comp q₀ (contDiffAt_id.prodMk (hξ.contDiffAt
      (isOpen_openStrip.mem_nhds hq₀)))).congr_of_eventuallyEq
        (hnhds q₀ hq₀ ▸ hHG)).contDiffWithinAt
  refine ⟨fun q₀ hq₀ => ?_, hHs, fun T => ?_⟩
  · obtain ⟨G, hG, hHG⟩ := hH q₀ hq₀
    exact (ContinuousAt.comp_continuousWithinAt (f := fun q => (q, CR.rep ξ q)) hG.continuousAt
      (hξc q₀ hq₀)).congr_of_eventuallyEq hHG (hHG.self_of_nhdsWithin hq₀)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -T) (b := T))).induction_on
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) (p := fun s => ∃ C : ℝ, ∀ q ∈ s, q ∈ openStrip →
      ‖fderiv ℝ H q‖ ≤ C * (1 + ‖fderiv ℝ (CR.rep ξ) q‖)) ⟨0, by simp⟩
    (fun s t hst ⟨C, hC⟩ => ⟨C, fun q hq => hC q (hst hq)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun q hq hqo => hq.elim
      (fun hq => (hC q hq hqo).trans (by gcongr; exact le_max_left _ _))
      fun hq => (hC' q hq hqo).trans (by gcongr; exact le_max_right _ _)⟩) fun q₀ hq₀ => by
      have hq₀s : q₀ ∈ strip := ⟨hq₀.1, trivial⟩
      obtain ⟨G, hG, hHG⟩ := hH q₀ hq₀s
      have hG1 : ContDiffAt ℝ 1 G (q₀, CR.rep ξ q₀) := hG.of_le (by simp)
      have hev := (hG1.eventually (by simp)).and
        ((hG1.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds (lt_add_one _)))
      refine ⟨_, nhdsWithin_mono _ (prod_mono_right (subset_univ _))
        ((eventually_eventually_nhdsWithin.2 hHG).and (hξc q₀ hq₀s hev)),
        ‖fderiv ℝ G (q₀, CR.rep ξ q₀)‖ + 1, fun q hq hqo => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hq
      have h4 : HasFDerivAt (fun q => (q, CR.rep ξ q))
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ (CR.rep ξ) q)) q :=
        (hasFDerivAt_id q).prodMk
          ((hξ.contDiffAt (isOpen_openStrip.mem_nhds hqo)).differentiableAt (by simp)).hasFDerivAt
      have h5 := ((h2.differentiableAt one_ne_zero).hasFDerivAt.comp q h4).congr_of_eventuallyEq
        (hnhds q hqo ▸ h1)
      rw [h5.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h3.le ?_ (norm_nonneg _) (by positivity))
      rw [ContinuousLinearMap.opNorm_prod]
      exact max_le (ContinuousLinearMap.norm_id_le.trans
        (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left zero_le_one)
  exact memLp_of_norm_le_fderiv hξ
    (hHs.continuousOn_fderiv_of_isOpen isOpen_openStrip (by simp)) hC

variable {Tα Tβ : Set (SymmetricProductSpace S (m + 1))} {x y : SymmetricProductSpace S (m + 1)}
  {Φ : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → SymmetricProductSpace S (m + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S (m + 1) → Fin (m + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (m + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S (m + 1))} {ρ R : ℝ} {ξ : StripSections (m + 1) p}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (m + 1))}

/-- **The line of a constant sheet.**  Along a disc all of whose tuples contain the point `e`, the
tangent vectors that move this point only are, in a chart family, the values of a family `H` of
linear maps of `ℂ` that is continuous and bounded on the strip, smooth inside it, and has its
derivatives in `L^p` on its bounded pieces. -/
theorem exists_constantLine (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
    (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) {e : S} (he : ∀ z, e ∈ points (u z)) :
    ∃ H : ℝ × ℝ → ℂ →L[ℝ] (Fin (m + 1) → ℂ), ContinuousOn H strip ∧
      (∃ C : ℝ, ∀ q ∈ strip, ‖H q‖ ≤ C) ∧ ContDiffOn ℝ ∞ H openStrip ∧
      (∀ T : ℝ, MemLp (fderiv ℝ H) p (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Icc (-T) T))) ∧
      ∀ q ∈ strip, ∀ x' : SymmetricProductSpace S m, appendPoint (x', e) = stripForm u q →
        ∀ τ : ℂ, fibreDeriv Φ (q, CR.rep ξ q) (H q τ) = appendDeriv (x', e) (0, τ) := by
  have hVq : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ V := fun q hq => hΦ.rep_mem_source hsec hq
  have hext : ∀ q, ∃ x' : SymmetricProductSpace S m, appendPoint (x', e) = stripForm u q :=
    fun q => exists_appendPoint_eq (by rw [stripForm, diskExtension]; split_ifs <;> exact he _)
  choose v hv using hext
  have huniq : ∀ q (x' : SymmetricProductSpace S m), appendPoint (x', e) = stripForm u q →
      x' = v q := fun q x' hx' => by
    have h1 := congrArg points (hx'.trans (hv q).symm)
    rw [points_appendPoint, points_appendPoint] at h1
    exact SymmetricProductSpace.ext ((Multiset.cons_inj_right e).1 h1)
  set H : ℝ × ℝ → ℂ →L[ℝ] (Fin (m + 1) → ℂ) := fun q =>
    (fibreDeriv Φ (q, CR.rep ξ q)).inverse.comp
      ((appendDeriv (v q, e)).comp (ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ))
  have hH : ∀ q ∈ strip, ∀ τ, fibreDeriv Φ (q, CR.rep ξ q) (H q τ) = appendDeriv (v q, e) (0, τ) :=
    fun q hq τ => (hΦ.isInvertible _ (hVq q hq)).self_apply_inverse _
  have hξc : ContinuousOn (fun q => (q, CR.rep ξ q)) strip :=
    continuousOn_id.prodMk (CR.continuousOn_rep ξ)
  -- the line near a point
  have hloc : ∀ q₀ ∈ strip, ∃ G : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → ℂ →L[ℝ] (Fin (m + 1) → ℂ),
      ContDiffAt ℝ ∞ G (q₀, CR.rep ξ q₀) ∧
        H =ᶠ[𝓝[strip] q₀] fun q => G (q, CR.rep ξ q) := fun q₀ hq₀ => by
    obtain ⟨U, G, hU, hU₀, hG, hGL⟩ := exists_localLine hΦ.isOpen_source hΦ.contMDiffOn
      hΦ.isInvertible e (hVq q₀ hq₀)
    refine ⟨G, hG.contDiffAt (hU.mem_nhds hU₀), ?_⟩
    filter_upwards [hξc q₀ hq₀ (hU.mem_nhds hU₀), self_mem_nhdsWithin] with q hqU hq
    exact hGL _ hqU (v q) ((hv q).trans (hsec.2 q hq)) _ (hH q hq)
  obtain ⟨hc, hs, hp⟩ := contDiffOn_and_memLp_of_graph hξ hloc
  refine ⟨H, hc, ?_, hs, hp, fun q hq x' hx' τ => ?_⟩
  · obtain ⟨⟨r, hr, hb⟩, -⟩ := id hsec
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ
        closedBall (0 : Fin (m + 1) → ℂ) r) :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ := hK.induction_on (p := fun s => ∃ C : ℝ, ∀ z ∈ s,
      ∀ x' : SymmetricProductSpace S m, appendPoint (x', e) = Φ z →
        ∀ L : ℂ →L[ℝ] (Fin (m + 1) → ℂ),
          (∀ τ, fibreDeriv Φ z (L τ) = appendDeriv (x', e) (0, τ)) → ‖L‖ ≤ C) ⟨0, by simp⟩
      (fun s t hst ⟨C, hC⟩ => ⟨C, fun z hz => hC z (hst hz)⟩)
      (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun z hz x' hx' L hL => hz.elim
        (fun hz => (hC z hz x' hx' L hL).trans (le_max_left _ _))
        fun hz => (hC' z hz x' hx' L hL).trans (le_max_right _ _)⟩) fun z₀ hz₀ => by
        obtain ⟨U, G, hU, hU₀, hG, hGL⟩ := exists_localLine hΦ.isOpen_source hΦ.contMDiffOn
          hΦ.isInvertible e (hΦ.subset_source ⟨⟨hz₀.1.1, trivial⟩, closedBall_subset_ball hr hz₀.2⟩)
        refine ⟨{z | z ∈ U ∧ ‖G z‖ < ‖G z₀‖ + 1}, mem_nhdsWithin_of_mem_nhds (Filter.Eventually.and
          (hU.mem_nhds hU₀) ((hG.continuousOn.continuousAt (hU.mem_nhds hU₀)).norm.eventually
            (gt_mem_nhds (lt_add_one _)))), ‖G z₀‖ + 1, fun z hz x' hx' L hL => ?_⟩
        rw [hGL z hz.1 x' hx' L hL]
        exact hz.2.le
    have hend : ∀ q ∈ strip, ∀ t ∈ Icc (-(R + 1)) (R + 1), R < q.2 ∧ R < t ∨ q.2 < -R ∧ t < -R →
        ‖H q‖ ≤ C := fun q hq t ht h => by
      have hΦq : Φ (q, CR.rep ξ q) = Φ ((q.1, t), CR.rep ξ q) := h.elim
        (fun h => (hΦ.static_pos _ t (hVq q hq) h.1 h.2).2)
        fun h => (hΦ.static_neg _ t (hVq q hq) h.1 h.2).2
      refine hC ((q.1, t), CR.rep ξ q) ⟨⟨hq.1, ht⟩, mem_closedBall_zero_iff.2 (hb q)⟩ (v q)
        (((hv q).trans (hsec.2 q hq)).trans hΦq) _ fun τ => ?_
      rw [(IndexBridge.static_fibreDeriv hΦ (hVq q hq) h).1]
      exact hH q hq τ
    refine ⟨C, fun q hq => ?_⟩
    have hR := hΦ.time_nonneg
    rcases lt_or_ge (R + 1) q.2 with h1 | h1
    · exact hend q hq (R + 1) ⟨by linarith, le_rfl⟩ (Or.inl ⟨by linarith, by linarith⟩)
    rcases lt_or_ge q.2 (-(R + 1)) with h2 | h2
    · exact hend q hq (-(R + 1)) ⟨le_rfl, by linarith⟩ (Or.inr ⟨by linarith, by linarith⟩)
    · exact hC (q, CR.rep ξ q) ⟨⟨hq.1, h2, h1⟩, mem_closedBall_zero_iff.2 (hb q)⟩ (v q)
        ((hv q).trans (hsec.2 q hq)) _ (hH q hq)
  · rw [huniq q x' hx']
    exact hH q hq τ

end FurtherProofs.FloerNaturality
