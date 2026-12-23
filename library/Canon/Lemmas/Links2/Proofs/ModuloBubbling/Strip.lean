/-
Punctured limits of holomorphic strips are limits modulo bubbling.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PuncturedLimit
import Canon.Lemmas.Links2.Proofs.ModuloBubbling.Energy
import Canon.Lemmas.Links2.Proofs.ModuloBubbling.FirstDerivative
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Convergence
import Canon.Published2.ModuloBubbling

/-!
# Punctured limits and convergence modulo bubbling

A punctured limit of maps of the strip into a normed space is a limit with first derivatives, off
finitely many points at which the Dirichlet integral concentrates.  Convergence modulo bubbling asks
for all derivatives, read in charts of the target, and measures the energy by a Riemannian metric.
For solutions of the Cauchy-Riemann equation in a compact manifold, embedded in the normed space,
the first derivatives control all others; so the two notions agree, with the same limit and the same
points, up to a constant factor of the amount that concentrates.

## Main results

* `Published2.Links.ModuloBubbling.contDiffOn_and_tendstoSmoothlyOn`: regularity of the limit.
* `Published2.Links.ModuloBubbling.exists_quantum_factor`: the comparison with the factor.
* `Published2.Links.ModuloBubbling.exists_isPuncturedLimit_iff`: the equivalence.
-/

open Bundle Set Filter MeasureTheory Metric FloerAnalysis
open Symplectic.GromovCompactness (isSideSet_strip)
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace Published2.Links.ModuloBubbling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T₀ T₁ : Set X} {e : X → W}
  {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {v : ℕ → ℝ × ℝ → X} {q : ℝ} {B : Set (ℝ × ℝ)} {w : ℝ × ℝ → X}

/-- Off the points of concentration the derivatives of every order stay bounded. -/
theorem exists_deriv_bounds (T : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J)
    (hv : ∀ n, IsStripSolution T₀ T₁ (J n) univ (v n))
    (h : IsPuncturedLimit (fun n => e ∘ v n) q B (e ∘ w)) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B) :
    ∃ r > 0, ball z r ⊆ Bᶜ ∧ ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ ball z r,
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨q₀, hq₀, hbd⟩ := exists_quantum_deriv_bound T hJ
  have hsu : UniqueDiffOn ℝ S := isSideSet_strip.uniqueDiffOn
  have hsm : ∀ n, ContDiffOn ℝ ∞ (e ∘ v n) S := fun n => by
    simpa using (hv n).contDiffOn_embedding T.contMDiff
  have hc : ContinuousOn (fderivWithin ℝ (e ∘ w) S) (S \ B) :=
    h.tendsto_fderiv.continuousOn (Frequently.of_forall fun n =>
      ((hsm n).continuousOn_fderivWithin hsu (by simp)).mono sdiff_subset)
  set M := ‖fderivWithin ℝ (e ∘ w) S z‖ + 1
  obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 h.tendsto_fderiv 1 one_pos z hz
  have hM : ∀ᶠ y in 𝓝[S \ B] z, y ∈ t ∧ ‖fderivWithin ℝ (e ∘ w) S y‖ < M :=
    (show ∀ᶠ y in 𝓝[S \ B] z, y ∈ t from ht).and
      ((hc z hz).norm.eventually_lt continuousWithinAt_const (lt_add_one _))
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.mem_nhds_iff.1
    (inter_mem (eventually_nhdsWithin_iff.1 hM) (h.finite.isClosed.isOpen_compl.mem_nhds hz.2))
  set r := min (r₁ / 2) (√q₀ / (4 * (M + 1))) with hr
  have hr0 : 0 < r := lt_min (half_pos hr₁) (by positivity)
  have hsub : closedBall z r ⊆ ball z r₁ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))
  refine ⟨r / 4, by positivity, ((ball_subset_ball (by linarith)).trans
    (ball_subset_closedBall.trans hsub)).trans fun y hy => (hr₁' hy).2, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hbd k r hr0
  refine ⟨C, ?_⟩
  filter_upwards [hev] with n hn p hp
  refine hC n (v n) (hv n) z ?_ p ⟨hp.1, ball_subset_closedBall hp.2⟩
  -- the square carries little
  have h1 : ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) y‖ ^ 2) ≤ ENNReal.ofReal ((M + 1) ^ 2) := by
    intro y hy
    have hn' : S ∈ 𝓝 y := prod_mem_nhds (Icc_mem_nhds hy.1.1.1 hy.1.1.2) univ_mem
    obtain ⟨hyt, hyB⟩ := hr₁' (hsub hy.2)
    obtain ⟨hyt, hyM⟩ := hyt ⟨mem_of_mem_nhds hn', hyB⟩
    have h2 := hn y hyt
    rw [dist_comm, dist_eq_norm, fderivWithin_of_mem_nhds hn'] at h2
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    linarith [norm_le_norm_add_norm_sub' (fderiv ℝ (e ∘ v n) y) (fderivWithin ℝ (e ∘ w) S y)]
  have h2 : 2 * r * (M + 1) ≤ √q₀ / 2 := by
    have := min_le_right (r₁ / 2) (√q₀ / (4 * (M + 1)))
    rw [← hr, le_div_iff₀ (by positivity)] at this
    linarith
  calc squareIntegral (e ∘ v n) z r
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r, ENNReal.ofReal ((M + 1) ^ 2) :=
        setLIntegral_mono' ((measurableSet_Ioo.prod MeasurableSet.univ).inter
          measurableSet_closedBall) h1
    _ ≤ ENNReal.ofReal ((M + 1) ^ 2) * volume (closedBall z r) := by
        rw [setLIntegral_const]
        gcongr
        exact inter_subset_right
    _ = ENNReal.ofReal ((2 * r * (M + 1)) ^ 2) := by
        rw [← Prod.mk.eta (p := z), ← closedBall_prod_same, Measure.volume_eq_prod,
          Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ < ENNReal.ofReal q₀ := by
        refine (ENNReal.ofReal_lt_ofReal_iff hq₀).2 ?_
        calc (2 * r * (M + 1)) ^ 2 ≤ (√q₀ / 2) ^ 2 := by gcongr
          _ = q₀ / 4 := by rw [div_pow, Real.sq_sqrt hq₀.le]; norm_num
          _ < q₀ := by linarith

/-- **Regularity.**  For solutions of the Cauchy-Riemann equation a punctured limit is a limit with
all derivatives off the points of concentration, and it is smooth there. -/
theorem contDiffOn_and_tendstoSmoothlyOn [FiniteDimensional ℝ W]
    (T : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J)
    (hv : ∀ n, IsStripSolution T₀ T₁ (J n) univ (v n))
    (h : IsPuncturedLimit (fun n => e ∘ v n) q B (e ∘ w)) :
    ContDiffOn ℝ ∞ (e ∘ w) (Bᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      Symplectic.GromovCompactness.TendstoSmoothlyOn e (Icc (0 : ℝ) 1 ×ˢ univ) Bᶜ v w := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hsu : UniqueDiffOn ℝ S := isSideSet_strip.uniqueDiffOn
  have hsm : ∀ n, ContDiffOn ℝ ∞ (e ∘ v n) S := fun n => by
    simpa using (hv n).contDiffOn_embedding T.contMDiff
  -- near one point
  have hloc : ∀ z ∈ Bᶜ ∩ S, ∃ r > 0, ContDiffOn ℝ ∞ (e ∘ w) (S ∩ ball z r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (e ∘ v n) S)
        (iteratedFDerivWithin ℝ k (e ∘ w) S) atTop (S ∩ ball z r) := by
    intro z hz
    obtain ⟨r, hr, hrB, hbd⟩ := exists_deriv_bounds T hJ hv h ⟨hz.2, hz.1⟩
    have hiter : ∀ (k : ℕ) (f : ℝ × ℝ → W), ∀ p ∈ S ∩ ball z r,
        iteratedFDerivWithin ℝ k f (S ∩ ball z r) p = iteratedFDerivWithin ℝ k f S p :=
      fun k f p hp => iteratedFDerivWithin_inter_open isOpen_ball hp.2
    have hconv : Convex ℝ (S ∩ ball z r) := isSideSet_strip.convex.inter (convex_ball _ _)
    have hu : UniqueDiffOn ℝ (S ∩ ball z r) := hsu.inter isOpen_ball
    have hlim : ∀ x ∈ S ∩ ball z r, Tendsto (fun n => (e ∘ v n) x) atTop (𝓝 ((e ∘ w) x)) :=
      fun x hx => h.tendsto.tendsto_at ⟨hx.1, hrB hx.2⟩
    have hf : ∀ x ∈ S ∩ ball z r, ∃ ρ > 0,
        (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (e ∘ v n) (S ∩ ball z r ∩ ball x ρ)) ∧
        ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ y ∈ S ∩ ball z r ∩ ball x ρ,
          ‖iteratedFDerivWithin ℝ k (e ∘ v n) (S ∩ ball z r) y‖ ≤ C := fun x _ =>
      ⟨1, one_pos, Eventually.of_forall fun n => (hsm n).mono fun y hy => hy.1.1, fun k =>
        (hbd k).imp fun C hC => hC.mono fun n hn y hy => by
          rw [hiter k _ y hy.1]; exact hn y hy.1⟩
    obtain ⟨φ, g, hφ, hg, hval, -⟩ := exists_subseq_contDiffOn_tendsto hconv hu hf
    have hw : ContDiffOn ℝ ∞ (e ∘ w) (S ∩ ball z r) := hg.congr fun x hx =>
      tendsto_nhds_unique ((hlim x hx).comp hφ.tendsto_atTop) (hval.tendsto_at hx)
    exact ⟨r, hr, hw, fun k =>
      ((Symplectic.GromovCompactness.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_bounds
        hconv hu hw hlim hf k).congr fun n p hp => hiter k _ p hp).congr_right fun p hp =>
          hiter k _ p hp⟩
  have hnhds : ∀ z r, 0 < r → S ∩ ball z r ∈ 𝓝[Bᶜ ∩ S] z := fun z r hr =>
    inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_right)
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr))
  refine ⟨fun z hz => ?_, fun k U hU z hz => ?_⟩
  · obtain ⟨r, hr, hw, -⟩ := hloc z hz
    exact (hw z ⟨hz.2, mem_ball_self hr⟩).mono_of_mem_nhdsWithin (hnhds z r hr)
  · obtain ⟨r, hr, -, hlim⟩ := hloc z hz
    obtain ⟨t, ht, hev⟩ := hlim k U hU z ⟨hz.2, mem_ball_self hr⟩
    exact ⟨t, nhdsWithin_le_of_mem (hnhds z r hr) ht, hev⟩

/-- Solutions with a punctured limit converge smoothly, in charts, off the concentration. -/
theorem tendstoSmoothlyOn_strip [FiniteDimensional ℝ W]
    (T : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J)
    (hv : ∀ n, IsStripSolution T₀ T₁ (J n) univ (v n)) {Z : Finset ℂ}
    (h : IsPuncturedLimit (fun n => e ∘ v n) q (Complex.equivRealProd '' Z) (e ∘ w)) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n => v n ∘ Complex.equivRealProd)
      (w ∘ Complex.equivRealProd) atTop
        (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) \ Z) := by
  obtain ⟨hw, hlim⟩ := contDiffOn_and_tendstoSmoothlyOn T hJ hv h
  have hwc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w
      ((Complex.equivRealProd '' Z)ᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ) :=
    T.contMDiffOn_of_comp (T.isClosedEmbedding.isInducing.continuousOn_iff.2 hw.continuousOn) hw
  refine hlim.manifold T isSideSet_strip h.finite.isClosed.isOpen_compl hwc
    (fun z _ => ⟨univ, univ_mem, Eventually.of_forall fun n => ?_⟩)
    (C₀ := Complex.equivRealProdCLM ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ)) (O := (Z : Set ℂ)ᶜ) (O' := univ)
    (h := Complex.equivRealProdCLM) ?_ ?_ ?_ Z.finite_toSet.isClosed.isOpen_compl isOpen_univ
    Complex.equivRealProdCLM.contDiff.contDiffOn (subset_univ _) fun z hz => ⟨?_, hz.1⟩
  · exact (hv n).contMDiffOn
  · exact isSideSet_strip.convex.linear_preimage Complex.equivRealProdCLM.toLinearMap
  · exact isSideSet_strip.isClosed.preimage Complex.equivRealProdCLM.continuous
  · obtain ⟨p, hp⟩ := isSideSet_strip.interior_nonempty
    exact ⟨Complex.equivRealProdCLM.symm p, preimage_interior_subset_interior_preimage
      Complex.equivRealProdCLM.continuous (by
        rwa [mem_preimage, ContinuousLinearEquiv.apply_symm_apply])⟩
  · exact fun h0 => hz.2 ((Complex.equivRealProd.injective.mem_set_image).1 h0)

omit [FiniteDimensional ℝ E] [CompactSpace X] in
/-- Maps of the strip that converge smoothly off finitely many points converge there, read in a
normed space, with their first derivatives. -/
theorem tendstoLocallyUniformlyOn_of_tendstoSmoothlyOn (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {Z : Finset ℂ} (h : Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n => v n ∘ Complex.equivRealProd)
      (w ∘ Complex.equivRealProd) atTop
        (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) \ Z)) :
    TendstoLocallyUniformlyOn (fun n => e ∘ v n) (e ∘ w) atTop
        (Icc (0 : ℝ) 1 ×ˢ univ \ Complex.equivRealProd '' Z) ∧
      TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ))
        (fderivWithin ℝ (e ∘ w) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
          (Icc (0 : ℝ) 1 ×ˢ univ \ Complex.equivRealProd '' Z) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set L : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set B : Set (ℝ × ℝ) := Complex.equivRealProd '' Z
  set Ω : Set ℂ := Complex.equivRealProd ⁻¹' S \ Z with hΩ
  have hB : IsClosed B := (Z.finite_toSet.image _).isClosed
  have hLΩ : L ⁻¹' (S \ B) = Ω :=
    congrArg (L ⁻¹' S \ ·) (preimage_image_eq _ Complex.equivRealProd.injective)
  have hu : UniqueDiffOn ℝ (S \ B) := isSideSet_strip.uniqueDiffOn.inter hB.isOpen_compl
  have huΩ : UniqueDiffOn ℝ Ω := hLΩ ▸ L.uniqueDiffOn_preimage_iff.2 hu
  have hmaps : MapsTo L.symm (S \ B) Ω := fun x hx => by
    rw [← hLΩ, mem_preimage, L.apply_symm_apply]
    exact hx
  have hL : ∀ x, Complex.equivRealProd (L.symm x) = x := L.apply_symm_apply
  -- points that converge
  have hpt : ∀ x ∈ S \ B, Tendsto (fun p : ℕ × (ℝ × ℝ) => (p.1, L.symm p.2))
      (atTop ×ˢ 𝓝[S \ B] x) (atTop ×ˢ 𝓝[Ω] (L.symm x)) := fun x hx =>
    tendsto_fst.prodMk ((L.symm.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps).comp
      tendsto_snd)
  have hew : ContDiffOn ℝ ∞ ((e ∘ w) ∘ L) Ω :=
    contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn h.1)
  have hd : ∀ (f : ℝ × ℝ → W), ∀ x ∈ S \ B, fderivWithin ℝ f S x =
      (fderivWithin ℝ (f ∘ L) Ω (L.symm x)).comp (L.symm : ℝ × ℝ →L[ℝ] ℂ) := by
    intro f x hx
    have h1 : UniqueDiffWithinAt ℝ (L ⁻¹' (S \ B)) (L.symm x) := hLΩ ▸ huΩ _ (hmaps hx)
    rw [← hLΩ, L.comp_right_fderivWithin h1, L.apply_symm_apply, sdiff_eq,
      fderivWithin_inter (hB.isOpen_compl.mem_nhds hx.2), ContinuousLinearMap.comp_assoc,
      L.coe_comp_coe_symm, ContinuousLinearMap.comp_id]
  have hc : ContinuousOn (e ∘ w) (S \ B) := by
    have := hew.continuousOn.comp L.symm.continuous.continuousOn hmaps
    simpa [Function.comp_assoc] using this
  have hc' : ContinuousOn (fderivWithin ℝ (e ∘ w) S) (S \ B) := by
    refine ContinuousOn.congr ?_ (hd (e ∘ w))
    exact (((hew.continuousOn_fderivWithin huΩ (by simp)).comp L.symm.continuous.continuousOn
      hmaps).clm_comp continuousOn_const)
  constructor <;> refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_
  · refine (((hc x hx).tendsto.comp tendsto_snd).prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
    have h1 := (he.continuous.tendsto _).comp ((h.tendsto_prod (hmaps hx)).comp (hpt x hx))
    simpa only [Function.comp_def, hL] using h1
  · refine (((hc' x hx).tendsto.comp tendsto_snd).prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
    have h1 := (tendsto_fderivWithin_comp huΩ h he (hmaps hx)).comp (hpt x hx)
    rw [hd _ x hx]
    refine (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ W).flip
      (L.symm : ℝ × ℝ →L[ℝ] ℂ)).continuous.tendsto _ |>.comp h1).congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
    exact (hd (e ∘ v p.1) p.2 hp).symm

/-- **Punctured limits and convergence modulo bubbling.**  For holomorphic strips in a compact
manifold the two notions agree up to a constant factor of the quantum, which depends on the
manifold, its metric and its embedding alone. -/
theorem exists_quantum_factor [FiniteDimensional ℝ W] (T : IsStripTarget (E := E) T₀ T₁ e)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x) (v : ℕ → ℝ × ℝ → X), IsStructureFamily T₀ T₁ J →
      (∀ n, IsStripSolution T₀ T₁ (J n) univ (v n)) → ∀ (w : ℝ × ℝ → X) (Z : Finset ℂ) (q : ℝ),
        (IsPuncturedLimit (fun n => e ∘ v n) q (Complex.equivRealProd '' Z) (e ∘ w) →
          TendstoModuloBubbling G (ENNReal.ofReal q / C)
            (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ)) Z
              (fun n => v n ∘ Complex.equivRealProd) (w ∘ Complex.equivRealProd)) ∧
        ∀ ħ > C * ENNReal.ofReal q, TendstoModuloBubbling G ħ
            (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ)) Z
              (fun n => v n ∘ Complex.equivRealProd) (w ∘ Complex.equivRealProd) →
          IsPuncturedLimit (fun n => e ∘ v n) q (Complex.equivRealProd '' Z) (e ∘ w) := by
  obtain ⟨C, hC, hE⟩ := exists_energy_comparison T G
  refine ⟨C, hC, fun J v hJ hv w Z q => ?_⟩
  have hd : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (v n) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun n =>
    ((hv n).contMDiffOn.mdifferentiableOn (by simp)).mono fun p hp =>
      ⟨mem_univ p, Ioo_subset_Icc_self hp.1, hp.2⟩
  refine ⟨fun h => ?_, fun ħ hħ h => ?_⟩
  · refine ⟨fun z hz => h.subset (mem_image_of_mem _ hz), tendstoSmoothlyOn_strip T hJ hv h,
      fun z hz ε hε => le_liminf_of_le (by isBoundedDefault) ?_⟩
    filter_upwards [h.concentrates _ (mem_image_of_mem _ hz) (ε / 3) (by positivity)] with n hn
    refine ENNReal.div_le_of_le_mul' (hn.trans ((hE (v n) (hd n) _).1.trans ?_))
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_set fun x hx => ⟨hx.1, ?_⟩))
    have h1 := hx.2
    rw [Complex.equivRealProd_apply, Complex.equivRealProd_apply, mem_closedBall, Prod.dist_eq,
      max_le_iff, Real.dist_eq, Real.dist_eq] at h1
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith [h1.1, h1.2]
  · obtain ⟨h1, h2⟩ := tendstoLocallyUniformlyOn_of_tendstoSmoothlyOn T.contMDiff h.tendsto
    refine ⟨Z.finite_toSet.image _, image_subset_iff.2 h.subset, h1, h2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ r hr
    filter_upwards [eventually_lt_of_lt_liminf (hħ.trans_le (h.le_energy z hz r hr))] with n hn
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hC.ne') ENNReal.coe_ne_top).1
      (hn.le.trans (le_trans ?_ (hE (v n) (hd n) _).2))
    refine mul_le_mul' le_rfl (lintegral_mono_set fun x hx => ⟨hx.1, ?_⟩)
    have h1 := hx.2
    rw [mem_ball, dist_eq_norm] at h1
    rw [Complex.equivRealProd_apply, Complex.equivRealProd_apply, mem_closedBall, Prod.dist_eq,
      max_le_iff, Real.dist_eq, Real.dist_eq, ← Complex.sub_re, ← Complex.sub_im]
    exact ⟨(Complex.abs_re_le_norm _).trans h1.le, (Complex.abs_im_le_norm _).trans h1.le⟩

/-- **Punctured limits are limits modulo bubbling.**  Holomorphic strips in a compact manifold have
a punctured limit, for some positive amount that concentrates, if and only if they converge modulo
bubbling, for some positive quantum of energy: the limit and the points of bubbling are the same. -/
theorem exists_isPuncturedLimit_iff [FiniteDimensional ℝ W] (T : IsStripTarget (E := E) T₀ T₁ e)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)
    (hJ : IsStructureFamily T₀ T₁ J) (hv : ∀ n, IsStripSolution T₀ T₁ (J n) univ (v n))
    (w : ℝ × ℝ → X) (Z : Finset ℂ) :
    (∃ q > 0, IsPuncturedLimit (fun n => e ∘ v n) q (Complex.equivRealProd '' Z) (e ∘ w)) ↔
      ∃ ħ > 0, TendstoModuloBubbling G ħ (Complex.equivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ)) Z
        (fun n => v n ∘ Complex.equivRealProd) (w ∘ Complex.equivRealProd) := by
  obtain ⟨C, hC, h⟩ := exists_quantum_factor T G
  constructor
  · rintro ⟨q, hq, hw⟩
    exact ⟨_, ENNReal.div_pos (ENNReal.ofReal_pos.2 hq).ne' ENNReal.coe_ne_top,
      (h J v hJ hv w Z q).1 hw⟩
  · rintro ⟨ħ, hħ, hw⟩
    have h1 : Tendsto (fun q : ℝ => C * ENNReal.ofReal q) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := C) (ENNReal.continuous_ofReal.tendsto 0)
        (Or.inr ENNReal.coe_ne_top)
      rw [ENNReal.ofReal_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨q, hq, hq0⟩ := ((h1.eventually_lt_const hħ).and self_mem_nhdsWithin).exists
    exact ⟨q, hq0, (h J v hJ hv w Z q).2 ħ hq hw⟩

end Published2.Links.ModuloBubbling
