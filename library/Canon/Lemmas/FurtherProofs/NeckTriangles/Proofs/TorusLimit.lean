/-
Limits of holomorphic triangles of the torus.
-/
import Canon.Lemmas.FloerTheory.MovingStructure.Torus
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TorusLift
import Canon.Lemmas.FurtherProofs.NeckTriangles.TorusDiagram

/-!
# Limits of holomorphic triangles of the torus

The sums in the torus along the triangles of a long neck are holomorphic triangles outside small
squares, with lifts to the plane of bounded Dirichlet integrals.  The torus with one circle for each
family is a multi-diagram with one basepoint, at the puncture, and it is its first symmetric
product.  So the limits of triangles outside squares, for general multi-diagrams, are limits here
too: a subsequence converges off finitely many points to a holomorphic triangle of the torus.

## Main results

* `FurtherProofs.NeckTriangles.exists_lintegral_norm_fderiv_comp_le`: Dirichlet integrals of
  smooth functions of the torus along a map with a lift.
* `FurtherProofs.NeckTriangles.exists_subseq_tendsto_torusTriangle`: the limit.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab FloerTheory.TorusTwist

/-! ### Points of the first symmetric product -/

/-- A point of the first symmetric product lies on the torus of one curve when its point lies on the
curve. -/
theorem mem_torus_iff_pointDiffeo {γ : Fin 1 → Set AngleTorus}
    {x : SymmetricProductSpace AngleTorus 1} : x ∈ torus γ ↔ pointDiffeo x ∈ γ 0 := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  rw [pointDiffeo_mk]
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, fun k => by rwa [Subsingleton.elim k 0], rfl⟩⟩
  rw [← pointDiffeo_mk p, ← h, pointDiffeo_mk]
  exact hq 0

/-- Solutions in the torus are solutions in its first symmetric product. -/
theorem isStripSolution_pointDiffeo_symm {A B : Set AngleTorus} {O : Set (ℝ × ℝ)}
    {v : ℝ × ℝ → AngleTorus}
    (h : IsStripSolution A B (fun _ x => (Complex.I • ContinuousLinearMap.id ℝ ℂ :
      TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)) O v) :
    IsStripSolution (torus fun _ : Fin 1 => A) (torus fun _ : Fin 1 => B)
      (fun _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1)) O
      (pointDiffeo.symm ∘ v) where
  isOpen := h.isOpen
  contMDiffOn := pointDiffeo.symm.contMDiff.comp_contMDiffOn h.contMDiffOn
  equation z hz := by
    set w := pointDiffeo.symm ∘ v with hw
    have hv := h.mdifferentiableAt hz
    have hwd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℂ) w z :=
      (pointDiffeo.symm.mdifferentiable (by simp) (v z)).comp z hv
    have e : v = pointDiffeo ∘ w := funext fun p => (pointDiffeo.apply_symm_apply _).symm
    have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) v z =
        (dPoint (w z)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℂ) w z) := by
      conv_lhs => rw [e]
      exact mfderiv_comp z (pointDiffeo.mdifferentiable (by simp) (w z)) hwd
    have heq := h.equation z hz
    have hI := mfderiv_pointDiffeo_smul (w z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℂ) w z ((0 : ℝ), (1 : ℝ)))
    refine injective_dPoint (w z) ?_
    rw [hd] at heq
    refine (map_add (dPoint (w z)) _ _).trans ?_
    refine Eq.trans ?_ (heq.trans (map_zero (dPoint (w z))).symm)
    exact congrArg _ hI
  edge_zero t ht := mem_torus_iff_pointDiffeo.2 (by
    rw [Function.comp_apply, Diffeomorph.apply_symm_apply]; exact h.edge_zero t ht)
  edge_one t ht := mem_torus_iff_pointDiffeo.2 (by
    rw [Function.comp_apply, Diffeomorph.apply_symm_apply]; exact h.edge_one t ht)

/-! ### Dirichlet integrals -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : AngleTorus → W}

/-- The derivative in the plane of a smooth function of the torus is bounded. -/
theorem exists_norm_fderiv_comp_proj_le (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ g) :
    ContDiff ℝ ∞ (g ∘ AngleTorus.proj) ∧
      ∃ C : ℝ, ∀ z, ‖fderiv ℝ (g ∘ AngleTorus.proj) z‖ ≤ C := by
  set G := g ∘ AngleTorus.proj with hGdef
  have hG : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.1 (hg.comp fun z => (hasMFDerivAt_proj z).1)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (2 * π)).exists_bound_of_continuousOn
    (hG.continuous_fderiv (by simp)).continuousOn
  refine ⟨hG, C, fun z => ?_⟩
  -- a point over the same point of the torus in the disc
  set z' : ℂ := (Circle.exp z.re : ℂ).arg + (Circle.exp z.im : ℂ).arg * Complex.I with hz'
  have hmem : z' ∈ closedBall (0 : ℂ) (2 * π) := mem_closedBall_zero_iff.2 <| by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    linarith [Complex.abs_arg_le_pi (Circle.exp z.re), Complex.abs_arg_le_pi (Circle.exp z.im),
      Real.norm_eq_abs (Circle.exp z.re : ℂ).arg, Real.norm_eq_abs (Circle.exp z.im : ℂ).arg]
  have hre : z'.re = (Circle.exp z.re : ℂ).arg := by simp [hz', -Circle.coe_exp]
  have him : z'.im = (Circle.exp z.im : ℂ).arg := by simp [hz', -Circle.coe_exp]
  have he : ∀ w, G (z + w) = G (z' + w) := fun w => congrArg g (by
    refine Prod.ext ?_ ?_
    · show Circle.exp (z + w).re = Circle.exp (z' + w).re
      rw [Complex.add_re, Complex.add_re, Circle.exp_add, Circle.exp_add, hre, Circle.exp_arg]
    · show Circle.exp (z + w).im = Circle.exp (z' + w).im
      rw [Complex.add_im, Complex.add_im, Circle.exp_add, Circle.exp_add, him, Circle.exp_arg])
  have h1 := fderiv_comp_add_left (𝕜 := ℝ) (f := G) (x := 0) z
  have h2 := fderiv_comp_add_left (𝕜 := ℝ) (f := G) (x := 0) z'
  rw [add_zero] at h1 h2
  rw [← h1, funext he, h2]
  exact hC z' hmem

/-- The square of the norm of a linear map of the plane is at most twice the sum of the squared
lengths. -/
theorem norm_sq_le_two_mul (L : ℝ × ℝ →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ 2 * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) := by
  have h : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
    refine L.opNorm_le_bound (by positivity) fun v => ?_
    have e : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, mul_comm]
    exacts [mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _),
      mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)]
  nlinarith [norm_nonneg L, sq_nonneg (‖L (1, 0)‖ - ‖L (0, 1)‖)]

/-- **The Dirichlet integral of a smooth function of the torus** along a map with a lift is at most
a multiple of the bound for the lift. -/
theorem exists_lintegral_norm_fderiv_comp_le (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ g) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {A A' : ℝ≥0∞} {q : ℂ → AngleTorus} {F : ℂ → ℂ}, IsTorusLift A A' q F →
      ∀ r : ℂ, r = 1 ∨ r = -Complex.I → ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ,
        ENNReal.ofReal (‖fderiv ℝ (g ∘ cornerForm r q) z‖ ^ 2) ≤ K * A := by
  obtain ⟨hG, C, hC⟩ := exists_norm_fderiv_comp_proj_le hg
  refine ⟨ENNReal.ofReal (C ^ 2 * 2), ENNReal.ofReal_ne_top, fun {A A' q F} hF r hr => ?_⟩
  obtain ⟨P, hP, hPd⟩ := hF.differentiableAt r hr
  have hr1 : ‖r‖ = 1 := by rcases hr with rfl | rfl <;> simp
  refine le_trans ?_ (mul_le_mul_right (hF.dirichlet_le r hr) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' (measurableSet_Ioo.prod MeasurableSet.univ) ?_
  filter_upwards [hP.ae_notMem volume] with z hzP hz
  have heq : g ∘ cornerForm r q =ᶠ[𝓝 z] (g ∘ AngleTorus.proj) ∘ cornerForm r F :=
    eventually_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) fun w hw =>
      congrArg g (hF.proj_eq _ (mem_closedBall_zero_iff.2
        (norm_discChart_lt hr1 (by simpa using hw.1)).le)).symm
  rw [heq.fderiv_eq, fderiv_comp z (hG.differentiable (by simp) _) (hPd z hz hzP),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC _) 2) (norm_sq_le_two_mul _)
    (by positivity) (by positivity)

/-! ### The limit -/

/-- **Limits of holomorphic triangles of the torus.**  Maps to the torus that are holomorphic
triangles outside boundedly many squares whose sides tend to zero, with lifts of bounded Dirichlet
integrals, have a subsequence that converges in the open disc, off finitely many points, to a
holomorphic triangle. -/
theorem exists_subseq_tendsto_torusTriangle {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] {Z₁ : ℕ → ι₁ → ℝ × ℝ} {Z₂ : ℕ → ι₂ → ℝ × ℝ}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {A : ℝ≥0∞} (hA : A ≠ ⊤) {ε c : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε →
      (turnCoord Complex.I p).2 < -c)
    {q : ℕ → ℂ → AngleTorus}
    (hq : ∀ n, IsTorusTriangleOffSquares δ A ε c (r n) (Z₁ n) (Z₂ n) (q n)) :
    ∃ (φ : ℕ → ℕ) (x y v : AngleTorus) (e₀ : C(closedBall (0 : ℂ) 1, AngleTorus)) (B : Set ℂ),
      StrictMono φ ∧ IsWhitneyTriangle (range (δ 0)) (range (δ 1)) (range (δ 2)) x y v e₀ ∧
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e₀) z) ∧ B.Finite ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ B, ∀ N ∈ 𝓝 (diskExtension e₀ z),
        ∃ s > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall z s, q (φ n) w ∈ N := by
  set D : MultiDiagram 3 := torusMultiDiagram (by norm_num) hδ with hD
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  have hec := (he 0 1 (by decide)).contMDiff
  obtain ⟨K, hK, hKA⟩ := exists_lintegral_norm_fderiv_comp_le
    (hec.comp pointDiffeo.symm.contMDiff)
  have hf : ∀ n, IsSolutionOffSquares (D := D) 0 1 2 e
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) ε c (K * A).toReal (r n)
      (Z₁ n) (Z₂ n) (pointDiffeo.symm ∘ q n) := fun n => by
    obtain ⟨F, hF⟩ := (hq n).exists_lift
    have hle : ∀ s : ℂ, s = 1 ∨ s = -Complex.I → ∀ O : Set (ℝ × ℝ),
        ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O, ENNReal.ofReal
          (‖fderiv ℝ (e ∘ cornerForm s (pointDiffeo.symm ∘ q n)) z‖ ^ 2) ≤
            ENNReal.ofReal (K * A).toReal := fun s hs O => by
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hK hA)]
      exact (lintegral_mono_set inter_subset_left).trans (hKA hF s hs)
    exact ⟨isStripSolution_pointDiffeo_symm (hq n).lower,
      isStripSolution_pointDiffeo_symm (hq n).upper,
      isStripSolution_pointDiffeo_symm (hq n).corner, hle 1 (Or.inl rfl) _, hle _ (Or.inr rfl) _⟩
  obtain ⟨φ, x, y, v, c₀, U, B₁, B₂, hφ, hU, hB₁, hB₂, hl₁, hl₂, -, -⟩ :=
    exists_subseq_triangle_off_squares Δ (by decide) (by decide) (by decide)
      (Δ.isTriangleFamily_complexStructure 0 1 2) he hr hc hε hε1 hεc hf
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -, hUs, hUe⟩ := hU
  obtain ⟨B, hB, hlim⟩ : ∃ B : Set ℂ, B.Finite ∧ TendstoLocallyUniformlyOn
      (fun n => e ∘ pointDiffeo.symm ∘ q (φ n)) (e ∘ diskExtension U) atTop (ball 0 1 \ B) :=
    ⟨_, (hB₁.image _).union (hB₂.image _), tendstoLocallyUniformlyOn_ball_of_charts hε1 hεc hl₁ hl₂⟩
  set P : C(SymmetricProductSpace AngleTorus 1, AngleTorus) := ⟨pointDiffeo, pointDiffeo.continuous⟩
  have hext : diskExtension (P.comp U) = pointDiffeo ∘ diskExtension U :=
    funext (MaslovTransport.diskExtension_comp P U)
  refine ⟨φ, P x, P y, P v, P.comp U, B, hφ, ⟨fun z hz => congrArg P (h1 z hz),
    fun z hz => congrArg P (h2 z hz), fun z hz => congrArg P (h3 z hz),
    fun z hz h => mem_torus_iff_pointDiffeo.1 (h4 z hz h),
    fun z hz h h' => mem_torus_iff_pointDiffeo.1 (h5 z hz h h'),
    fun z hz h h' => mem_torus_iff_pointDiffeo.1 (h6 z hz h h')⟩, fun z hz => ?_, hB,
    fun z hz N hN => ?_⟩
  · have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension U) z :=
      (hUs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hp := pointDiffeo.mdifferentiable (by simp) (diskExtension U z)
    rw [hext]
    refine mdifferentiableAt_complex_of_real (hp.comp z hd) ?_
    rw [mfderiv_comp z hp hd]
    exact (congrArg (dPoint _) (hUe z hz)).trans (mfderiv_pointDiffeo_smul _ _)
  · rw [hext] at hN
    have hemb := (he 0 1 (by decide)).isClosedEmbedding
    have hN' := pointDiffeo.continuous.continuousAt.preimage_mem_nhds hN
    rw [hemb.isInducing.nhds_eq_comap] at hN'
    obtain ⟨ρ, hρ, hsub⟩ := (nhds_basis_ball.comap e).mem_iff.1 hN'
    obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim (ρ / 2) (half_pos hρ) z hz
    have hO : ball (0 : ℂ) 1 \ B ∈ 𝓝 z := (isOpen_ball.sdiff hB.isClosed).mem_nhds hz
    rw [nhdsWithin_eq_nhds.2 hO] at ht
    have hc := (hemb.continuous.continuousAt.comp
      (hUs.continuousOn.continuousAt (isOpen_ball.mem_nhds hz.1))).eventually
        (ball_mem_nhds _ (half_pos hρ))
    obtain ⟨s, hs, hst⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem ht hc)
    refine ⟨s, hs, hev.mono fun n hn w hw => ?_⟩
    have hw1 := hn w (hst hw).1
    have hw2 : dist (e (diskExtension U w)) (e (diskExtension U z)) < ρ / 2 := (hst hw).2
    have := hsub (show pointDiffeo.symm (q (φ n) w) ∈ e ⁻¹' ball (e (diskExtension U z)) ρ from
      mem_ball.2 ((dist_triangle_left _ _ _).trans_lt (by
        rw [Function.comp_apply] at hw1
        exact (add_lt_add hw1 hw2).trans_eq (add_halves ρ))))
    rwa [mem_preimage, pointDiffeo.apply_symm_apply] at this

end FurtherProofs.NeckTriangles
