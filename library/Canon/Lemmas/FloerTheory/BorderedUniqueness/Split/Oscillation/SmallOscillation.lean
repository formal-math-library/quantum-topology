/-
Solutions of tamed equations that avoid the basepoints move little on small squares.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.PolygonSmallEnergy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Oscillation.TamedDisc
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Oscillation.TamingChart

/-!
# Uniform continuity without bounds on the structures

Solutions on parts of the strip of equations whose structures are tamed with one constant and
complex near the diagonal, with values off an open set about the basepoints, are equicontinuous
at a fixed distance from the boundary of their domains.  Nothing is asked of the derivatives of
the structures: small squares carry little energy, in a chart with a constant taming form little
energy means little movement, and the squares where the values stay in one chart grow by
doubling.

## Main results

* `FloerTheory.BorderedUniqueness.exists_dist_embedding_le_of_energy`: the movement on one square.
* `FloerTheory.BorderedUniqueness.exists_dist_embedding_lt`: the equicontinuity.
-/

open Set Metric MeasureTheory Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- Little energy gives little movement on a small square whose values stay close together. -/
theorem exists_dist_embedding_le_of_energy (a : Fin n) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) (hemb : Topology.IsInducing e)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) e x)) {C₁ : ℝ}
    (hC₁ : 0 < C₁) :
    ∃ r₀ > 0, ∀ θ > 0, ∃ η > 0, ∀ (U : Set (ℝ × ℝ))
      (F : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d) (w : ℝ × ℝ) (R : ℝ),
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ v (U ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        planeVel v z (0, 1) = F z (v z) (planeVel v z (1, 0)) ∧
        (∀ x ∈ Δ.nearDiagonal, ∀ u : Fin D.d → ℂ, F z x u = Complex.I • u) ∧
        ∀ p : Fin D.d → D.Surface, Function.Injective p → ∀ u u' : Fin D.d → ℂ,
          mkDeriv p u' = F z (SymmetricProductSpace.mk p) (mkDeriv p u) →
            ∑ k, (Δ.metric.inner (p k) (u k) (u k) + Δ.metric.inner (p k) (u' k) (u' k)) ≤
              C₁ * ∑ k, Δ.metric.inner (p k) (Complex.I * u k) (u' k)) →
      w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → 0 < R → R ≤ 1 / 8 → closedBall w (2 * R) ⊆ U →
      (∀ z ∈ closedBall w (2 * R), z.1 = 0 ∨ z.1 = 1 → v z ∈ torus (range ∘ D.curve a)) →
      (∀ z ∈ closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        dist (e (v z)) (e (v w)) < r₀) →
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall w (2 * R),
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2) ≤ ENNReal.ofReal η →
      ∀ p ∈ closedBall w (R / 4) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∀ q ∈ closedBall w (R / 4) ∩ Icc (0 : ℝ) 1 ×ˢ univ, dist (e (v p)) (e (v q)) ≤ θ := by
  choose φ Ω L c hφ hx hc hΩ hΩL hL htame using exists_tamingChart Δ a hC₁
  -- compact balls in the charts
  choose r hr hrt using fun x => nhds_basis_closedBall.mem_iff.1
    ((φ x).open_target.mem_nhds ((φ x).map_source (hx x)))
  set O := fun x => (φ x).source ∩ φ x ⁻¹' ball (φ x x) (r x) with hOdef
  have hO : ∀ x, IsOpen (O x) := fun x => (φ x).isOpen_inter_preimage isOpen_ball
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO fun x _ =>
    mem_iUnion.2 ⟨x, hx x, mem_ball_self (hr x)⟩
  choose V hV hVO using fun x => hemb.isOpen_iff.1 (hO x)
  obtain ⟨r₀, hr₀, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_range he.continuous)
    (c := fun x : s => V x) (fun x => hV x) (by
      rintro - ⟨y, rfl⟩
      obtain ⟨x, hxs, hy⟩ := mem_iUnion₂.1 (hs (mem_univ y))
      exact mem_iUnion.2 ⟨⟨x, hxs⟩, by rwa [← hVO x] at hy⟩)
  -- the constants of each chart
  choose A hA hmove using fun x => exists_norm_sub_le_of_tamed (hΩ x) (hΩL x) (hc x)
  choose M hM using fun x => ((contDiffOn_comp_symm (hφ x) he).mono (hrt x)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  choose κ hκ0 hκ using fun x => exists_norm_le_fderiv_embedding (hφ x) he hinj
    (isCompact_closedBall (φ x x) (r x)) (hrt x)
  let B := fun x => (M x : ℝ) * A x * Real.sqrt (‖Ω x‖ * κ x ^ 2)
  have hB : ∀ x, 0 ≤ B x := fun x => by have := hA x; positivity
  refine ⟨r₀, hr₀, fun θ hθ => ?_⟩
  set Q := ∑ x ∈ s, B x + 1
  have hQ : 0 < Q := by
    have := Finset.sum_nonneg (s := s) fun x _ => hB x
    linarith
  refine ⟨(θ / Q) ^ 2, by positivity, fun U F v w R hU hv hF hw hR hR' hwU hedge hnear hen => ?_⟩
  obtain ⟨⟨x, hxs⟩, hball⟩ := hleb (e (v w)) ⟨v w, rfl⟩
  have hsrc : ∀ z ∈ closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      v z ∈ (φ x).source ∧ φ x (v z) ∈ closedBall (φ x x) (r x) := fun z hz => by
    have : v z ∈ e ⁻¹' V x := hball (mem_ball.2 (hnear z hz))
    rw [hVO] at this
    exact ⟨this.1, ball_subset_closedBall this.2⟩
  have hsub : closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ U ∩ Icc (0 : ℝ) 1 ×ˢ univ :=
    inter_subset_inter_left _ hwU
  set f := φ x ∘ v
  have hf : ContDiffOn ℝ ∞ f (closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_of_mem_maximalAtlas (hφ x)).comp (hv.mono hsub)
      fun z hz => (hsrc z hz).1
  have hd : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) v z := fun z hz =>
    ((hv z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩).contMDiffAt (mem_of_superset
      ((hU.inter (isOpen_Ioo.prod isOpen_univ)).mem_nhds hz)
      fun y hy => ⟨hy.1, Ioo_subset_Icc_self hy.2.1, hy.2.2⟩)).mdifferentiableAt (by simp)
  have hdf : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, v z ∈ (φ x).source → ∀ u : ℝ × ℝ,
      fderiv ℝ f z u =
        mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) (φ x) (v z) (planeVel v z u) := by
    intro z hz hzs u
    rw [← mfderiv_eq_fderiv,
      mfderiv_comp z ((mdifferentiable_of_mem_maximalAtlas (hφ x)).mdifferentiableAt hzs) (hd z hz)]
    rfl
  -- the energy in the chart is bounded by that in the embedding
  have henergy : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall w (2 * R),
      ENNReal.ofReal (Ω x (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))) ≤
        ENNReal.ofReal (‖Ω x‖ * κ x ^ 2 * (θ / Q) ^ 2) := by
    rw [ENNReal.ofReal_mul (show 0 ≤ ‖Ω x‖ * κ x ^ 2 by positivity)]
    refine le_trans ?_ (mul_le_mul_right hen _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono'
      ((isOpen_Ioo.prod isOpen_univ).measurableSet.inter measurableSet_closedBall) fun z hz => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hzU : z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ := ⟨hwU hz.2, hz.1⟩
    obtain ⟨hzs, hzb⟩ := hsrc z ⟨hz.2, Ioo_subset_Icc_self hz.1.1, hz.1.2⟩
    have hfd : DifferentiableAt ℝ f z := mdifferentiableAt_iff_differentiableAt.1
      (((mdifferentiable_of_mem_maximalAtlas (hφ x)).mdifferentiableAt hzs).comp z (hd z hzU))
    have hgd : DifferentiableAt ℝ (e ∘ (φ x).symm) (φ x (v z)) :=
      ((contDiffOn_comp_symm (hφ x) he).differentiableOn (by simp)).differentiableAt
        ((φ x).open_target.mem_nhds (hrt x hzb))
    have heq : e ∘ v =ᶠ[𝓝 z] (e ∘ (φ x).symm) ∘ f := by
      filter_upwards [(hd z hzU).continuousAt.preimage_mem_nhds
        ((φ x).open_source.mem_nhds hzs)] with y hy
      simp only [Function.comp_apply, f, (φ x).left_inv hy]
    have hchain : fderiv ℝ (e ∘ v) z =
        (fderiv ℝ (e ∘ (φ x).symm) (φ x (v z))).comp (fderiv ℝ f z) := by
      rw [heq.fderiv_eq, fderiv_comp z hgd hfd]
      rfl
    have hbound : ∀ u : ℝ × ℝ, ‖u‖ = 1 → ‖fderiv ℝ f z u‖ ≤ κ x * ‖fderiv ℝ (e ∘ v) z‖ :=
      fun u hu => (hκ x _ hzb _).trans (mul_le_mul_of_nonneg_left (by
        simpa only [hchain, ContinuousLinearMap.comp_apply, hu, mul_one] using
          (fderiv ℝ (e ∘ v) z).le_opNorm u) (hκ0 x))
    have h10 := hbound (1, 0) (by simp [Prod.norm_def])
    have h01 := hbound (0, 1) (by simp [Prod.norm_def])
    calc Ω x (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))
        ≤ ‖Ω x‖ * ‖fderiv ℝ f z (1, 0)‖ * ‖fderiv ℝ f z (0, 1)‖ :=
          (le_abs_self _).trans (by
            simpa using (Ω x).le_opNorm₂ (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)))
      _ ≤ ‖Ω x‖ * (κ x * ‖fderiv ℝ (e ∘ v) z‖) * (κ x * ‖fderiv ℝ (e ∘ v) z‖) := by
          have := hκ0 x
          gcongr
      _ = ‖Ω x‖ * κ x ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2 := by ring
  -- the map in the chart is tamed
  have htamed : ∀ z ∈ ball w (2 * R) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      c x * (‖fderiv ℝ f z (1, 0)‖ ^ 2 + ‖fderiv ℝ f z (0, 1)‖ ^ 2) ≤
        Ω x (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)) := by
    intro z hz
    have hzU : z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ := ⟨hwU (ball_subset_closedBall hz.1), hz.2⟩
    have hzs := (hsrc z ⟨ball_subset_closedBall hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩).1
    obtain ⟨hvel, hdiag, ht⟩ := hF z hzU
    rw [hdf z hzU hzs, hdf z hzU hzs]
    refine htame x (v z) hzs _ _ (fun hy => hvel.trans (hdiag _ hy _))
      fun p hp hpz u u' hu hu' => ht p hp u u' ?_
    rw [hu', hu, hpz]
    exact hvel
  intro p hp q hq
  have hin : ∀ z ∈ closedBall w (R / 4) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      z ∈ closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ univ := fun z hz =>
    ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have hmain := hmove x f w R (‖Ω x‖ * κ x ^ 2 * (θ / Q) ^ 2) hw hR hR' (by positivity)
    (hf.of_le (by norm_cast)) htamed
    (fun z hz h => hL x _ (hsrc z ⟨hz, by rcases h with h | h <;> simp [h], mem_univ _⟩).1
      (hedge z hz h)) henergy p hp q hq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hmain
  have hval : ∀ z ∈ closedBall w (2 * R) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      e (v z) = (e ∘ (φ x).symm) (f z) := fun z hz => by
    simp only [Function.comp_apply, f, (φ x).left_inv (hsrc z hz).1]
  calc dist (e (v p)) (e (v q)) = dist ((e ∘ (φ x).symm) (f p)) ((e ∘ (φ x).symm) (f q)) := by
        rw [hval p (hin p hp), hval q (hin q hq)]
    _ ≤ M x * ‖f p - f q‖ := by
        rw [← dist_eq_norm]
        exact (hM x).dist_le_mul _ (hsrc p (hin p hp)).2 _ (hsrc q (hin q hq)).2
    _ ≤ M x * (A x * (Real.sqrt (‖Ω x‖ * κ x ^ 2) * (θ / Q))) := by gcongr
    _ = B x * (θ / Q) := by ring
    _ ≤ Q * (θ / Q) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := Finset.single_le_sum (fun x _ => hB x) hxs
        linarith
    _ = θ := mul_div_cancel₀ θ hQ.ne'

/-- **Solutions move little on small squares.** -/
theorem exists_dist_embedding_lt {i j : Fin n} (hij : i ≠ j) {N : Set D.Surface}
    (hNo : IsOpen N) (hwN : ∀ m, D.w m ∈ N) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve i)) e) {C₁ δ ε : ℝ} (hC₁ : 0 < C₁) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ (U : Set (ℝ × ℝ))
      (F : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d),
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) F U v →
      IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ) → (∃ q ∈ U, q.1 = 0 ∨ q.1 = 1) →
      (∀ w ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ SymmetricProductSpace.points (v w), p ∉ N) →
      (∀ w ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        (∀ (x : SymmetricProductSpace D.Surface D.d) (a : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x),
          F w x (F w x a) = -a) ∧
        (∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, F w x a = Complex.I • a) ∧
        ∀ p : Fin D.d → D.Surface, Function.Injective p → ∀ a b : Fin D.d → ℂ,
          mkDeriv p b = F w (SymmetricProductSpace.mk p) (mkDeriv p a) →
            ∑ k, (Δ.metric.inner (p k) (a k) (a k) + Δ.metric.inner (p k) (b k) (b k)) ≤
              C₁ * ∑ k, Δ.metric.inner (p k) (Complex.I * a k) (b k)) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ U →
        ∀ z' ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist z' z ≤ ρ →
          dist (e (v z')) (e (v z)) < ε := by
  obtain ⟨r₁, hr₁, hstep₁⟩ :=
    exists_dist_embedding_le_of_energy Δ j he.contMDiff he.isClosedEmbedding.isInducing
      he.injective_mfderiv hC₁
  obtain ⟨r₂, hr₂, hstep₂⟩ :=
    exists_dist_embedding_le_of_energy Δ i he.contMDiff he.isClosedEmbedding.isInducing
      he.injective_mfderiv hC₁
  set θ := min (min r₁ r₂ / 32) (ε / 2)
  have hθ : 0 < θ := by have := lt_min hr₁ hr₂; positivity
  obtain ⟨η₁, hη₁, hmove₁⟩ := hstep₁ θ hθ
  obtain ⟨η₂, hη₂, hmove₂⟩ := hstep₂ θ hθ
  obtain ⟨ρE, hρE, henergy⟩ := Δ.exists_small_energy_solution hij hNo hwN he.contMDiff hC₁
    (δ := δ / 2) (η := min η₁ η₂) (by linarith) (lt_min hη₁ hη₂)
  set ρ := min (min (ρE / 16) (1 / 64)) (δ / 64)
  have hρ : 0 < ρ := by positivity
  have hρ₁ : 16 * ρ ≤ ρE := by
    have : ρ ≤ ρE / 16 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hρ₂ : ρ ≤ 1 / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₃ : ρ ≤ δ / 64 := min_le_right _ _
  refine ⟨ρ, hρ, fun U F v hsol hUc hedge hN hF z hz hzU z' hz' hzz' => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hS : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  -- the movement on squares of half side `r` away from the boundary of the large square
  let P : ℝ → Prop := fun r => ∀ c ∈ S, dist c z + 32 * r ≤ δ / 2 →
    ∀ p ∈ closedBall c r ∩ S, dist (e (v p)) (e (v c)) ≤ θ
  have hdouble : ∀ r, 0 < r → 2 * r ≤ ρ → P r → P (2 * r) := by
    intro r hr hrρ hP c hc hcz p hp
    have hball : closedBall c (δ / 2) ⊆ U := fun y hy =>
      hzU (mem_closedBall.2 ((dist_triangle y c z).trans (by
        have := mem_closedBall.1 hy; linarith)))
    have hchain : ∀ y ∈ closedBall c (16 * r) ∩ S, dist (e (v y)) (e (v c)) ≤ 16 * θ := by
      intro y hy
      set g := fun k : ℕ => AffineMap.lineMap c y ((k : ℝ) / 16)
      have hgS : ∀ k ≤ 16, g k ∈ S := fun k hk => hS.lineMap_mem hc hy.2
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (by norm_num)⟩
      have hgd : ∀ k l : ℕ, dist (g k) (g l) = dist ((k : ℝ) / 16) ((l : ℝ) / 16) * dist c y :=
        fun k l => dist_lineMap_lineMap _ _ _ _
      have hgc : g 0 = c := by simp [g]
      have key : ∀ k ≤ 16, dist (e (v (g k))) (e (v c)) ≤ k * θ := by
        intro k
        induction k with
        | zero => intro; simp [hgc]
        | succ k ih =>
          intro hk
          have hcy : dist c y ≤ 16 * r := by rw [dist_comm]; exact mem_closedBall.1 hy.1
          have h1 : dist (g (k + 1)) (g k) ≤ r := by
            rw [hgd, Real.dist_eq, Nat.cast_succ, show ((k : ℝ) + 1) / 16 - k / 16 = 1 / 16 by ring,
              abs_of_pos (by norm_num)]
            linarith
          have h2 : dist (g k) z + 32 * r ≤ δ / 2 := by
            have h3 : dist (g k) c ≤ 16 * r := by
              conv_lhs => rw [← hgc, hgd, Real.dist_eq, Nat.cast_zero, zero_div, sub_zero,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 16)]
              exact (mul_le_of_le_one_left dist_nonneg (div_le_one_of_le₀
                (by exact_mod_cast (k.le_succ.trans hk)) (by norm_num))).trans hcy
            have := dist_triangle (g k) c z
            linarith
          calc dist (e (v (g (k + 1)))) (e (v c))
              ≤ dist (e (v (g (k + 1)))) (e (v (g k))) + dist (e (v (g k))) (e (v c)) :=
                dist_triangle _ _ _
            _ ≤ θ + k * θ := add_le_add (hP _ (hgS k (k.le_succ.trans hk)) h2 _
                ⟨mem_closedBall.2 h1, hgS _ hk⟩) (ih (k.le_succ.trans hk))
            _ = (k + 1 : ℕ) * θ := by push_cast; ring
      simpa [g] using key 16 le_rfl
    have hlt : ∀ y ∈ closedBall c (2 * (8 * r)) ∩ S, dist (e (v y)) (e (v c)) < min r₁ r₂ := by
      intro y hy
      have h1 := hchain y ⟨closedBall_subset_closedBall (by linarith) hy.1, hy.2⟩
      have h2 : θ ≤ min r₁ r₂ / 32 := min_le_left _ _
      linarith
    have hU2 : closedBall c (2 * (8 * r)) ⊆ U :=
      (closedBall_subset_closedBall (by linarith)).trans hball
    have hE := henergy U F v hsol hUc hedge hN hF c hc (2 * (8 * r)) (by linarith) hball
    have hp' : p ∈ closedBall c (8 * r / 4) ∩ S :=
      ⟨closedBall_subset_closedBall (by linarith) hp.1, hp.2⟩
    have hc' : c ∈ closedBall c (8 * r / 4) ∩ S := ⟨mem_closedBall_self (by positivity), hc⟩
    have heq : ∀ y ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        planeVel v y (0, 1) = F y (v y) (planeVel v y (1, 0)) ∧ _ ∧ _ := fun y hy =>
      ⟨eq_apply_of_add_apply_eq_zero _ ((hF y hy).1 _) (hsol.equation y hy), (hF y hy).2.1,
        (hF y hy).2.2⟩
    have hnarrow : ∀ y ∈ closedBall c (2 * (8 * r)), |y.1 - c.1| ≤ 1 / 4 := fun y hy => by
      have : dist y.1 c.1 ≤ dist y c := le_max_left _ _
      rw [← Real.dist_eq]
      linarith [mem_closedBall.1 hy]
    rcases le_or_gt c.1 (1 / 2) with hh | hh
    · refine hmove₁ U F v c (8 * r) hsol.isOpen hsol.contMDiffOn heq hc (by linarith) (by linarith)
        hU2 (fun y hy h => ?_) (fun y hy => (hlt y hy).trans_le (min_le_left _ _))
        (hE.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) p hp' c hc'
      rcases h with h | h
      · obtain ⟨y₁, y₂⟩ := y
        exact (show y₁ = 0 from h) ▸ hsol.edge_zero y₂ ((show y₁ = 0 from h) ▸ hU2 hy)
      · linarith [(abs_le.1 (hnarrow y hy)).2, h.symm.le]
    · refine hmove₂ U F v c (8 * r) hsol.isOpen hsol.contMDiffOn heq hc (by linarith) (by linarith)
        hU2 (fun y hy h => ?_) (fun y hy => (hlt y hy).trans_le (min_le_right _ _))
        (hE.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) p hp' c hc'
      rcases h with h | h
      · linarith [(abs_le.1 (hnarrow y hy)).1, h.le]
      · obtain ⟨y₁, y₂⟩ := y
        exact (show y₁ = 1 from h) ▸ hsol.edge_one y₂ ((show y₁ = 1 from h) ▸ hU2 hy)
  -- at some small scale by uniform continuity
  have hcont : ContinuousOn (fun y => e (v y)) (closedBall z δ ∩ S) :=
    he.contMDiff.continuous.comp_continuousOn
      (hsol.contMDiffOn.continuousOn.mono (inter_subset_inter_left _ hzU))
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff_le.1
    (((isCompact_closedBall z δ).inter_right (isClosed_Icc.prod isClosed_univ))
      |>.uniformContinuousOn_of_continuous hcont) θ hθ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hr hρ) (by norm_num : (1 / 2 : ℝ) < 1)
  have hall : ∀ k ≤ m, P (ρ * (1 / 2) ^ (m - k)) := by
    intro k
    induction k with
    | zero =>
      intro _ c hc hcz p hp
      rw [Nat.sub_zero] at hcz hp
      have hs : ρ * (1 / 2 : ℝ) ^ m < r := by rwa [← lt_div_iff₀' hρ]
      have hs0 : 0 < ρ * (1 / 2 : ℝ) ^ m := by positivity
      have hpc := mem_closedBall.1 hp.1
      have := dist_triangle p c z
      exact huc p ⟨mem_closedBall.2 (by linarith), hp.2⟩ c
        ⟨mem_closedBall.2 (by linarith), hc⟩ (by linarith)
    | succ k ih =>
      intro hk
      have h1 : ρ * (1 / 2 : ℝ) ^ (m - (k + 1)) = 2 * (ρ * (1 / 2) ^ (m - k)) := by
        rw [show m - k = m - (k + 1) + 1 by omega, pow_succ]
        ring
      rw [h1]
      refine hdouble _ (by positivity) ?_ (ih (by omega))
      rw [← h1]
      exact mul_le_of_le_one_right hρ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hlast := hall m le_rfl z hz
    (by rw [dist_self, Nat.sub_self, pow_zero, mul_one]; linarith) z'
    ⟨mem_closedBall.2 (by rwa [Nat.sub_self, pow_zero, mul_one]), hz'⟩
  exact hlast.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))

end FloerTheory.BorderedUniqueness

end
