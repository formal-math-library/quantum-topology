/-
Points far apart that all curves of a compact family pass.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Hitting
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Points far apart that all curves of a compact family pass

A compact family of curves in a three-dimensional manifold, none of which stands still at time `0`,
is covered by finitely many boxes in which the curves are nearly vertical.  So the points of the
model in `Discs.Hitting` give finitely many points of the manifold, far apart in proportion to a
small radius `r`, such that every curve comes within `r` of one of them.

## Main results

* `exists_crossed_box`: the box about a curve of the family.
* `exists_finite_passing`: the finitely many points.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Near a point where its derivative is injective, a map changes distances by bounded factors. -/
theorem exists_eventually_dist_le {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V → E} {g' : V →L[ℝ] E}
    {x : V} (hg : HasStrictFDerivAt g g' x) (hi : Function.Injective g') :
    ∃ L ≥ 1, ∀ᶠ p : V × V in 𝓝 (x, x), dist (g p.1) (g p.2) ≤ L * dist p.1 p.2 ∧
      dist p.1 p.2 ≤ L * dist (g p.1) (g p.2) := by
  obtain ⟨K, hK, h⟩ := g'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ, C = K ∧ 0 < C := ⟨K, rfl, hK⟩
  have hd : 0 ≤ (2 * C)⁻¹ := by positivity
  refine ⟨1 + (2 * C + (‖g'‖ + (2 * C)⁻¹)), by simp; positivity, ?_⟩
  filter_upwards [hg.isLittleO.def (c := (2 * C)⁻¹) (by positivity)] with p hp
  have h1 : ‖p.1 - p.2‖ ≤ C * ‖g' (p.1 - p.2)‖ := by
    simpa [dist_eq_norm, hC] using h.le_mul_dist p.1 p.2
  have h2 := norm_sub_norm_le (g' (p.1 - p.2)) (g p.1 - g p.2)
  have h3 := norm_sub_norm_le (g p.1 - g p.2) (g' (p.1 - p.2))
  have h4 := g'.le_opNorm (p.1 - p.2)
  rw [dist_eq_norm, dist_eq_norm]
  have h5 : C * ((2 * C)⁻¹ * ‖p.1 - p.2‖) = ‖p.1 - p.2‖ / 2 := by field_simp
  have h6 := mul_nonneg hC0.le (norm_nonneg (p.1 - p.2))
  have h7 := mul_nonneg hC0.le (norm_nonneg (g p.1 - g p.2))
  have h8 := mul_nonneg (add_nonneg (norm_nonneg g') hd) (norm_nonneg (g p.1 - g p.2))
  constructor
  · linarith [norm_nonneg (p.1 - p.2)]
  · have h9 := mul_le_mul_of_nonneg_left (h2.trans ((norm_sub_rev _ _).trans_le hp)) hC0.le
    linarith [norm_nonneg (g p.1 - g p.2)]

variable {Z : Type*} [TopologicalSpace Z]

/-- The speed of a family of curves of class `C²` is locally Lipschitz in time. -/
theorem exists_lipschitz_deriv {E' H' V : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [ChartedSpace H' Z]
    [IsManifold J ∞ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × Z → V} {z : Z}
    (hG : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) 2 G (0, z)) :
    ∃ (G' : ℝ × Z → V) (K : ℝ), 0 ≤ K ∧ ContinuousAt G' (0, z) ∧
      ∃ ε > 0, ∀ᶠ w in 𝓝 z, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => G (s, w)) (G' (t, w)) t ∧
        ∀ s ∈ Ioo (-ε) ε, dist (G' (s, w)) (G' (t, w)) ≤ K * |s - t| := by
  let ψ := extChartAt J z
  let g : ℝ × E' → V := fun p => G (p.1, ψ.symm p.2)
  have hg : ContDiffAt ℝ 2 g (0, ψ z) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E') J 2 ψ.symm (ψ z) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt (extChartAt_target_mem_nhds z)).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) (𝓘(ℝ, ℝ).prod J) 2
        (fun p : ℝ × E' => (p.1, ψ.symm p.2)) (0, ψ z) :=
      contMDiffAt_fst.prodMk (h1.comp (0, ψ z) contMDiffAt_snd)
    have h3 := ContMDiffAt.comp (0, ψ z) (g := G) (by simpa [ψ] using hG) h2
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ × E') 𝓘(ℝ, V) 2 g (0, ψ z) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h3
    exact h4.contDiffAt
  obtain ⟨K, U, hU, hK⟩ := (hg.fderiv_right (m := 1) le_rfl).exists_lipschitzOnWith
  have hψ : Tendsto (fun p : ℝ × Z => (p.1, ψ p.2)) (𝓝 (0, z)) (𝓝 (0, ψ z)) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (x := ((0 : ℝ), z)) (f := Prod.snd)
      (continuousAt_extChartAt z) continuousAt_snd)
  have h1 := hψ.eventually ((hg.eventually (by simp)).and hU)
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, Q, hQ, h1⟩ := eventually_prod_iff.1 h1
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 hP
  refine ⟨fun p => fderiv ℝ g (p.1, ψ p.2) (1, 0), K, K.2, ?_, ε, hε, ?_⟩
  · have h3 : ContinuousAt (fderiv ℝ g) (0, ψ z) := (hg.fderiv_right (m := 1) le_rfl).continuousAt
    exact ((ContinuousAt.comp (x := ((0 : ℝ), z)) h3 hψ).clm_apply continuousAt_const)
  · filter_upwards [hQ, extChartAt_source_mem_nhds (I := J) z] with w hw hs t ht
    have hb : ∀ s ∈ Ioo (-ε) ε, s ∈ ball (0 : ℝ) ε := fun s hs => by
      rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    obtain ⟨h3, h4⟩ := h1 (h2 t (hb t ht)) hw
    constructor
    · have h5 : HasDerivAt (fun s : ℝ => (s, ψ w)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
      have h6 := (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h5
      refine h6.congr_of_eventuallyEq (.of_forall fun s => ?_)
      exact congrArg (fun u => G (s, u)) (ψ.left_inv hs).symm
    · intro s hs
      obtain ⟨-, h5⟩ := h1 (h2 s (hb s hs)) hw
      have h6 := hK.dist_le_mul _ h5 _ h4
      rw [dist_eq_norm] at h6 ⊢
      rw [← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      simpa [Prod.dist_eq, Real.dist_eq] using h6

omit [TopologicalSpace Z] in
/-- A curve whose speed is Lipschitz is close to its tangent. -/
theorem dist_le_of_lipschitz_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c c' : ℝ → V} {K t : ℝ} (ht : 0 ≤ t) (hc : ∀ s ∈ Icc 0 t, HasDerivAt c (c' s) s)
    (hK : ∀ s ∈ Icc 0 t, dist (c' s) (c' 0) ≤ K * s) (hK0 : 0 ≤ K) :
    dist (c t) (c 0 + t • c' 0) ≤ K * t ^ 2 := by
  have h := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K * t)
    (f := fun s => c s - s • c' 0) (f' := fun s => c' s - (1 : ℝ) • c' 0)
    (fun s hs => ((hc s hs).sub ((hasDerivAt_id s).smul_const (c' 0))).hasDerivWithinAt)
    (fun s hs => by
      rw [one_smul, ← dist_eq_norm]
      exact (hK s hs).trans (mul_le_mul_of_nonneg_left hs.2 hK0))
    (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  rw [dist_eq_norm]
  calc _ = _ := by congr 1; simp; abel
    _ ≤ _ := h
    _ = _ := by rw [sub_zero, Real.norm_of_nonneg ht]; ring

/-- Curves that cross a plane at a point, after a change of scale and speed. -/
theorem exists_crossing {G G' : ℝ × Z → (ℝ × ℝ) × ℝ} {z : Z} {K ε σ : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hσ : 0 < σ) (hG : ContinuousAt G (0, z)) (hG0 : G (0, z) = 0) (hG' : ContinuousAt G' (0, z))
    (hG'0 : G' (0, z) = ((0, 0), 1))
    (h : ∀ᶠ w in 𝓝 z, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => G (s, w)) (G' (t, w)) t ∧
      ∀ s ∈ Ioo (-ε) ε, dist (G' (s, w)) (G' (t, w)) ≤ K * |s - t|) :
    ∃ τ > 0, ∀ᶠ w in 𝓝 z, ∃ (t₀ k : ℝ) (x m : ℝ × ℝ), ‖x‖ ≤ 1 ∧ ‖m‖ ≤ 1 ∧ ∀ t ∈ Icc 0 τ,
      t₀ + k * t ∈ Ioo (-ε) ε ∧
        dist (σ⁻¹ • G (t₀ + k * t, w)) (x + t • m, t) ≤ 4 * σ * K * t ^ 2 := by
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), z), dist (G' p) ((0, 0), 1) < 1 / 4 := by
    rw [ContinuousAt, hG'0] at hG'
    exact hG'.eventually (ball_mem_nhds _ (by norm_num))
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, Q, hQ, h1⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1
    (hP.and (ball_mem_nhds (0 : ℝ) (lt_min hε hσ)))
  have hb {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : P t ∧ t ∈ Ioo (-ε) ε ∧ |t| < σ := by
    have h := h2 t (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt])
    rw [dist_zero_right, Real.norm_eq_abs, lt_min_iff, abs_lt] at h
    exact h
  have h3 : ∀ᶠ w in 𝓝 z, ‖G (0, w)‖ < min (δ / 8) (σ / 4) := by
    have h : Tendsto (fun w => G (0, w)) (𝓝 z) (𝓝 0) :=
      hG0 ▸ ContinuousAt.comp (f := fun w => ((0 : ℝ), w)) hG (by fun_prop)
    have := h.eventually (ball_mem_nhds _ (show 0 < min (δ / 8) (σ / 4) by positivity))
    simpa using this
  refine ⟨δ / (8 * σ), by positivity, ?_⟩
  filter_upwards [h, h3, hQ] with w hw h4 h5
  obtain ⟨h4, h4'⟩ := lt_min_iff.1 h4
  have hv {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : dist (G' (t, w)) ((0, 0), 1) < 1 / 4 := h1 (hb ht).1 h5
  have hd {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : HasDerivAt (fun s => G (s, w)) (G' (t, w)) t :=
    (hw t (hb ht).2.1).1
  have h6 {t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
      dist (G (t, w)) (G (0, w) + t • ((0, 0), 1)) ≤ 1 / 4 * |t| := by
    have h := (convex_Ioo (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / 4)
      (f := fun s => G (s, w) - s • (((0, 0), 1) : (ℝ × ℝ) × ℝ))
      (fun s hs => ((hd hs).sub ((hasDerivAt_id s).smul_const _)).hasDerivWithinAt)
      (fun s hs => by
        rw [one_smul, ← dist_eq_norm]
        exact (hv hs).le) (x := 0) (y := t) (by simpa using hδ) ht
    rw [dist_eq_norm]
    calc _ = _ := by congr 1; simp; abel
      _ ≤ _ := h
      _ = _ := by rw [sub_zero, Real.norm_eq_abs]
  have h7 {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : |(G (t, w)).2 - t| ≤ 1 / 4 * |t| + δ / 8 ∧
      ‖(G (t, w)).1‖ ≤ 1 / 4 * |t| + σ / 4 := by
    have h := h6 ht
    rw [Prod.dist_eq, max_le_iff] at h
    have h8 : ‖(G (0, w)).1‖ ≤ ‖G (0, w)‖ := le_max_left _ _
    have h9 : ‖(G (0, w)).2‖ ≤ ‖G (0, w)‖ := le_max_right _ _
    constructor
    · have h := h.2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, Real.dist_eq] at h
      rw [Real.norm_eq_abs, abs_le] at h9
      rw [abs_le] at h ⊢
      constructor <;> linarith
    · have h := h.1
      simp only [Prod.fst_add, Prod.smul_fst, dist_eq_norm, Prod.mk_zero_zero, smul_zero,
        add_zero] at h
      linarith [norm_sub_norm_le (G (t, w)).1 (G (0, w)).1]
  obtain ⟨t₀, ht₀, h0⟩ : ∃ t ∈ Icc (-(δ / 2)) (δ / 2), (G (t, w)).2 = 0 := by
    have hδ' : |δ / 2| = δ / 2 := abs_of_pos (by positivity)
    have ha := (h7 (t := -(δ / 2)) ⟨by linarith, by linarith⟩).1
    have hb := (h7 (t := δ / 2) ⟨by linarith, by linarith⟩).1
    rw [abs_neg, hδ', abs_le] at ha
    rw [hδ', abs_le] at hb
    exact intermediate_value_Icc (by linarith) (fun t ht => (hd (t := t) ⟨by linarith [ht.1],
      by linarith [ht.2]⟩).continuousAt.continuousWithinAt.snd) ⟨by linarith, by linarith⟩
  have ht₀' : t₀ ∈ Ioo (-δ) δ := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = G' (t₀, w) := ⟨_, rfl⟩
  have h8 := hv ht₀'
  rw [← hv', Prod.dist_eq, max_lt_iff, Prod.mk_zero_zero, dist_zero_right, Real.dist_eq,
    abs_lt] at h8
  obtain ⟨h8, h9, h10⟩ := h8
  have hv0 : 0 < v.2 := by linarith
  refine ⟨t₀, σ / v.2, σ⁻¹ • (G (t₀, w)).1, v.2⁻¹ • v.1, ?_, ?_, fun t ht => ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, inv_mul_le_iff₀ hσ, mul_one]
    linarith [(h7 ht₀').2, (hb ht₀').2.2]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hv0.le, inv_mul_le_iff₀ hv0]
    linarith
  have hk : σ / v.2 ≤ 4 / 3 * σ := by
    rw [div_le_iff₀ hv0]
    nlinarith
  have hk0 : 0 < σ / v.2 := by positivity
  have hτ {s : ℝ} (hs : s ∈ Icc 0 t) : t₀ + σ / v.2 * s ∈ Ioo (-δ) δ := by
    have h1 : σ / v.2 * s ≤ 4 / 3 * σ * (δ / (8 * σ)) :=
      mul_le_mul hk (hs.2.trans ht.2) hs.1 (by positivity)
    have h2 : 4 / 3 * σ * (δ / (8 * σ)) = δ / 6 := by
      field_simp
      norm_num
    have h3 := mul_nonneg hk0.le hs.1
    exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  refine ⟨(hb (hτ (right_mem_Icc.2 ht.1))).2.1, ?_⟩
  have h := dist_le_of_lipschitz_deriv (K := 4 * σ * K)
    (c := fun s => σ⁻¹ • G (t₀ + σ / v.2 * s, w))
    (c' := fun s => v.2⁻¹ • G' (t₀ + σ / v.2 * s, w)) ht.1 (fun s hs => ?_) (fun s hs => ?_)
    (by positivity)
  · convert h using 2
    rw [mul_zero, add_zero, ← hv']
    ext <;> simp [h0, hv0.ne']
  · have h := (hd (hτ hs)).scomp s (((hasDerivAt_id s).const_mul (σ / v.2)).const_add t₀)
    refine HasDerivAt.congr_deriv (h.const_smul σ⁻¹) ?_
    rw [mul_one, smul_smul]
    congr 1
    field_simp
  · have h := (hw _ (hb (hτ (left_mem_Icc.2 ht.1))).2.1).2 _ (hb (hτ hs)).2.1
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hv0.le, inv_mul_le_iff₀ hv0]
    refine h.trans ?_
    rw [mul_zero, add_zero, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hk0.le hs.1)]
    have h1 : σ / v.2 ≤ v.2 * (4 * σ) := hk.trans (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hK hs.1)
    linarith

variable {M E E' H' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [ChartedSpace H' Z] [IsManifold J ∞ Z]

/-- A box in which the curves of a family are nearly vertical. -/
theorem exists_crossed_box {e : M → E} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {F : ℝ × Z → M} {z : Z}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod J) (𝓡 3) 2 F (0, z))
    (hF0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, z)) 0 (1 : ℝ) ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ (f : (ℝ × ℝ) × ℝ → E) (L K τ : ℝ), 0 < τ ∧ (∀ y, f y ∈ range e) ∧
      (∀ x ∈ closedBall 0 2, ∀ y ∈ closedBall 0 2,
        dist (f x) (f y) ≤ L * dist x y ∧ dist x y ≤ L * dist (f x) (f y)) ∧
      ∀ᶠ w in 𝓝 z, ∃ (t₀ k : ℝ) (c : ℝ → (ℝ × ℝ) × ℝ) (x m : ℝ × ℝ), ‖x‖ ≤ 1 ∧ ‖m‖ ≤ 1 ∧
        ∀ t ∈ Icc 0 τ, t₀ + k * t ∈ Ioo (-T) T ∧ dist (c t) (x + t • m, t) ≤ K * t ^ 2 ∧
          f (c t) = e (F (t₀ + k * t, w)) := by
  let q := extChartAt (𝓡 3) (F (0, z))
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
    v = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, z)) 0 (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ, A v = ((0, 0), 1) := by
    obtain ⟨B⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 3)) (F := (ℝ × ℝ) × ℝ) (by simp)
    obtain ⟨B', hB'⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) (x := B v)
      (y := ((0, 0), 1)) (B.map_ne_zero_iff.2 (hv ▸ hF0)) (by simp)
    exact ⟨B.trans B', hB'⟩
  let G : ℝ × Z → (ℝ × ℝ) × ℝ := fun p => A (q (F p) - q (F (0, z)))
  let g : (ℝ × ℝ) × ℝ → E := fun y => e (q.symm (q (F (0, z)) + A.symm y))
  have hqF : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2
      (fun p => q (F p)) (0, z) :=
    ContMDiffAt.comp (0, z) (contMDiffAt_extChartAt (I := 𝓡 3) (x := F (0, z)) (n := 2)) hF
  have hG : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, (ℝ × ℝ) × ℝ) 2 G (0, z) :=
    (A.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp (0, z) hqF
  have hg : ∃ g' : (ℝ × ℝ) × ℝ →L[ℝ] E, HasStrictFDerivAt g g' 0 ∧ Function.Injective g' := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, E) ∞ (e ∘ q.symm) (q (F (0, z))) :=
      he.contMDiffAt.comp _ ((contMDiffOn_extChartAt_symm (F (0, z))).contMDiffAt
        (extChartAt_target_mem_nhds (F (0, z))))
    have h2 := h1.contDiffAt.hasStrictFDerivAt (by simp)
    have h3 : fderiv ℝ (e ∘ q.symm) (q (F (0, z))) = mfderiv (𝓡 3) 𝓘(ℝ, E) e (F (0, z)) := by
      rw [(he.mdifferentiable (by simp) _).mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, q,
        Function.id_comp, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    have h4 : HasStrictFDerivAt (fun y => q (F (0, z)) + A.symm y)
        (A.symm : (ℝ × ℝ) × ℝ →L[ℝ] _) 0 :=
      A.symm.hasStrictFDerivAt.const_add _
    refine ⟨_, HasStrictFDerivAt.comp (0 : (ℝ × ℝ) × ℝ) (g := e ∘ q.symm)
      (by simpa using h2) h4, ?_⟩
    rw [h3]
    exact (hi _).comp A.symm.injective
  obtain ⟨g', hg, hg'⟩ := hg
  obtain ⟨L, hL, hgL⟩ := exists_eventually_dist_le hg hg'
  obtain ⟨G', K, hK, hG', ε, hε, h⟩ := exists_lipschitz_deriv hG
  have hG0 : G (0, z) = 0 := by simp [G]
  have hG'0 : G' (0, z) = ((0, 0), 1) := by
    have h1 := (h.self_of_nhds 0 ⟨by linarith, hε⟩).1
    have h2 : HasDerivAt (fun t => q (F (t, z))) v 0 := by
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 2 (fun t => F (t, z)) 0 :=
        ContMDiffAt.comp (0 : ℝ) (f := fun t : ℝ => (t, z)) hF
          (contMDiffAt_id.prodMk contMDiffAt_const)
      have h4 := (h3.mdifferentiableAt (by simp)).hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ, Function.comp_id] at h4
      have h5 : HasFDerivAt (fun t : ℝ => q (F (t, z)))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, z)) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 :=
        hasFDerivWithinAt_univ.1 h4
      rw [hv]
      exact h5.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
    have h3 := A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.sub_const (q (F (0, z))))
    exact (h1.unique h3).trans hA
  have hFq : ∀ᶠ p in 𝓝 ((0 : ℝ), z), F p ∈ q.source :=
    hF.continuousAt.eventually (extChartAt_source_mem_nhds _)
  rw [nhds_prod_eq] at hFq
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hFq
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff_ball.1
    (hP.and (ball_mem_nhds (0 : ℝ) (lt_min hε hT)))
  have hδ' {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : P t ∧ t ∈ Ioo (-ε) ε ∧ t ∈ Ioo (-T) T := by
    have h := hδP t (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt])
    rw [dist_zero_right, Real.norm_eq_abs, lt_min_iff, abs_lt, abs_lt] at h
    exact h
  obtain ⟨ρ, hρ, hgρ⟩ := Metric.eventually_nhds_iff_ball.1 hgL
  obtain ⟨τ, hτ, hc⟩ := exists_crossing hK hδ (σ := ρ / 3) (by positivity) hG.continuousAt hG0
    hG' hG'0 (h.mono fun w hw t ht =>
      ⟨(hw t (hδ' ht).2.1).1, fun s hs => (hw t (hδ' ht).2.1).2 s (hδ' hs).2.1⟩)
  refine ⟨fun y => g ((ρ / 3) • y), L * (ρ / 3) + L * (ρ / 3)⁻¹, 4 * (ρ / 3) * K, τ, hτ,
    fun y => mem_range_self _, fun x hx y hy => ?_, ?_⟩
  · have hσ : 0 < ρ / 3 := by positivity
    have hb {x : (ℝ × ℝ) × ℝ} (hx : x ∈ closedBall 0 2) : ‖(ρ / 3) • x‖ < ρ := by
      rw [mem_closedBall_zero_iff] at hx
      rw [norm_smul, Real.norm_of_nonneg hσ.le]
      nlinarith
    have h1 := hgρ ((ρ / 3) • x, (ρ / 3) • y) (by
      rw [mem_ball, dist_eq_norm, Prod.norm_def]
      simpa using ⟨hb hx, hb hy⟩)
    rw [dist_smul₀, Real.norm_of_nonneg hσ.le, ← le_inv_mul_iff₀ hσ] at h1
    have hL0 : 0 ≤ L := by linarith
    rw [add_mul, add_mul]
    refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
    · rw [← mul_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · rw [mul_left_comm, ← mul_assoc]
      exact le_add_of_nonneg_left (by positivity)
  · filter_upwards [hc, hQ] with w ⟨t₀, k, x, m, hx, hm, hc⟩ hw
    refine ⟨t₀, k, fun t => (ρ / 3)⁻¹ • G (t₀ + k * t, w), x, m, hx, hm,
      fun t ht => ⟨?_, (hc t ht).2, ?_⟩⟩
    · exact (hδ' (hc t ht).1).2.2
    · have h1 := q.left_inv (hPQ (hδ' (hc t ht).1).1 hw)
      have h2 := smul_inv_smul₀ (show ρ / 3 ≠ 0 by positivity) (G (t₀ + k * t, w))
      simp only [h2]
      simp [g, G, h1]

/-- **Points far apart that all curves of a compact family pass.**  Distances are measured after an
immersion `e` into a normed space.  For small `r` there are finitely many points, as far apart as
one likes in proportion to `r`, such that every curve of the family is close to one of them at some
small time. -/
theorem exists_finite_passing {e : M → E} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {F : ℝ × Z → M} {K : Set Z}
    (hK : IsCompact K) (hF : ∀ z ∈ K, ContMDiffAt (𝓘(ℝ, ℝ).prod J) (𝓡 3) 2 F (0, z))
    (hF0 : ∀ z ∈ K, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => F (t, z)) 0 (1 : ℝ) ≠ 0) {C T : ℝ}
    (hC : 0 < C) (hT : 0 < T) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ P : Set M, P.Finite ∧
      (P.Pairwise fun p q => C * r ≤ dist (e p) (e q)) ∧
      ∀ z ∈ K, ∃ t ∈ Ioo (-T) T, ∃ p ∈ P, dist (e (F (t, z))) (e p) ≤ r := by
  have h z (hz : z ∈ K) := exists_crossed_box he hi (hF z hz) (hF0 z hz) hT
  choose! f L k τ hτ hfe hfd hfc using h
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover _ hfc
  obtain ⟨L₀, hL₀⟩ := (insert 1 (s.image L)).exists_le
  obtain ⟨k₀, hk₀⟩ := (insert 0 (s.image k)).exists_le
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := (((Filter.eventually_all_finset s).2 fun z hz =>
    Ioo_mem_nhdsGT (hτ z (hsK z hz))).and self_mem_nhdsWithin).exists
  simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hL₀ hk₀
  obtain ⟨r₀, hr₀, h⟩ := exists_separated_hitting (ι := s) (f := fun i => f i) hL₀.1
    (fun i x hx y hy => (hfd i (hsK i i.2) x hx y hy).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right (hL₀.2 i i.2) dist_nonneg))
      fun h => h.trans (mul_le_mul_of_nonneg_right (hL₀.2 i i.2) dist_nonneg)) hk₀.1 hτ₀' hC
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨P, hP, hPC, hPe, hPh⟩ := h r hr
  obtain ⟨P, rfl, hPi⟩ := exists_image_eq_injOn_of_subset_range (f := e) (t := P) fun p hp => by
    obtain ⟨i, y, -, rfl⟩ := hPe p hp
    exact hfe i (hsK i i.2) y
  refine ⟨P, hP.of_finite_image hPi, fun p hp q hq hpq => hPC (mem_image_of_mem e hp)
    (mem_image_of_mem e hq) (hPi.ne hp hq hpq), fun z hz => ?_⟩
  obtain ⟨i, hi, t₀, v, c, x, m, hx, hm, hc⟩ := mem_iUnion₂.1 (hs hz)
  obtain ⟨t, ht, -, _, ⟨p, hp, rfl⟩, hd⟩ := hPh ⟨i, hi⟩ c x m hx hm fun t ht =>
    (hc t ⟨ht.1, ht.2.trans (hτ₀ i hi).2.le⟩).2.1.trans
      (mul_le_mul_of_nonneg_right (hk₀.2 i hi) (sq_nonneg t))
  obtain ⟨h1, -, h2⟩ := hc t ⟨ht.1, ht.2.trans (hτ₀ i hi).2.le⟩
  exact ⟨_, h1, p, hp, h2 ▸ hd⟩

end FurtherProofs.TautFoliation
