/-
Common points of a submanifold and its images under a flow after a short time.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransversePosition

/-!
# Flows at short times

A flow moves a closed submanifold `V`.  After a short time the image meets `V` near a point `p`
only if the velocity at `p` is tangent to `V`.  If `p` is a fixed point and the derivative of the
velocity keeps no vector tangent to `V`, then `p` is the only common point near `p`, and the two
submanifolds are transverse there.

## Main results

* `SymplecticKhovanov.eventually_forall_mem`: the common points are fixed points.
* `SymplecticKhovanov.eventually_eq_zero_of_mem`: the image is transverse to the submanifold.
-/

open Set Filter Function Module EmbeddedKahler HigherBord FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SymplecticKhovanov

/-- **Double differences.** The change in the time of the change in the point is a product, up to
smaller terms. -/
theorem eventually_norm_double_sub_le {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × E → W} (hF : ContDiff ℝ 2 F) (p : E) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), p), ‖F q - F (0, q.2) - (F (q.1, p) - F (0, p)) -
      q.1 • fderiv ℝ (fun y => fderiv ℝ F (0, y) (1, 0)) p (q.2 - p)‖ ≤
        ε * |q.1| * ‖q.2 - p‖ := by
  set Z : ℝ × E → W := fun q => fderiv ℝ F q (1, 0) with hZ
  have hZs : ContDiff ℝ 1 Z := (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  set B := fderiv ℝ (fun y => Z (0, y)) p
  have hZd : ∀ q : ℝ × E, HasFDerivAt (fun y => Z (q.1, y))
      ((fderiv ℝ Z q).comp (.inr ℝ ℝ E)) q.2 := fun q =>
    HasFDerivAt.comp (g := Z) (f := fun y : E => (q.1, y)) q.2
      (hZs.differentiable one_ne_zero q).hasFDerivAt (hasFDerivAt_prodMk_right q.1 q.2)
  have hB : B = (fderiv ℝ Z (0, p)).comp (.inr ℝ ℝ E) := (hZd (0, p)).fderiv
  have hcont : ContinuousAt (fun q : ℝ × E => (fderiv ℝ Z q).comp (.inr ℝ ℝ E)) (0, p) :=
    ((hZs.continuous_fderiv one_ne_zero).clm_comp continuous_const).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually (Metric.closedBall_mem_nhds _ hε))
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), p) hδ] with q hq
  rw [← ball_prod_same] at hq hball
  have h1 : ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖Z (t, q.2) - Z (t, p) - B (q.2 - p)‖ ≤ ε * ‖q.2 - p‖ :=
    fun t ht => by
      have h := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fun y => Z (t, y)) (φ := B) (C := ε) (fun y _ => (hZd (t, y)).hasFDerivWithinAt)
        (fun y hy => by
          rw [hB, ← dist_eq_norm]
          exact hball (t, y) ⟨ht, hy⟩) (Metric.mem_ball_self hδ) hq.2
      exact h
  have h2 : ∀ t : ℝ, ∀ y, HasDerivAt (fun t => F (t, y)) (Z (t, y)) t := fun t y =>
    ((hF.differentiable two_ne_zero (t, y)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have h3 := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => F (t, q.2) - F (t, p) - t • B (q.2 - p)) (C := ε * ‖q.2 - p‖)
    (fun t _ => (((h2 t q.2).sub (h2 t p)).sub
      ((hasDerivAt_id t).smul_const (B (q.2 - p)))).hasDerivWithinAt)
    (fun t ht => by simpa using h1 t ht) (Metric.mem_ball_self hδ) hq.1
  rw [sub_zero, Real.norm_eq_abs, mul_right_comm] at h3
  refine le_trans (le_of_eq (congrArg _ ?_)) h3
  simp only [zero_smul, sub_zero]
  abel

/-- An injective linear map is bounded below. -/
theorem exists_pos_mul_norm_le {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {T : E →L[ℝ] W}
    (hT : Injective T) : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖T v‖ := by
  obtain ⟨K, hK, h⟩ := (T : E →ₗ[ℝ] W).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hT)
  refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa using h.le_mul_norm_sub v 0

section Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {Φ : ℝ × E → E} (hΦ : ContDiff ℝ ∞ Φ) (h0 : ∀ y, Φ (0, y) = y) {p : E} (hp : ∀ t, Φ (t, p) = p)
  {V : Set E}

include hΦ h0 hp

/-- **The fixed point is isolated.** If no vector tangent to the submanifold stays so under the
derivative of the velocity, nearby points of the submanifold leave it. -/
theorem eventually_eq_of_mem (hV : IsSubmanifold d V) (hpV : p ∈ V)
    (hS : ∀ v ∈ tangent V p, fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) p v ∈ tangent V p →
      v = 0) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), p), q.1 ≠ 0 → q.2 ∈ V → Φ q ∈ V → q.2 = p := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨c, g, -, hg, hgs, U, hU, hpU, hVU⟩ := hV p hpV
  have htan := tangent_eq_ker hpV ⟨hg, hgs, U, hU, hpU, hVU⟩
  set X : E → E := fun y => fderiv ℝ Φ (0, y) (1, 0) with hX
  set S := fderiv ℝ X p
  have hXs : ContDiff ℝ ∞ X := ((hΦ.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hX0 : X p = 0 := by
    have h1 : HasDerivAt (fun t => Φ (t, p)) (X p) 0 :=
      ((hΦ.differentiable (by simp) (0, p)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
    simp only [hp] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) p)
  -- the equation of the submanifold along the family
  have hgd : ∀ y, HasFDerivAt g (fderiv ℝ g y) y := fun y =>
    (hg.differentiable (by simp) y).hasFDerivAt
  have hF : ContDiff ℝ 2 (g ∘ Φ) := (hg.comp hΦ).of_le
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hB : fderiv ℝ (fun y => fderiv ℝ (g ∘ Φ) (0, y) (1, 0)) p = (fderiv ℝ g p).comp S := by
    have h1 : (fun y => fderiv ℝ (g ∘ Φ) (0, y) (1, 0)) = fun y => fderiv ℝ g y (X y) :=
      funext fun y => by
        have h2 := (hgd (Φ (0, y))).comp (0, y) (hΦ.differentiable (by simp) (0, y)).hasFDerivAt
        rw [h2.fderiv, h0]
        rfl
    have h3 := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      p).hasFDerivAt.clm_apply (hXs.differentiable (by simp) p).hasFDerivAt
    rw [h1, h3.fderiv, hX0]
    ext v
    simp [S]
  let T : E →L[ℝ] (Fin c → ℝ) × (Fin c → ℝ) := (fderiv ℝ g p).prod ((fderiv ℝ g p).comp S)
  have hT : Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    exact hS v (htan ▸ h1) (htan ▸ h2)
  obtain ⟨k, hk, hkT⟩ := exists_pos_mul_norm_le hT
  have h1 := eventually_norm_double_sub_le hF p (half_pos hk)
  have h2 : ∀ᶠ q in 𝓝 ((0 : ℝ), p), ‖g q.2 - g p - fderiv ℝ g p (q.2 - p)‖ ≤ k / 2 * ‖q.2 - p‖ :=
    (continuous_snd.tendsto ((0 : ℝ), p)).eventually
      ((hasFDerivAt_iff_isLittleO.1 (hgd p)).def (half_pos hk))
  have h3 : ∀ᶠ q in 𝓝 ((0 : ℝ), p), q.2 ∈ U ∧ Φ q ∈ U := by
    refine ((continuous_snd.tendsto ((0 : ℝ), p)).eventually (hU.mem_nhds hpU)).and
      ((hΦ.continuous.tendsto ((0 : ℝ), p)).eventually (hU.mem_nhds ?_))
    rwa [h0]
  filter_upwards [h1, h2, h3] with q h1 h2 h3 hq hqV hqV'
  have e1 : g q.2 = 0 := (hVU.subset ⟨hqV, h3.1⟩).1
  have e2 : g (Φ q) = 0 := (hVU.subset ⟨hqV', h3.2⟩).1
  have e3 : g p = 0 := (hVU.subset ⟨hpV, hpU⟩).1
  have e4 : 0 < |q.1| := abs_pos.2 hq
  rw [hB] at h1
  simp only [comp_apply, h0, hp, e1, e2, e3, sub_zero, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs] at h1 h2
  have h4 : ‖fderiv ℝ g p (S (q.2 - p))‖ ≤ k / 2 * ‖q.2 - p‖ := by
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) e4
    ring
  have h5 := (hkT (q.2 - p)).trans (max_le h2 h4)
  have h6 := norm_nonneg (q.2 - p)
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith) h6))

omit hp in
/-- Points at which the velocity is not tangent to the submanifold leave it. -/
theorem eventually_notMem (hV : IsSubmanifold d V) (hpV : p ∈ V)
    (hX : fderiv ℝ Φ (0, p) (1, 0) ∉ tangent V p) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), p), q.1 ≠ 0 → q.2 ∈ V → Φ q ∉ V := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨c, g, -, hg, hgs, U, hU, hpU, hVU⟩ := hV p hpV
  have htan := tangent_eq_ker hpV ⟨hg, hgs, U, hU, hpU, hVU⟩
  have hF := (hg.comp hΦ).contDiffAt.hasStrictFDerivAt (x := ((0 : ℝ), p)) (by simp)
  have hd : fderiv ℝ (g ∘ Φ) (0, p) (1, 0) ≠ 0 := fun h => hX (htan ▸ by
    have h2 := ((hg.differentiable (by simp) (Φ (0, p))).hasFDerivAt).comp (0, p)
      (hΦ.differentiable (by simp) (0, p)).hasFDerivAt
    rwa [h2.fderiv, h0] at h)
  have h1 : Tendsto (fun q : ℝ × E => (q, ((0 : ℝ), q.2))) (𝓝 ((0 : ℝ), p))
      (𝓝 (((0 : ℝ), p), ((0 : ℝ), p))) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h2 := h1.eventually (hF.isLittleO.def (half_pos (norm_pos_iff.2 hd)))
  have h3 : ∀ᶠ q in 𝓝 ((0 : ℝ), p), q.2 ∈ U ∧ Φ q ∈ U := by
    refine ((continuous_snd.tendsto ((0 : ℝ), p)).eventually (hU.mem_nhds hpU)).and
      ((hΦ.continuous.tendsto ((0 : ℝ), p)).eventually (hU.mem_nhds ?_))
    rwa [h0]
  filter_upwards [h2, h3] with q h2 h3 hq hqV hqV'
  have e1 : g q.2 = 0 := (hVU.subset ⟨hqV, h3.1⟩).1
  have e2 : g (Φ q) = 0 := (hVU.subset ⟨hqV', h3.2⟩).1
  have e3 : q - (0, q.2) = q.1 • ((1 : ℝ), (0 : E)) := by ext <;> simp
  rw [e3, map_smul] at h2
  simp only [comp_apply, h0, e1, e2, sub_zero, zero_sub, norm_neg, norm_smul] at h2
  have h4 : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp
  rw [h4, mul_one, mul_comm] at h2
  have h5 := le_of_mul_le_mul_right h2 (norm_pos_iff.2 hq)
  linarith [norm_pos_iff.2 hd]

omit hp in
/-- **Common points after a short time.** A closed submanifold meets its images, after a short time,
only in the fixed points, if the velocity is tangent to it only there. -/
theorem eventually_forall_mem {P : Set E} (hV : IsSubmanifold d V) (hVc : IsClosed V)
    (hX : ∀ y ∈ V, fderiv ℝ Φ (0, y) (1, 0) ∈ tangent V y → y ∈ P) (hP : ∀ y ∈ P, ∀ t, Φ (t, y) = y)
    (hS : ∀ y ∈ P, ∀ v ∈ tangent V y,
      fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) y v ∈ tangent V y → v = 0)
    {K : Set E} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, t ≠ 0 → y ∈ V → Φ (t, y) ∈ V → y ∈ P := by
  refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
  by_cases hy : y ∈ V
  · by_cases hyP : y ∈ P
    · filter_upwards [eventually_eq_of_mem hΦ h0 (hP y hyP) hV hy (hS y hyP)] with q h h1 h2 h3
      exact h h1 h2 h3 ▸ hyP
    · filter_upwards [eventually_notMem hΦ h0 hV hy fun h => hyP (hX y hy h)] with q h h1 h2 h3
      exact absurd h3 (h h1 h2)
  · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), y)).eventually
      (hVc.isOpen_compl.mem_nhds hy)] with q h h1 h2
    exact absurd h2 h

omit [FiniteDimensional ℂ E] in
/-- The derivatives at the fixed point, up to smaller terms. -/
theorem eventually_norm_fderiv_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, ‖fderiv ℝ (fun y => Φ (t, y)) p v - v -
      t • fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) p v‖ ≤ ε * |t| * ‖v‖ := by
  set S := fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) p
  filter_upwards [(eventually_norm_double_sub_le (hΦ.of_le
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) p hε).curry_nhds] with t ht v
  have hd : HasFDerivAt (fun y => Φ (t, y)) (fderiv ℝ (fun y => Φ (t, y)) p) p :=
    ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p).hasFDerivAt
  have h := ((hd.sub (hasFDerivAt_id p)).sub (S.hasFDerivAt.const_smul t)).le_of_lip'
    (C := ε * |t|) (by positivity) (ht.mono fun y hy => by
      refine le_trans (le_of_eq (congrArg _ ?_)) hy
      simp only [h0, hp, sub_self, sub_zero, map_sub, smul_sub, Pi.sub_apply, Pi.smul_apply, id]
      abel)
  exact ContinuousLinearMap.le_of_opNorm_le _ h v

/-- **The images are transverse** at the fixed point. -/
theorem eventually_eq_zero_of_mem (hV : IsSubmanifold d V) (hpV : p ∈ V)
    (hS : ∀ v ∈ tangent V p, fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) p v ∈ tangent V p →
      v = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → ∀ v ∈ tangent V p,
      fderiv ℝ (fun y => Φ (t, y)) p v ∈ tangent V p → v = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨c, g, -, hg, hgs, U, hU, hpU, hVU⟩ := hV p hpV
  have htan := tangent_eq_ker hpV ⟨hg, hgs, U, hU, hpU, hVU⟩
  set S := fderiv ℝ (fun y => fderiv ℝ Φ (0, y) (1, 0)) p
  let D := fderiv ℝ g p
  let T : E →L[ℝ] (Fin c → ℝ) × (Fin c → ℝ) := D.prod (D.comp S)
  have hT : Injective T := (injective_iff_map_eq_zero T).2 fun v hv =>
    hS v (htan ▸ congrArg Prod.fst hv) (htan ▸ congrArg Prod.snd hv)
  obtain ⟨k, hk, hkT⟩ := exists_pos_mul_norm_le hT
  filter_upwards [eventually_norm_fderiv_sub_le hΦ h0 hp
    (show 0 < k / (2 * (‖D‖ + 1)) by positivity)] with t h ht v hv hv'
  rw [htan] at hv hv'
  have h1 : D v = 0 := hv
  have h2 : D (fderiv ℝ (fun y => Φ (t, y)) p v) = 0 := hv'
  have h3 := (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h v) (norm_nonneg D))
  rw [map_sub, map_sub, h1, h2, map_smul, sub_zero, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs] at h3
  have h4 : ‖D (S v)‖ ≤ k / 2 * ‖v‖ := by
    refine le_of_mul_le_mul_left (h3.trans ?_) (abs_pos.2 ht)
    have h5 : ‖D‖ * (k / (2 * (‖D‖ + 1))) ≤ k / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg D]
    calc ‖D‖ * (k / (2 * (‖D‖ + 1)) * |t| * ‖v‖)
        = ‖D‖ * (k / (2 * (‖D‖ + 1))) * (|t| * ‖v‖) := by ring
      _ ≤ k / 2 * (|t| * ‖v‖) := by gcongr
      _ = |t| * (k / 2 * ‖v‖) := by ring
  have h5 : k * ‖v‖ ≤ max ‖D v‖ ‖D (S v)‖ := hkT v
  rw [h1, norm_zero, max_eq_right (norm_nonneg _)] at h5
  exact norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg v))

end Local

end SymplecticKhovanov
