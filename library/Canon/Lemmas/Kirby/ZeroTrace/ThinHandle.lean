/-
A handle with a smooth chart in the rounded trace of a tube.
-/
import Canon.Lemmas.Kirby.DualHandles.Gluing
import Canon.Lemmas.Kirby.DualHandles.Handle
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# The thin handle of the rounded trace

Where `‖a‖ < 9/10` the rounded region of the handle coordinates `(a, b)` is `‖b‖ ≤ 1`.  There the
rounded trace is a copy of the part `r < 3/5` of the unit ball of `ℂ²`, `r` being the norm of the
first coordinate `z`: the point `(z, w)` goes to `(3/2 z, w / √(1 - ‖z‖²))`.

## Main definitions

* `Kirby.thinCoord`: this map.
* `Kirby.thinHandle T i`: the map to the rounded trace.

## Main results

* `Kirby.isLocalDiffeomorphWithinAt_thinHandle`, `Kirby.map_thinHandle`: it is a chart of the
  rounded trace.
* `Kirby.thinHandle_inj`, `Kirby.exists_thinHandle_eq`: it is a bijection to `‖a‖ < 9/10`.
* `Kirby.exists_thinHandle_handlePoint_iff`: the thin handle in handle coordinates.
* `Kirby.thinCoord_lowPoint`: the attaching region.
-/

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

open HandleRounding DualHandles

/-- The handle coordinates of a point of the unit ball of `ℂ²`. -/
def thinCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  ((3 / 2 : ℝ) • zPart x, (√(1 - ‖zPart x‖ ^ 2))⁻¹ • wPart x)

/-- The point of the unit ball with the given handle coordinates. -/
def thinPoint (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  toR4 ((2 / 3 : ℝ) • q.1, √(1 - ‖(2 / 3 : ℝ) • q.1‖ ^ 2) • q.2)

variable {x : EuclideanSpace ℝ (Fin 4)}

/-- The norm of the first handle coordinate. -/
theorem norm_thinCoord_fst (x : EuclideanSpace ℝ (Fin 4)) :
    ‖(thinCoord x).1‖ = 3 / 2 * ‖zPart x‖ := by
  rw [thinCoord, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- The factor under the root is positive. -/
theorem one_sub_norm_zPart_sq_pos (hx : ‖zPart x‖ < 1) : 0 < 1 - ‖zPart x‖ ^ 2 := by
  nlinarith [norm_nonneg (zPart x)]

/-- The squared norm of the second handle coordinate. -/
theorem norm_thinCoord_snd (hx : ‖zPart x‖ < 1) :
    ‖(thinCoord x).2‖ ^ 2 = ‖wPart x‖ ^ 2 / (1 - ‖zPart x‖ ^ 2) := by
  have h := one_sub_norm_zPart_sq_pos hx
  rw [thinCoord, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt h.le, div_eq_inv_mul]

/-- The closed ball is the part where the second handle coordinate has norm at most one. -/
theorem norm_thinCoord_snd_le_one_iff (hx : ‖zPart x‖ < 1) :
    ‖(thinCoord x).2‖ ≤ 1 ↔ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_thinCoord_snd hx,
    div_le_one (one_sub_norm_zPart_sq_pos hx), mem_closedBall_zero_iff,
    ← sq_le_one_iff₀ (norm_nonneg x), norm_sq_eq]
  constructor <;> intro h <;> linarith

/-- The part `‖a‖ < 9/10` of the rounded region comes from the closed ball. -/
theorem thinCoord_mem_region_iff (hx : ‖zPart x‖ < 3 / 5) :
    thinCoord x ∈ region ↔ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖(thinCoord x).1‖ < 9 / 10 := by rw [norm_thinCoord_fst]; linarith
  rw [mem_region_iff_of_push_eq_zero (push_eq_zero (Or.inl h.le)),
    ← norm_thinCoord_snd_le_one_iff (by linarith)]
  exact ⟨fun h' => h'.2.resolve_left (by linarith), fun h' => ⟨by linarith, Or.inr h'⟩⟩

/-- The handle coordinates determine the point. -/
theorem thinPoint_thinCoord (hx : ‖zPart x‖ < 1) : thinPoint (thinCoord x) = x := by
  have h := (Real.sqrt_pos.2 (one_sub_norm_zPart_sq_pos hx)).ne'
  have h1 : (2 / 3 : ℝ) • (thinCoord x).1 = zPart x := by
    rw [thinCoord, smul_smul]
    norm_num
  rw [thinPoint, h1, thinCoord, smul_smul, mul_inv_cancel₀ h, one_smul, toR4_parts]

/-- A point is determined by its handle coordinates. -/
theorem thinCoord_thinPoint {q : ℂ × ℂ} (hq : ‖q.1‖ < 3 / 2) : thinCoord (thinPoint q) = q := by
  have hz : ‖(2 / 3 : ℝ) • q.1‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h : √(1 - ‖(2 / 3 : ℝ) • q.1‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [norm_nonneg ((2 / 3 : ℝ) • q.1)])).ne'
  have h1 : zPart (thinPoint q) = (2 / 3 : ℝ) • q.1 := zPart_toR4 _
  have h2 : wPart (thinPoint q) = √(1 - ‖(2 / 3 : ℝ) • q.1‖ ^ 2) • q.2 := wPart_toR4 _
  refine Prod.ext ?_ ?_
  · show (3 / 2 : ℝ) • zPart (thinPoint q) = q.1
    rw [h1, smul_smul]
    norm_num
  · show (√(1 - ‖zPart (thinPoint q)‖ ^ 2))⁻¹ • wPart (thinPoint q) = q.2
    rw [h1, h2, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The handle coordinates are smooth. -/
theorem contDiffAt_thinCoord (hx : ‖zPart x‖ < 1) : ContDiffAt ℝ ∞ thinCoord x := by
  have h := one_sub_norm_zPart_sq_pos hx
  have hz := contDiff_zPart.contDiffAt (x := x)
  exact (hz.const_smul (3 / 2 : ℝ)).prodMk ((((contDiffAt_const.sub (hz.norm_sq ℝ)).sqrt h.ne').inv
    (Real.sqrt_pos.2 h).ne').smul contDiff_wPart.contDiffAt)

/-- The point of the ball depends smoothly on its handle coordinates. -/
theorem contDiffAt_thinPoint {q : ℂ × ℂ} (hq : ‖q.1‖ < 3 / 2) : ContDiffAt ℝ ∞ thinPoint q := by
  have hz : ‖(2 / 3 : ℝ) • q.1‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (2 / 3 : ℝ) • q.1) q :=
    contDiffAt_fst.const_smul (2 / 3 : ℝ)
  exact toR4.contDiff.contDiffAt.comp q (h1.prodMk (((contDiffAt_const.sub (h1.norm_sq ℝ)).sqrt
    (by nlinarith [norm_nonneg ((2 / 3 : ℝ) • q.1)])).smul contDiffAt_snd))

/-- The differential of the handle coordinates is bijective. -/
theorem bijective_fderiv_thinCoord (hx : ‖zPart x‖ < 1) :
    Bijective (fderiv ℝ thinCoord x) := by
  have h3 : ‖(thinCoord x).1‖ < 3 / 2 := by rw [norm_thinCoord_fst]; linarith
  have hid := (((contDiffAt_thinPoint h3).differentiableAt (by simp)).hasFDerivAt.comp x
    ((contDiffAt_thinCoord hx).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := id) (by
        filter_upwards [(isOpen_lt contDiff_zPart.continuous.norm continuous_const).mem_nhds hx]
          with y hy using (thinPoint_thinCoord hy).symm)
  have hinj : Injective (fderiv ℝ thinCoord x) := fun v w e => by
    have h := DFunLike.congr_fun (hid.unique (hasFDerivAt_id x))
    have hv := h v
    have hw := h w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [← hv, ← hw, e]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ thinCoord x).toLinearMap) (by
      rw [finrank_euclideanSpace_fin, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

variable {n : ℕ} [NeZero n] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K)

/-- The chart of the rounded trace near the thin handle. -/
def thinHandle (i : Fin n) (x : EuclideanSpace ℝ (Fin 4)) : (roundedGluing T).Space :=
  (roundedGluing T).inl (i, toRegion (thinCoord x))

/-- Near a point of the near part the points of the closed ball lie in the near part. -/
theorem eventually_mem_nearPiece (hx : x ∈ nearPiece) :
    ∀ᶠ y in 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] x, y ∈ nearPiece :=
  inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_near.mem_nhds hx.2))

/-- On the near part the chart is given by the handle coordinates. -/
theorem val_toRegion_thinCoord (hx : x ∈ nearPiece) :
    (toRegion (thinCoord x) : ℂ × ℂ) = thinCoord x :=
  val_toRegion ((thinCoord_mem_region_iff hx.2).2 hx.1)

/-- The chart of the thin handle is a local diffeomorphism. -/
theorem isLocalDiffeomorphWithinAt_thinHandle (i : Fin n) (hx : x ∈ nearPiece) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (thinHandle T i) (closedBall 0 1) x := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) x hx.1
  have h1 : ‖zPart x‖ < 1 := lt_trans hx.2 (by norm_num)
  exact isLocalDiffeomorphWithinAt_of_factor exists_domainChart finrank_euclideanSpace_fin
    (isLocalDiffeomorphAt_inl_roundedGluing T i) (G := fun x => toRegion (thinCoord x))
    (F := thinCoord) hud (Eventually.of_forall fun _ => rfl) rfl
    ((eventually_mem_nearPiece hx).mono fun y hy => val_toRegion_thinCoord hy)
    (val_toRegion_thinCoord hx) (contDiffAt_thinCoord h1) (bijective_fderiv_thinCoord h1).1

/-- The chart of the thin handle carries neighbourhoods in the closed ball onto neighbourhoods. -/
theorem map_thinHandle (i : Fin n) (hx : x ∈ nearPiece) :
    map (thinHandle T i) (𝓝[closedBall 0 1] x) = 𝓝 (thinHandle T i x) := by
  have h1 : ‖zPart x‖ < 1 := lt_trans hx.2 (by norm_num)
  have hS : (fderiv ℝ thinCoord x).range = ⊤ :=
    LinearMap.range_eq_top.2 (bijective_fderiv_thinCoord h1).2
  have hm : map thinCoord (𝓝 x) = 𝓝 (thinCoord x) :=
    ((contDiffAt_thinCoord h1).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hS
  have hset : 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] x = 𝓝[thinCoord ⁻¹' region] x := by
    refine nhdsWithin_eq_iff_eventuallyEq.2 ?_
    filter_upwards [isOpen_near.mem_nhds hx.2] with y hy
      using propext (thinCoord_mem_region_iff hy).symm
  have hr : map (fun x => toRegion (thinCoord x)) (𝓝[closedBall 0 1] x) =
      𝓝 (toRegion (thinCoord x)) := by
    refine map_injective Subtype.val_injective ?_
    rw [Filter.map_map, map_nhds_subtype_val, val_toRegion_thinCoord hx]
    refine (map_congr ((eventually_mem_nearPiece hx).mono fun y hy =>
      val_toRegion_thinCoord hy)).trans ?_
    rw [hset, nhdsWithin, map_inf_principal_preimage, hm, nhdsWithin]
  have he := ((roundedGluing T).isOpenEmbedding_inl.comp
    (Manifold.isOpenEmbedding_copy i)).map_nhds_eq (toRegion (thinCoord x))
  rw [← hr, Filter.map_map] at he
  exact he

/-- The charts of the thin handles are jointly injective. -/
theorem thinHandle_inj {i j : Fin n} {y : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearPiece)
    (hy : y ∈ nearPiece) (e : thinHandle T i x = thinHandle T j y) : i = j ∧ x = y := by
  have h1 := (roundedGluing T).inl_injective e
  have h2 := congrArg (fun x : Fin n × region => (x.2 : ℂ × ℂ)) h1
  simp only [val_toRegion_thinCoord hx, val_toRegion_thinCoord hy] at h2
  refine ⟨congrArg Prod.fst h1, ?_⟩
  rw [← thinPoint_thinCoord (lt_trans hx.2 (by norm_num)), h2,
    thinPoint_thinCoord (lt_trans hy.2 (by norm_num))]

/-- The charts of the thin handles cover the part `‖a‖ < 9/10` of the rounded region. -/
theorem exists_thinHandle_eq (i : Fin n) {q : region} (hq : ‖(q : ℂ × ℂ).1‖ < 9 / 10) :
    ∃ x ∈ nearPiece, thinCoord x = q ∧ thinHandle T i x = (roundedGluing T).inl (i, q) := by
  have h1 : thinCoord (thinPoint q) = q := thinCoord_thinPoint (by linarith)
  have h2 : ‖zPart (thinPoint q)‖ < 3 / 5 := by
    have := norm_thinCoord_fst (thinPoint q)
    rw [h1] at this
    linarith
  have h3 : thinPoint q ∈ nearPiece :=
    ⟨(thinCoord_mem_region_iff h2).1 (by rw [h1]; exact q.2), h2⟩
  refine ⟨_, h3, h1, congrArg (fun r => (roundedGluing T).inl (i, r)) (Subtype.ext ?_)⟩
  rw [val_toRegion_thinCoord h3, h1]

/-- **The thin handle in handle coordinates.**  A point `(a, b)` of the rounded region lies in the
thin handle if and only if `‖a‖ ≤ 3/4` and it is outside the interior of the ring. -/
theorem exists_thinHandle_handlePoint_iff (i : Fin n) {q : region} :
    (∃ p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        thinHandle T i (handlePoint p) = (roundedGluing T).inl (i, q)) ↔
      ‖(q : ℂ × ℂ).1‖ ≤ 3 / 4 ∧
        1 - bump (2 / 3 * ‖(q : ℂ × ℂ).1‖) ≤ ‖(q : ℂ × ℂ).2‖ ^ 2 := by
  have key {x} (hx : x ∈ nearPiece) (hq : thinCoord x = q) :
      x ∈ handlePoint '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ↔
        ‖(q : ℂ × ℂ).1‖ ≤ 3 / 4 ∧
          1 - bump (2 / 3 * ‖(q : ℂ × ℂ).1‖) ≤ ‖(q : ℂ × ℂ).2‖ ^ 2 := by
    have h1 : ‖zPart x‖ < 1 := lt_trans hx.2 (by norm_num)
    have h2 : 2 / 3 * ‖(thinCoord x).1‖ = ‖zPart x‖ := by rw [norm_thinCoord_fst]; ring
    rw [← hq, h2, norm_thinCoord_snd h1, norm_thinCoord_fst, image_handlePoint, mem_ofPred_eq,
      mem_interior_ring_iff, not_lt, cap, le_div_iff₀' (one_sub_norm_zPart_sq_pos h1)]
    exact ⟨fun h => ⟨by linarith [h.2.1], h.2.2⟩,
      fun h => ⟨mem_closedBall_zero_iff.1 hx.1, by linarith [h.1], h.2⟩⟩
  constructor
  · rintro ⟨p, hp, e⟩
    have hx : handlePoint p ∈ nearPiece :=
      ⟨mem_closedBall_zero_iff.2 (norm_handlePoint_le (mem_closedBall_zero_iff.1 hp.1)
        (mem_closedBall_zero_iff.1 hp.2)), lt_of_le_of_lt (norm_zPart_handlePoint_le
          (mem_closedBall_zero_iff.1 hp.1) (mem_closedBall_zero_iff.1 hp.2)) (by norm_num)⟩
    refine (key hx ?_).1 ⟨p, hp, rfl⟩
    rw [← val_toRegion_thinCoord hx]
    exact congrArg (fun x : Fin n × region => (x.2 : ℂ × ℂ)) ((roundedGluing T).inl_injective e)
  · intro h
    obtain ⟨x, hx, hq, e⟩ := exists_thinHandle_eq T i (q := q) (by linarith [h.1])
    obtain ⟨p, hp, rfl⟩ := (key hx hq).2 h
    exact ⟨p, hp, e⟩

omit [NeZero n] in
/-- The attaching region of the thin handle in handle coordinates. -/
theorem thinCoord_lowPoint {q : ℂ × ℂ} (h : ‖q.1‖ = 1) :
    thinCoord (lowPoint q) =
      ((3 / 2 * lowRad (‖q.2‖ ^ 2)) • q.1, √(lowSlope (‖q.2‖ ^ 2)) • q.2) := by
  have h0 := lowRad_mem (sq_nonneg ‖q.2‖)
  have h1 : 0 < 1 - lowRad (‖q.2‖ ^ 2) ^ 2 := by nlinarith [h0.1, h0.2]
  rw [thinCoord, norm_zPart_lowPoint h, lowPoint, zPart_toR4, wPart_toR4, smul_smul, smul_smul,
    Real.sqrt_mul h1.le, inv_mul_cancel_left₀ (Real.sqrt_pos.2 h1).ne']

end Kirby

end
