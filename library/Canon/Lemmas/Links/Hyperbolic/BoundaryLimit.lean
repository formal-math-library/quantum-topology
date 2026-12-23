/-
Limits at the sphere at infinity of the upper half-space model of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Links.Hyperbolic.HalfSpace
import Canon.Published.Hyperbolic.SphereAtInfinity

/-!
# Limits at the sphere at infinity

A point of hyperbolic space that leaves every compact set comes close to the sphere at infinity.
The difference of its distances from two fixed points then converges, and the limit is read off
from the horospheres at the limit point. Since isometries preserve distances, this shows that each
isometry of hyperbolic space extends to the sphere at infinity.

## Main results

* `Published.Hyperbolic.tendsto_nhdsAtInfinity_coe`, `tendsto_nhdsAtInfinity_infty`: convergence to
  a point at infinity in coordinates.
* `Published.Hyperbolic.horoLevel p x`: the level of the horosphere at `p` through `x`.
* `Published.Hyperbolic.tendsto_cosh_div_cosh`, `tendsto_dist_sub_dist`: the limits of
  `cosh d(x, y) / cosh d(o, y)` and of `d(x, y) - d(o, y)` as `y` tends to a point at infinity.
* `Published.Hyperbolic.exists_tendsto_nhdsAtInfinity`: an isometry has a limit at each point at
  infinity, and `eq_of_tendsto_nhdsAtInfinity`: limits are unique.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

variable {n : ℕ} {ι : Type*} {l : Filter ι} {f : ι → HalfSpaceModel n}

/-- The neighbourhoods of a point at infinity in the one-point compactification. -/
theorem nhdsAtInfinity_eq (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    nhdsAtInfinity p = comap (fun x => ((x.1 : EuclideanSpace ℝ (Fin (n + 1))) :
      OnePoint (EuclideanSpace ℝ (Fin (n + 1))))) (𝓝 (p.map fun a => vector a 0)) :=
  (congrArg (comap Sum.inl) (nhds_induced _ _)).trans comap_comap

/-- Convergence to a point of the bounding plane in coordinates. -/
theorem tendsto_nhdsAtInfinity_coe {a : EuclideanSpace ℝ (Fin n)} :
    Tendsto f l (nhdsAtInfinity (a : OnePoint (EuclideanSpace ℝ (Fin n)))) ↔
      Tendsto (fun i => (f i).1) l (𝓝 (vector a 0)) := by
  rw [nhdsAtInfinity_eq, tendsto_comap_iff, OnePoint.map_some]
  exact (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff (f := fun i => (f i).1)).symm

/-- Convergence to the point `∞`: the Euclidean norm tends to infinity. -/
theorem tendsto_nhdsAtInfinity_infty :
    Tendsto f l (nhdsAtInfinity OnePoint.infty) ↔ Tendsto (fun i => ‖(f i).1‖) l atTop := by
  rw [nhdsAtInfinity_eq, tendsto_comap_iff, OnePoint.map_infty, tendsto_norm_atTop_iff_cobounded,
    Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty,
    tendsto_comap_iff]
  rfl

/-- The vector `(a, r)` depends continuously on its coordinates. -/
theorem continuous_vector : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => vector p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst

/-- The height of a point is at most its Euclidean norm. -/
theorem height_le_norm (x : HalfSpaceModel n) : x.height ≤ ‖x.1‖ :=
  (le_abs_self _).trans (PiLp.norm_apply_le x.1 (Fin.last n))

/-- Each point at infinity is a limit of points of hyperbolic space. -/
instance nhdsAtInfinity_neBot (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    (nhdsAtInfinity p).NeBot := by
  induction p using OnePoint.rec with
  | infty =>
    have h : Tendsto (fun k : ℕ =>
        point (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) (by positivity))
        atTop (nhdsAtInfinity OnePoint.infty) := by
      rw [tendsto_nhdsAtInfinity_infty]
      refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
      refine le_trans ?_ (height_le_norm _)
      rw [height_point]
      linarith
    exact h.neBot
  | coe a =>
    have h : Tendsto (fun k : ℕ => point a (1 / ((k : ℝ) + 1)) (by positivity))
        atTop (nhdsAtInfinity (a : OnePoint (EuclideanSpace ℝ (Fin n)))) := by
      rw [tendsto_nhdsAtInfinity_coe]
      exact (continuous_vector.tendsto (a, 0)).comp
        (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
    exact h.neBot

/-- A point of the upper half-space that tends to infinity leaves every compact set. -/
theorem nhdsAtInfinity_le_cocompact (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    nhdsAtInfinity p ≤ cocompact (HalfSpaceModel n) := by
  refine (hasBasis_cocompact.ge_iff).2 fun K hK => ?_
  have hc : Continuous fun x : HalfSpaceModel n =>
      ((x.1 : EuclideanSpace ℝ (Fin (n + 1))) : OnePoint (EuclideanSpace ℝ (Fin (n + 1)))) :=
    OnePoint.continuous_coe.comp continuous_subtype_val
  rw [nhdsAtInfinity_eq]
  refine mem_comap.2 ⟨_, (hK.image hc).isClosed.isOpen_compl.mem_nhds ?_, fun x hx hxK =>
    hx ⟨x, hxK, rfl⟩⟩
  rintro ⟨x, -, hx⟩
  induction p using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ hx
  | coe a =>
    have h := OnePoint.coe_injective hx
    exact x.2.ne' (by rw [h, vector_last])

/-- The distance from a point tends to infinity at the sphere at infinity. -/
theorem tendsto_dist_nhdsAtInfinity (x : HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) : Tendsto (dist x) (nhdsAtInfinity p) atTop :=
  (tendsto_dist_left_cocompact_atTop x).mono_left (nhdsAtInfinity_le_cocompact p)

/-- The level of the horosphere at the point `p` at infinity through the point `x`: the inverse of
the height of `x` for `p = ∞`, and `|x - a|² / xₙ` for a point `a` of the bounding plane. -/
def horoLevel (p : OnePoint (EuclideanSpace ℝ (Fin n))) (x : HalfSpaceModel n) : ℝ :=
  p.elim (x.height)⁻¹ fun a => ‖x.1 - vector a 0‖ ^ 2 / x.height

/-- The levels of the horospheres are positive. -/
theorem horoLevel_pos (p : OnePoint (EuclideanSpace ℝ (Fin n))) (x : HalfSpaceModel n) :
    0 < horoLevel p x := by
  have hx : 0 < x.height := x.2
  induction p using OnePoint.rec with
  | infty => exact inv_pos.2 hx
  | coe a => exact div_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (ne_vector_zero x a))) 2) hx

/-- The hyperbolic cosine of the distance of two points as a quotient. -/
theorem cosh_dist_eq_div (x y : HalfSpaceModel n) :
    Real.cosh (dist x y) =
      (‖x.1 - y.1‖ ^ 2 + 2 * x.height * y.height) / x.height / (2 * y.height) := by
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  rw [HalfSpaceModel.cosh_dist]
  field_simp
  ring

/-- At infinity the sum `|z - y|² + 2 zₙ yₙ` grows like `|y|²`. -/
theorem tendsto_norm_sub_sq_div_norm_sq (z : HalfSpaceModel n) :
    Tendsto (fun y : HalfSpaceModel n => (‖z.1 - y.1‖ ^ 2 + 2 * z.height * y.height) / ‖y.1‖ ^ 2)
      (nhdsAtInfinity OnePoint.infty) (𝓝 1) := by
  have hn : Tendsto (fun y : HalfSpaceModel n => ‖y.1‖) (nhdsAtInfinity OnePoint.infty) atTop :=
    tendsto_nhdsAtInfinity_infty.1 tendsto_id
  have hi : Tendsto (fun y : HalfSpaceModel n => ‖y.1‖⁻¹) (nhdsAtInfinity OnePoint.infty) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hz : 0 < z.height := z.2
  have hb : Tendsto (fun y : HalfSpaceModel n =>
      ‖z.1‖ ^ 2 * ‖y.1‖⁻¹ ^ 2 + (2 * ‖z.1‖ + 2 * z.height) * ‖y.1‖⁻¹)
      (nhdsAtInfinity OnePoint.infty) (𝓝 0) := by
    simpa using (hi.pow 2).const_mul (‖z.1‖ ^ 2) |>.add (hi.const_mul (2 * ‖z.1‖ + 2 * z.height))
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hb)
  have hy : 0 < y.height := y.2
  have hy' : y.height ≤ ‖y.1‖ := height_le_norm y
  have hy0 : 0 < ‖y.1‖ := hy.trans_le hy'
  have hin : |inner ℝ z.1 y.1| ≤ ‖z.1‖ * ‖y.1‖ := abs_real_inner_le_norm _ _
  have hk : (‖z.1 - y.1‖ ^ 2 + 2 * z.height * y.height) / ‖y.1‖ ^ 2 - 1 =
      (‖z.1‖ ^ 2 - 2 * inner ℝ z.1 y.1 + 2 * z.height * y.height) / ‖y.1‖ ^ 2 := by
    rw [norm_sub_sq_real]
    field_simp
    ring
  rw [hk, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hy0 2), div_le_iff₀ (pow_pos hy0 2)]
  have hr : (‖z.1‖ ^ 2 * ‖y.1‖⁻¹ ^ 2 + (2 * ‖z.1‖ + 2 * z.height) * ‖y.1‖⁻¹) * ‖y.1‖ ^ 2 =
      ‖z.1‖ ^ 2 + 2 * (‖z.1‖ * ‖y.1‖) + 2 * z.height * ‖y.1‖ := by
    field_simp
    ring
  rw [hr, abs_le]
  have h1 := abs_le.1 hin
  have h2 : z.height * y.height ≤ z.height * ‖y.1‖ := mul_le_mul_of_nonneg_left hy' hz.le
  have h3 : 0 ≤ z.height * y.height := (mul_pos hz hy).le
  constructor <;> nlinarith [sq_nonneg ‖z.1‖]

/-- The quotient of the hyperbolic cosines of the distances of `x` and `o` from a point `y` that
tends to the point `p` at infinity. -/
theorem tendsto_cosh_div_cosh (p : OnePoint (EuclideanSpace ℝ (Fin n))) (x o : HalfSpaceModel n) :
    Tendsto (fun y => Real.cosh (dist x y) / Real.cosh (dist o y)) (nhdsAtInfinity p)
      (𝓝 (horoLevel p x / horoLevel p o)) := by
  have hx : 0 < x.height := x.2
  have ho : 0 < o.height := o.2
  have heq : ∀ y : HalfSpaceModel n, Real.cosh (dist x y) / Real.cosh (dist o y) =
      ((‖x.1 - y.1‖ ^ 2 + 2 * x.height * y.height) / x.height) /
        ((‖o.1 - y.1‖ ^ 2 + 2 * o.height * y.height) / o.height) := fun y => by
    have hy : 0 < y.height := y.2
    rw [cosh_dist_eq_div, cosh_dist_eq_div, div_div_div_cancel_right₀ (by positivity)]
  simp_rw [heq]
  induction p using OnePoint.rec with
  | infty =>
    refine (((tendsto_norm_sub_sq_div_norm_sq x).div_const x.height).div
      ((tendsto_norm_sub_sq_div_norm_sq o).div_const o.height)
        (by positivity)).congr' ?_ |>.trans ?_
    · refine Eventually.of_forall fun y => ?_
      have hy0 : 0 < ‖y.1‖ := lt_of_lt_of_le y.2 (height_le_norm y)
      simp only [Pi.div_apply]
      field_simp
    · simp [horoLevel]
  | coe a =>
    have hid := tendsto_nhdsAtInfinity_coe.1
      (tendsto_id (x := nhdsAtInfinity (a : OnePoint (EuclideanSpace ℝ (Fin n)))))
    have key : ∀ z : HalfSpaceModel n, Tendsto
        (fun y : HalfSpaceModel n => (‖z.1 - y.1‖ ^ 2 + 2 * z.height * y.height) / z.height)
        (nhdsAtInfinity (a : OnePoint (EuclideanSpace ℝ (Fin n)))) (𝓝 (horoLevel a z)) := by
      intro z
      have hc : Continuous fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
          (‖z.1 - v‖ ^ 2 + 2 * z.height * v (Fin.last n)) / z.height := by
        have := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous
        fun_prop
      have h := (hc.tendsto (vector a 0)).comp hid
      rw [vector_last, mul_zero, add_zero] at h
      exact h
    exact (key x).div (key o) (horoLevel_pos _ _).ne'

/-- The difference of the distances of `x` and `o` from a point that tends to `p`. -/
theorem tendsto_dist_sub_dist (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) :
    Tendsto (fun y => dist x y - dist o y) (nhdsAtInfinity p)
      (𝓝 (Real.log (horoLevel p x / horoLevel p o))) := by
  have h1 : ∀ z : HalfSpaceModel n,
      Tendsto (fun y => 1 + Real.exp (-(2 * dist z y))) (nhdsAtInfinity p) (𝓝 (1 + 0)) := fun z =>
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_dist_nhdsAtInfinity z p).const_mul_atTop two_pos)))
  have h2 : Tendsto (fun y => Real.cosh (dist x y) / Real.cosh (dist o y) *
      ((1 + Real.exp (-(2 * dist o y))) / (1 + Real.exp (-(2 * dist x y))))) (nhdsAtInfinity p)
      (𝓝 (horoLevel p x / horoLevel p o)) := by
    simpa using (tendsto_cosh_div_cosh p x o).mul ((h1 o).div (h1 x) (by norm_num))
  refine (h2.log (div_pos (horoLevel_pos p x) (horoLevel_pos p o)).ne').congr fun y => ?_
  rw [← Real.log_exp (dist x y - dist o y)]
  congr 1
  have h3 : ∀ t : ℝ, Real.cosh t = Real.exp t * (1 + Real.exp (-(2 * t))) / 2 := fun t => by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  rw [h3, h3, Real.exp_sub]
  field_simp

/-- The level at `∞` in coordinates. -/
theorem horoLevel_infty_point (b : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    horoLevel OnePoint.infty (point b r hr) = r⁻¹ := by
  simp [horoLevel, height_point]

/-- The level at a point of the bounding plane in coordinates. -/
theorem horoLevel_coe_point (a b : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    horoLevel a (point b r hr) = (‖b - a‖ ^ 2 + r ^ 2) / r := by
  have h : ‖vector b r - vector a 0‖ ^ 2 = ‖b - a‖ ^ 2 + r ^ 2 := by
    rw [norm_vector_sub_sq, sub_zero]
  change ‖vector b r - vector a 0‖ ^ 2 / (point b r hr).height = _
  rw [h, height_point]

/-- The levels at two points at infinity are proportional only if the points are equal. -/
theorem eq_of_horoLevel_eq_mul {p q : OnePoint (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (h : ∀ x, horoLevel p x = c * horoLevel q x) : p = q := by
  have key : ∀ (a : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      ¬ ∀ x : HalfSpaceModel n, horoLevel OnePoint.infty x = c * horoLevel (a : OnePoint _) x :=
    fun a c h => by
    have h1 := h (point a 1 one_pos)
    have h2 := h (point a 2 two_pos)
    rw [horoLevel_infty_point, horoLevel_coe_point, sub_self, norm_zero] at h1 h2
    norm_num at h1 h2
    linarith
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe a => exact (key a c h).elim
  | coe a =>
    induction q using OnePoint.rec with
    | infty =>
      have hc : c ≠ 0 := by
        rintro rfl
        have := horoLevel_pos a (point a 1 one_pos)
        rw [h, zero_mul] at this
        exact lt_irrefl _ this
      exact (key a c⁻¹ fun x => by rw [h, inv_mul_cancel_left₀ hc]).elim
    | coe b =>
      have h1 := h (point a 1 one_pos)
      have h2 := h (point a 2 two_pos)
      rw [horoLevel_coe_point, horoLevel_coe_point, sub_self, norm_zero] at h1 h2
      norm_num at h1 h2
      have h3 : ‖a - b‖ ^ 2 * c = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))]
      · rw [h4, zero_mul] at h1
        exact absurd h1 one_ne_zero

/-- At a point of the upper half-space the levels at two points at infinity are not both small. -/
theorem exists_le_horoLevel_mul {p q : OnePoint (EuclideanSpace ℝ (Fin n))} (h : p ≠ q) :
    ∃ c, 0 < c ∧ ∀ x, c ≤ horoLevel p x * horoLevel q x := by
  have hle : ∀ (a : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n),
      x.height ≤ ‖x.1 - vector a 0‖ := fun a x => by
    have h := PiLp.norm_apply_le (x.1 - vector a 0) (Fin.last n)
    rw [PiLp.sub_apply, vector_last, sub_zero] at h
    exact (le_abs_self _).trans h
  have key : ∀ (a : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n),
      1 ≤ horoLevel OnePoint.infty x * horoLevel a x := fun a x => by
    have hx : 0 < x.height := x.2
    change 1 ≤ x.height⁻¹ * (‖x.1 - vector a 0‖ ^ 2 / x.height)
    rw [inv_mul_eq_div, div_div, one_le_div (mul_pos hx hx), ← sq]
    exact pow_le_pow_left₀ hx.le (hle a x) 2
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact (h rfl).elim
    | coe a => exact ⟨1, one_pos, key a⟩
  | coe a =>
    induction q using OnePoint.rec with
    | infty => exact ⟨1, one_pos, fun x => (key a x).trans_eq (mul_comm _ _)⟩
    | coe b =>
      have hd : 0 < ‖vector a 0 - vector b 0‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h' => h (by
        congr 1
        ext i
        rw [← vector_castSucc a 0 i, h', vector_castSucc]))
      refine ⟨(‖vector a 0 - vector b 0‖ / 2) ^ 2, by positivity, fun x => ?_⟩
      have hx : 0 < x.height := x.2
      change _ ≤ ‖x.1 - vector a 0‖ ^ 2 / x.height * (‖x.1 - vector b 0‖ ^ 2 / x.height)
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hx hx), ← sq x.height, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 := hle a x
      have h2 := hle b x
      have h3 : ‖vector a 0 - vector b 0‖ ≤ ‖x.1 - vector a 0‖ + ‖x.1 - vector b 0‖ := by
        rw [← norm_neg (x.1 - vector a 0), neg_sub]
        simpa using norm_add_le (vector a 0 - x.1) (x.1 - vector b 0)
      rcases le_total ‖x.1 - vector a 0‖ ‖x.1 - vector b 0‖ with h4 | h4
      · rw [mul_comm ‖x.1 - vector a 0‖]
        exact mul_le_mul (by linarith) h1 hx.le (norm_nonneg _)
      · exact mul_le_mul (by linarith) h2 hx.le (norm_nonneg _)

/-- An ultrafilter on the upper half-space that leaves every compact set tends to a point at
infinity. -/
theorem exists_le_nhdsAtInfinity (U : Ultrafilter (HalfSpaceModel n))
    (hU : (U : Filter (HalfSpaceModel n)) ≤ cocompact (HalfSpaceModel n)) :
    ∃ p, (U : Filter (HalfSpaceModel n)) ≤ nhdsAtInfinity p := by
  let e : HalfSpaceModel n → OnePoint (EuclideanSpace ℝ (Fin (n + 1))) := fun x => ↑x.1
  have he : IsOpenEmbedding e :=
    OnePoint.isOpenEmbedding_coe.comp HalfSpaceModel.isOpenEmbedding_val
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map e) (by simp)
  have hz' : Tendsto e U (𝓝 z) := hz
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨OnePoint.infty, tendsto_id'.1 ?_⟩
    rw [nhdsAtInfinity_eq]
    exact tendsto_comap_iff.2 hz'
  | coe v =>
    have hv : Tendsto (fun x : HalfSpaceModel n => x.1) U (𝓝 v) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff
        (f := fun x : HalfSpaceModel n => x.1)).2 hz'
    have h0 : 0 ≤ v (Fin.last n) :=
      ge_of_tendsto (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous.tendsto v).comp hv)
        (Eventually.of_forall fun x => x.2.le)
    rcases h0.lt_or_eq with h | h
    · have hw : Tendsto id (U : Filter (HalfSpaceModel n)) (𝓝 ⟨v, h⟩) :=
        (he.isInducing.tendsto_nhds_iff (f := id)).2 hz'
      exact (U.neBot.ne (disjoint_self.1
        ((disjoint_nhds_cocompact _).mono (tendsto_id'.1 hw) hU))).elim
    · refine ⟨((WithLp.toLp 2 fun i : Fin n => v i.castSucc : EuclideanSpace ℝ (Fin n)) :
        OnePoint (EuclideanSpace ℝ (Fin n))), tendsto_id'.1 (tendsto_nhdsAtInfinity_coe.2 ?_)⟩
      have h2 : vector (WithLp.toLp 2 fun i : Fin n => v i.castSucc) 0 = v := by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [vector_last, h]
        · rw [vector_castSucc]
      rw [h2]
      exact hv

/-- The levels of the horospheres at the image of a point at infinity: if the isometry `g` tends
to `q` as its argument tends to `p` along an ultrafilter, the level at `q` is proportional to the
level at `p` of the inverse image. -/
theorem exists_horoLevel_eq_mul (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    {p q : OnePoint (EuclideanSpace ℝ (Fin n))} {F : Filter (HalfSpaceModel n)} [F.NeBot]
    (hp : F ≤ nhdsAtInfinity p) (hq : Tendsto g F (nhdsAtInfinity q)) (x o : HalfSpaceModel n) :
    horoLevel q x / horoLevel q o = horoLevel p (g.symm x) / horoLevel p (g.symm o) := by
  refine tendsto_nhds_unique ((tendsto_cosh_div_cosh q x o).comp hq)
    (((tendsto_cosh_div_cosh p (g.symm x) (g.symm o)).mono_left hp).congr fun y => ?_)
  have h : ∀ z, dist (g.symm z) y = dist z (g y) := fun z => by
    rw [← g.dist_eq, g.apply_symm_apply]
  rw [Function.comp_apply, h, h]

/-- Every isometry of the upper half-space has a limit at each point at infinity. -/
theorem exists_tendsto_nhdsAtInfinity (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ∃ q, Tendsto g (nhdsAtInfinity p) (nhdsAtInfinity q) := by
  have key : ∀ U : Ultrafilter (HalfSpaceModel n),
      (U : Filter (HalfSpaceModel n)) ≤ nhdsAtInfinity p →
        ∃ q, Tendsto g U (nhdsAtInfinity q) := fun U hU => by
    refine exists_le_nhdsAtInfinity (U.map g) ?_
    exact (g.toHomeomorph.isClosedEmbedding.tendsto_cocompact).comp
      (tendsto_id'.2 (hU.trans (nhdsAtInfinity_le_cocompact p)))
  obtain ⟨q, hq⟩ := key (Ultrafilter.of (nhdsAtInfinity p)) (Ultrafilter.of_le _)
  refine ⟨q, (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩
  obtain ⟨q', hq'⟩ := key U hU
  have h : q' = q := by
    let o : HalfSpaceModel n := point 0 1 one_pos
    refine eq_of_horoLevel_eq_mul (c := horoLevel q' o / horoLevel q o) fun x => ?_
    have h1 := exists_horoLevel_eq_mul g hU hq' x o
    rw [← exists_horoLevel_eq_mul g (Ultrafilter.of_le _) hq x o] at h1
    have h2 := (horoLevel_pos q o).ne'
    have h3 := (horoLevel_pos q' o).ne'
    field_simp at h1 ⊢
    linarith
  rw [← h]
  exact hq'

/-- Two points at infinity with a common limit are equal. -/
theorem eq_of_tendsto_nhdsAtInfinity {p q : OnePoint (EuclideanSpace ℝ (Fin n))} [l.NeBot]
    (hp : Tendsto f l (nhdsAtInfinity p)) (hq : Tendsto f l (nhdsAtInfinity q)) : p = q := by
  have hinj : Function.Injective fun a : EuclideanSpace ℝ (Fin n) => vector a 0 := fun a b h => by
    ext i
    rw [← vector_castSucc a 0 i, show vector a 0 = vector b 0 from h, vector_castSucc]
  rw [nhdsAtInfinity_eq, tendsto_comap_iff] at hp hq
  have h := tendsto_nhds_unique hp hq
  exact Option.map_injective hinj h

end Published.Hyperbolic

end
