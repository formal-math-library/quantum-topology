/-
Isometries of the upper half-space model of hyperbolic space in every dimension.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Isometries of the upper half-space model

For the hyperbolic distance of the upper half-space `Uⁿ⁺¹` this file gives the translations
parallel to the boundary hyperplane and the dilations `x ↦ c x` as isometries, shows that an
isometry is determined by its restriction to a nonempty open set, and gives a homeomorphism of
the upper half-space that agrees with no isometry near any point.

## Main definitions and results

* `Hyperbolic.HalfSpaceModel.cosh_dist`: `cosh d(x, y) = 1 + |x - y|² / (2 xₙ yₙ)`.
* `Hyperbolic.HalfSpaceModel.instContractibleSpace`: the upper half-space is contractible.
* `Hyperbolic.HalfSpaceModel.translation`, `Hyperbolic.HalfSpaceModel.dilation`: the
  translations and the dilations as isometries.
* `Hyperbolic.HalfSpaceModel.eq_of_eqOn_of_isOpen`: two isometries that agree on a nonempty open
  set are equal.
* `Hyperbolic.HalfSpaceModel.heightScale`: the homeomorphism `x ↦ xₙ x`, and
  `Hyperbolic.HalfSpaceModel.not_eventually_heightScale_eq`: near no point is it an isometry.
-/

open Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The hyperbolic distance of the upper half-space in closed form. -/
theorem dist_eq (x y : HalfSpaceModel n) :
    dist x y = 2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.height * y.height))) :=
  rfl

/-- The hyperbolic cosine of the distance: `cosh d(x, y) = 1 + |x - y|² / (2 xₙ yₙ)`. -/
theorem cosh_dist (x y : HalfSpaceModel n) :
    Real.cosh (dist x y) = 1 + ‖x.1 - y.1‖ ^ 2 / (2 * x.height * y.height) := by
  have h := HalfSpaceModelAux.cosh_rawDist (EuclideanSpace.single (Fin.last n) (1 : ℝ))
    (x := x.1) (y := y.1) (by rw [inner_single_last]; exact x.2)
    (by rw [inner_single_last]; exact y.2)
  simp only [HalfSpaceModelAux.rawDist, inner_single_last] at h
  exact h

/-- The height is a continuous function on the upper half-space. -/
theorem continuous_height : Continuous (height : HalfSpaceModel n → ℝ) :=
  (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val

/-- The upper half-space is an open subset of `ℝⁿ⁺¹`, with the topology of the subset. -/
theorem isOpenEmbedding_val :
    IsOpenEmbedding (Subtype.val : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) :=
  (isOpen_lt continuous_const
    (EuclideanSpace.proj (Fin.last n)).continuous).isOpenEmbedding_subtypeVal

/-- The upper half-space is contractible, as a convex subset of `ℝⁿ⁺¹`; so it is simply
connected. -/
instance instContractibleSpace : ContractibleSpace (HalfSpaceModel n) := by
  have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)} :=
    convex_halfSpace_gt (EuclideanSpace.proj (Fin.last n)).toLinearMap.isLinear 0
  exact hc.contractibleSpace ⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), by simp⟩

/-- The translation by a vector `a` parallel to the boundary hyperplane, an isometry of the
upper half-space. -/
def translation (a : EuclideanSpace ℝ (Fin (n + 1))) (ha : a (Fin.last n) = 0) :
    HalfSpaceModel n ≃ᵢ HalfSpaceModel n where
  toFun x := ⟨x.1 + a, by rw [PiLp.add_apply, ha, add_zero]; exact x.2⟩
  invFun x := ⟨x.1 - a, by rw [PiLp.sub_apply, ha, sub_zero]; exact x.2⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv x := Subtype.ext (sub_add_cancel _ _)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change 2 * Real.arsinh (‖(x.1 + a) - (y.1 + a)‖ /
        (2 * √((x.1 + a) (Fin.last n) * (y.1 + a) (Fin.last n)))) =
      2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.1 (Fin.last n) * y.1 (Fin.last n))))
    rw [PiLp.add_apply, PiLp.add_apply, ha, add_zero, add_zero, add_sub_add_right_eq_sub]

/-- The dilation `x ↦ c x` by a factor `c > 0`, an isometry of the upper half-space. -/
def dilation (c : ℝ) (hc : 0 < c) : HalfSpaceModel n ≃ᵢ HalfSpaceModel n where
  toFun x := ⟨c • x.1, by rw [PiLp.smul_apply, smul_eq_mul]; exact mul_pos hc x.2⟩
  invFun x := ⟨c⁻¹ • x.1, by
    rw [PiLp.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.2 hc) x.2⟩
  left_inv x := Subtype.ext (inv_smul_smul₀ hc.ne' _)
  right_inv x := Subtype.ext (smul_inv_smul₀ hc.ne' _)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have h1 : ‖c • x.1 - c • y.1‖ = c * ‖x.1 - y.1‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have h2 : √(c * x.1 (Fin.last n) * (c * y.1 (Fin.last n))) =
        c * √(x.1 (Fin.last n) * y.1 (Fin.last n)) := by
      rw [show c * x.1 (Fin.last n) * (c * y.1 (Fin.last n)) =
        c ^ 2 * (x.1 (Fin.last n) * y.1 (Fin.last n)) by ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    change 2 * Real.arsinh (‖c • x.1 - c • y.1‖ /
        (2 * √((c • x.1) (Fin.last n) * (c • y.1) (Fin.last n)))) =
      2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.1 (Fin.last n) * y.1 (Fin.last n))))
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, mul_left_comm 2 c,
      mul_div_mul_left _ _ hc.ne']

/-- The distance from a point `x` to the point `c x` of the ray from the origin through `x`:
`cosh d(x, c x) = 1 + (1 - c)² |x|² / (2 c xₙ²)`. -/
theorem cosh_dist_of_eq_smul (x y : HalfSpaceModel n) {c : ℝ} (hc : 0 < c)
    (hy : y.1 = c • x.1) :
    Real.cosh (dist x y) = 1 + (1 - c) ^ 2 * ‖x.1‖ ^ 2 / (2 * c * x.height ^ 2) := by
  have hx : 0 < x.height := x.2
  have h1 : ‖x.1 - y.1‖ ^ 2 = (1 - c) ^ 2 * ‖x.1‖ ^ 2 := by
    rw [hy, show x.1 - c • x.1 = (1 - c) • x.1 by rw [sub_smul, one_smul], norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have h2 : y.height = c * x.height := by
    change y.1 (Fin.last n) = c * x.1 (Fin.last n)
    rw [hy, PiLp.smul_apply, smul_eq_mul]
  rw [cosh_dist, h1, h2]
  congr 1
  field_simp

/-- Two isometries of the upper half-space that agree on a nonempty open set are equal. -/
theorem eq_of_eqOn_of_isOpen (g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    {U : Set (HalfSpaceModel n)} (hU : IsOpen U) (hne : U.Nonempty)
    (hgh : ∀ x ∈ U, g x = h x) : g = h := by
  refine IsometryEquiv.ext fun y => ?_
  obtain ⟨u₀, hu₀⟩ := hne
  -- the points `g y` and `h y` have the same distances to the points `g u = h u`, `u ∈ U`
  set z := g y with hz
  set w := h y with hw
  have hd : ∀ u ∈ U, dist z (g u) = dist w (g u) := fun u hu => by
    rw [hz, hw, g.dist_eq, hgh u hu, h.dist_eq]
  -- the images of `U` form an open set `V`
  set V : Set (HalfSpaceModel n) := g '' U with hV
  have hVo : IsOpen V := g.toHomeomorph.isOpenMap U hU
  have hdV : ∀ v ∈ V, dist z v = dist w v := by
    rintro v ⟨u, hu, rfl⟩
    exact hd u hu
  have hv₀ : g u₀ ∈ V := ⟨u₀, hu₀, rfl⟩
  set v₀ := g u₀ with hv₀'
  -- in coordinates: `|z - v|² wₙ = |w - v|² zₙ` for `v ∈ V`
  have hzpos : 0 < z.height := z.2
  have hwpos : 0 < w.height := w.2
  have hq : ∀ v ∈ V, ‖z.1 - v.1‖ ^ 2 * w.height = ‖w.1 - v.1‖ ^ 2 * z.height := by
    intro v hv
    have hvpos : 0 < v.height := v.2
    have h1 := cosh_dist z v
    have h2 := cosh_dist w v
    rw [hdV v hv, h2] at h1
    have h3 : ‖w.1 - v.1‖ ^ 2 / (2 * w.height * v.height) =
        ‖z.1 - v.1‖ ^ 2 / (2 * z.height * v.height) := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h3
    have h4 : (‖z.1 - v.1‖ ^ 2 * w.height - ‖w.1 - v.1‖ ^ 2 * z.height) * (2 * v.height) = 0 := by
      linear_combination -h3
    have h5 : (2 * v.height : ℝ) ≠ 0 := by positivity
    have h6 := (mul_eq_zero.1 h4).resolve_right h5
    linarith
  -- points of `V` near `v₀`, in every direction
  have hnear : ∀ a : EuclideanSpace ℝ (Fin (n + 1)), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ∃ v ∈ V, v.1 = v₀.1 + t • a := by
    intro a
    have hV' : V ∈ 𝓝 v₀ := hVo.mem_nhds hv₀
    obtain ⟨O, hO, hOV⟩ := mem_nhds_subtype _ v₀ V |>.1 hV'
    have hc : Continuous fun t : ℝ => v₀.1 + t • a :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre : (fun t : ℝ => v₀.1 + t • a) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hO)
    have hpos : {t : ℝ | 0 < (v₀.1 + t • a) (Fin.last n)} ∈ 𝓝 (0 : ℝ) := by
      have hc2 : Continuous fun t : ℝ => (v₀.1 + t • a) (Fin.last n) :=
        (EuclideanSpace.proj (Fin.last n)).continuous.comp hc
      refine hc2.continuousAt.preimage_mem_nhds (lt_mem_nhds ?_)
      change 0 < (v₀.1 + (0 : ℝ) • a) (Fin.last n)
      rw [zero_smul, add_zero]
      exact v₀.2
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hpre hpos)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have htb : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact ht
    obtain ⟨h1, h2⟩ := hball htb
    exact ⟨⟨v₀.1 + t • a, h2⟩, hOV h1, rfl⟩
  -- the heights of `z` and `w` agree: second differences in the vertical direction
  have hheight : z.height = w.height := by
    obtain ⟨δ, hδ, hδV⟩ := hnear (EuclideanSpace.single (Fin.last n) (1 : ℝ))
    have ht : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
    have ht' : |-(δ / 2)| < δ := by rw [abs_neg]; exact ht
    obtain ⟨v₁, hv₁, hv₁e⟩ := hδV (δ / 2) ht
    obtain ⟨v₂, hv₂, hv₂e⟩ := hδV (-(δ / 2)) ht'
    have e0 := hq v₀ hv₀
    have e1 := hq v₁ hv₁
    have e2 := hq v₂ hv₂
    have hn : ‖(EuclideanSpace.single (Fin.last n) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))‖
        = 1 := by simp
    have expand : ∀ (p : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ),
        ‖p - (v₀.1 + t • EuclideanSpace.single (Fin.last n) (1 : ℝ))‖ ^ 2 =
          ‖p - v₀.1‖ ^ 2 - 2 * t * inner ℝ (p - v₀.1)
            (EuclideanSpace.single (Fin.last n) (1 : ℝ)) + t ^ 2 := by
      intro p t
      rw [show p - (v₀.1 + t • EuclideanSpace.single (Fin.last n) (1 : ℝ)) =
        (p - v₀.1) - t • EuclideanSpace.single (Fin.last n) (1 : ℝ) by abel, norm_sub_sq_real,
        inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    rw [hv₁e, expand, expand] at e1
    rw [hv₂e, expand, expand] at e2
    have hδ2 : (δ / 2) ^ 2 ≠ 0 := by positivity
    have h7 : (δ / 2) ^ 2 * (w.height - z.height) = 0 := by
      linear_combination (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * e2 - e0
    have h8 := (mul_eq_zero.1 h7).resolve_left hδ2
    linarith
  -- hence `z` and `w` are at the same Euclidean distance from the points of `V`
  have hq' : ∀ v ∈ V, ‖z.1 - v.1‖ ^ 2 = ‖w.1 - v.1‖ ^ 2 := by
    intro v hv
    have h1 := hq v hv
    rw [hheight] at h1
    exact mul_right_cancel₀ hwpos.ne' h1
  -- first differences in the direction `z - w`
  obtain ⟨δ, hδ, hδV⟩ := hnear (z.1 - w.1)
  have ht : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨v₁, hv₁, hv₁e⟩ := hδV (δ / 2) ht
  have e0 := hq' v₀ hv₀
  have e1 := hq' v₁ hv₁
  have expand : ∀ p : EuclideanSpace ℝ (Fin (n + 1)),
      ‖p - (v₀.1 + (δ / 2) • (z.1 - w.1))‖ ^ 2 =
        ‖p - v₀.1‖ ^ 2 - 2 * (δ / 2) * inner ℝ (p - v₀.1) (z.1 - w.1) +
          (δ / 2) ^ 2 * ‖z.1 - w.1‖ ^ 2 := by
    intro p
    rw [show p - (v₀.1 + (δ / 2) • (z.1 - w.1)) = (p - v₀.1) - (δ / 2) • (z.1 - w.1) by abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hv₁e, expand, expand] at e1
  have h9 : inner ℝ (z.1 - v₀.1) (z.1 - w.1) - inner ℝ (w.1 - v₀.1) (z.1 - w.1) =
      ‖z.1 - w.1‖ ^ 2 := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]
  have h10 : δ * ‖z.1 - w.1‖ ^ 2 = 0 := by
    linear_combination e0 - e1 - δ * h9
  have h11 := (mul_eq_zero.1 h10).resolve_left hδ.ne'
  exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h11)))

/-- A point of the upper half-space multiplied by its height lies in the upper half-space. -/
theorem height_smul_pos (x : HalfSpaceModel n) : 0 < (x.height • x.1) (Fin.last n) := by
  rw [PiLp.smul_apply, smul_eq_mul]
  exact mul_pos x.2 x.2

/-- A point of the upper half-space divided by the square root of its height lies in the upper
half-space. -/
theorem inv_sqrt_height_smul_pos (x : HalfSpaceModel n) :
    0 < ((√x.height)⁻¹ • x.1) (Fin.last n) := by
  rw [PiLp.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 x.2)) x.2

/-- The homeomorphism `x ↦ xₙ x` of the upper half-space, which multiplies each point by its
height. It preserves the rays from the origin and squares the heights. -/
def heightScale : HalfSpaceModel n ≃ₜ HalfSpaceModel n where
  toFun x := ⟨x.height • x.1, height_smul_pos x⟩
  invFun x := ⟨(√x.height)⁻¹ • x.1, inv_sqrt_height_smul_pos x⟩
  left_inv x := by
    refine Subtype.ext ?_
    have hx : 0 < x.height := x.2
    change (√((x.height • x.1) (Fin.last n)))⁻¹ • x.height • x.1 = x.1
    rw [PiLp.smul_apply, smul_eq_mul]
    change (√(x.height * x.height))⁻¹ • x.height • x.1 = x.1
    rw [Real.sqrt_mul_self hx.le, inv_smul_smul₀ hx.ne']
  right_inv x := by
    refine Subtype.ext ?_
    have hx : 0 < x.height := x.2
    have hs : 0 < √x.height := Real.sqrt_pos.2 hx
    change ((√x.height)⁻¹ • x.1) (Fin.last n) • (√x.height)⁻¹ • x.1 = x.1
    rw [PiLp.smul_apply, smul_eq_mul]
    change ((√x.height)⁻¹ * x.height) • (√x.height)⁻¹ • x.1 = x.1
    have h1 : (√x.height)⁻¹ * x.height = √x.height := by
      nth_rewrite 2 [← Real.mul_self_sqrt hx.le]
      rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    rw [h1, smul_inv_smul₀ hs.ne']
  continuous_toFun :=
    (continuous_height.smul continuous_subtype_val).subtype_mk height_smul_pos
  continuous_invFun :=
    (((Real.continuous_sqrt.comp continuous_height).inv₀ fun x =>
      (Real.sqrt_pos.2 x.2).ne').smul continuous_subtype_val).subtype_mk inv_sqrt_height_smul_pos

/-- The homeomorphism `heightScale` moves a point `x` to `xₙ x`. -/
theorem heightScale_apply_coe (x : HalfSpaceModel n) : (heightScale x).1 = x.height • x.1 :=
  rfl

/-- Every neighbourhood of a point `x` of the upper half-space contains a point `y` whose
distance from `x` is changed by the homeomorphism `heightScale`. -/
theorem exists_dist_heightScale_ne (x : HalfSpaceModel n) {U : Set (HalfSpaceModel n)}
    (hU : U ∈ 𝓝 x) : ∃ y ∈ U, dist (heightScale x) (heightScale y) ≠ dist x y := by
  have hx : 0 < x.height := x.2
  have hx0 : 0 < ‖x.1‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have : x.1 (Fin.last n) = 0 := by rw [h0]; rfl
    exact hx.ne' this
  -- a point `c x` of `U` with `c > 1`
  have hc : Continuous fun c : ℝ => c • x.1 := continuous_id.smul continuous_const
  obtain ⟨O, hO, hOU⟩ := mem_nhds_subtype _ x U |>.1 hU
  have hpre : (fun c : ℝ => c • x.1) ⁻¹' O ∈ 𝓝 (1 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by rw [one_smul]; exact hO)
  have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), c • x.1 ∈ O := nhdsWithin_le_nhds hpre
  obtain ⟨c, hcO, hc1⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc1' : (1 : ℝ) < c := hc1
  have hc0 : 0 < c := by linarith
  set y : HalfSpaceModel n := dilation c hc0 x with hy
  refine ⟨y, hOU hcO, fun heq => ?_⟩
  -- the images: `heightScale y = c² (heightScale x)`
  have hy1 : y.1 = c • x.1 := rfl
  have hyh : y.height = c * x.height := by
    change y.1 (Fin.last n) = c * x.1 (Fin.last n)
    rw [hy1, PiLp.smul_apply, smul_eq_mul]
  have hPy : (heightScale y).1 = (c ^ 2) • (heightScale x).1 := by
    rw [heightScale_apply_coe, heightScale_apply_coe, hy1, hyh, smul_smul, smul_smul]
    congr 1
    ring
  have hPh : (heightScale x).height = x.height ^ 2 := by
    change (x.height • x.1) (Fin.last n) = x.height ^ 2
    rw [PiLp.smul_apply, smul_eq_mul, sq]
    rfl
  have hPn : ‖(heightScale x).1‖ ^ 2 = x.height ^ 2 * ‖x.1‖ ^ 2 := by
    rw [heightScale_apply_coe, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 := cosh_dist_of_eq_smul x y hc0 hy1
  have h2 := cosh_dist_of_eq_smul (heightScale x) (heightScale y) (by positivity : (0 : ℝ) < c ^ 2)
    hPy
  rw [heq, h1, hPh, hPn] at h2
  have h3 : (1 - c) ^ 2 * ‖x.1‖ ^ 2 / (2 * c * x.height ^ 2) =
      (1 - c ^ 2) ^ 2 * (x.height ^ 2 * ‖x.1‖ ^ 2) / (2 * c ^ 2 * (x.height ^ 2) ^ 2) := by
    linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h3
  have h4 : (1 - c) ^ 2 * (c ^ 2 + c + 1) * (2 * c * ‖x.1‖ ^ 2 * (x.height ^ 2) ^ 2) = 0 := by
    linear_combination -h3
  have h5 : (1 - c) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have h6 : c ^ 2 + c + 1 ≠ 0 := by positivity
  have h7 : (2 * c * ‖x.1‖ ^ 2 * (x.height ^ 2) ^ 2 : ℝ) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero h5 h6) h7 h4

/-- Near no point of the upper half-space does the homeomorphism `heightScale` agree with an
isometry. -/
theorem not_eventually_heightScale_eq (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (x : HalfSpaceModel n) : ¬ ∀ᶠ y in 𝓝 x, heightScale y = g y := by
  intro h
  obtain ⟨y, hy, hne⟩ := exists_dist_heightScale_ne x h
  have hx : heightScale x = g x := h.self_of_nhds
  have hy' : heightScale y = g y := hy
  rw [hx, hy', g.dist_eq] at hne
  exact hne rfl

end Hyperbolic.HalfSpaceModel

end
