/-
The gauge of the complement of the 0-framed Hopf handlebody in `S² × S²`.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.HandleCoordinates

/-!
# The gauge of the complement

In the coordinates `(1/z, 1/w)` the boundary of the handlebody is a rounded edge, the same with
the coordinates exchanged, and a point on the diagonal of the two moduli.  Each ray from the origin
meets it once.  The gauge of a nonzero point is the factor by which it must be scaled to lie on
the boundary; it is positive, homogeneous of degree `-1` and smooth.

## Main definitions and results

* `Lasagna.SphereSquare.Handlebody.lengthGauge`, `Lasagna.SphereSquare.Handlebody.gauge`.
* `Lasagna.SphereSquare.Handlebody.lengthGauge_edge`,
  `Lasagna.SphereSquare.Handlebody.lengthGauge_sphere`: it is `1` on the boundary.
* `Lasagna.SphereSquare.Handlebody.contDiffAt_gauge`: it is smooth off the origin.
-/

open Set Filter Real Function
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The length of `1/w` along the edge. -/
def edgeEnd (u : ℝ) : ℝ := (nearLength (edgeX u) (edgeY u))⁻¹

/-- The point of the edge at a given value of the product. -/
def edgeInv (r : ℝ) : ℝ := invFunOn edgeRatio (Ici (-1)) r

/-- The first radius of the point of the 3-sphere whose radii have the ratio `m`. -/
def sphereFst (m : ℝ) : ℝ := (√(1 + m ^ 2))⁻¹

/-- The second radius of that point. -/
def sphereSnd (m : ℝ) : ℝ := m * sphereFst m

/-- The ratio of the stretched radii of that point. -/
def sphereRatio (m : ℝ) : ℝ := stretchLength (sphereSnd m) / stretchLength (sphereFst m)

/-- The length of `1/w` at that point. -/
def sphereEnd (m : ℝ) : ℝ := (stretchLength (sphereSnd m))⁻¹

/-- The gauge in terms of the two lengths. -/
def lengthGauge (s t : ℝ) : ℝ :=
  if s < t then edgeEnd (edgeInv (s / t)) / t
  else if t < s then edgeEnd (edgeInv (t / s)) / s else sphereEnd 1 / t

/-- The gauge of a point in the coordinates `(1/z, 1/w)`. -/
def gauge (p : ℂ × ℂ) : ℝ := lengthGauge ‖p.1‖ ‖p.2‖

/-- The near length is positive along the edge. -/
theorem nearLength_edge_pos {u : ℝ} (hu : -1 ≤ u) : 0 < nearLength (edgeX u) (edgeY u) := by
  obtain ⟨-, -, hy, -⟩ := edge_bounds hu
  have := blend_edgeX_le hu
  exact stretchLength_pos (mul_pos (by linarith) (mul_pos (widthSnd_pos (sq_nonneg _)) hy))

/-- The value at a point of the edge. -/
theorem edgeInv_edgeRatio {u : ℝ} (hu : -1 ≤ u) : edgeInv (edgeRatio u) = u :=
  strictMonoOn_edgeRatio.injOn.leftInvOn_invFunOn hu

/-- A point of the edge with a given product. -/
theorem edgeInv_spec {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    -1 ≤ edgeInv r ∧ edgeRatio (edgeInv r) = r :=
  have h : ∃ u ∈ Ici (-1 : ℝ), edgeRatio u = r := exists_edgeRatio_eq h0 h1
  ⟨invFunOn_mem h, invFunOn_eq h⟩

/-- The gauge is symmetric. -/
theorem lengthGauge_comm (s t : ℝ) : lengthGauge s t = lengthGauge t s := by
  rcases lt_trichotomy s t with h | h | h
  · simp [lengthGauge, h, h.not_gt]
  · rw [h]
  · simp [lengthGauge, h, h.not_gt]

/-- The gauge is homogeneous of degree `-1`. -/
theorem lengthGauge_mul {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    lengthGauge (c * s) (c * t) = lengthGauge s t / c := by
  simp only [lengthGauge, mul_lt_mul_iff_right₀ hc, mul_div_mul_left _ _ hc.ne', ite_div]
  simp only [div_div, mul_comm c]

/-- The gauge of a scaled point. -/
theorem gauge_smul {c : ℝ} (hc : 0 < c) (p : ℂ × ℂ) : gauge (c • p) = gauge p / c := by
  rw [gauge, gauge, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul,
    Real.norm_of_nonneg hc.le, lengthGauge_mul hc]

/-- The gauge is positive off the origin. -/
theorem gauge_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < gauge p := by
  have key : ∀ {s t : ℝ}, 0 ≤ s → s < t → 0 < edgeEnd (edgeInv (s / t)) / t := fun hs hst => by
    have ht := lt_of_le_of_lt hs hst
    have h := (edgeInv_spec (div_nonneg hs ht.le) ((div_lt_one ht).2 hst)).1
    exact div_pos (inv_pos.2 (nearLength_edge_pos h)) ht
  rw [gauge, lengthGauge]
  rcases lt_trichotomy ‖p.1‖ ‖p.2‖ with h | h | h
  · rw [if_pos h]
    exact key (norm_nonneg _) h
  · rw [if_neg h.not_lt, if_neg h.not_gt]
    have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext (norm_eq_zero.1 (by rw [h, h2, norm_zero])) h2)
    have h3 : 0 < sphereSnd 1 := mul_pos one_pos (inv_pos.2 (sqrt_pos.2 (by norm_num)))
    exact div_pos (inv_pos.2 (stretchLength_pos h3)) (norm_pos_iff.2 h2)
  · rw [if_neg h.not_gt, if_pos h]
    exact key (norm_nonneg _) h

/-- **The gauge is `1` on the edge.** -/
theorem lengthGauge_edge {u : ℝ} (hu : -1 ≤ u) :
    lengthGauge (farLength (edgeX u) (edgeY u)) (edgeEnd u) = 1 := by
  have hn := nearLength_edge_pos hu
  have hratio : farLength (edgeX u) (edgeY u) / edgeEnd u = edgeRatio u := by
    rw [edgeEnd, div_inv_eq_mul]
    rfl
  have hE : 0 < edgeEnd u := inv_pos.2 hn
  have hlt : farLength (edgeX u) (edgeY u) < edgeEnd u := by
    rw [← div_lt_one hE, hratio]
    exact edgeRatio_lt_one hu
  rw [lengthGauge, if_pos hlt, hratio, edgeInv_edgeRatio hu, div_self hE.ne']

/-- A point of the open part `r₂ < r₁` of the unit sphere in the coordinates of the edge. -/
theorem widths_of_sphere {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) (h : a ^ 2 + b ^ 2 = 1) :
    widthFst ((b / √(a ^ 2 - b ^ 2)) ^ 2) = a ∧
      widthSnd ((b / √(a ^ 2 - b ^ 2)) ^ 2) * (b / √(a ^ 2 - b ^ 2)) = b := by
  set D := a ^ 2 - b ^ 2 with hD
  have hD0 : 0 < D := by nlinarith
  have hN : (b / √D) ^ 2 = b ^ 2 / D := by rw [div_pow, sq_sqrt hD0.le]
  have h1 : 1 + 2 * (b / √D) ^ 2 = 1 / D := by
    rw [hN]
    field_simp
    rw [hD]
    linarith
  constructor
  · rw [widthFst, h1, hN, show (1 + b ^ 2 / D) / (1 / D) = a ^ 2 by
      field_simp; rw [hD]; ring]
    exact sqrt_sq (by linarith)
  · rw [widthSnd, h1, sqrt_div zero_le_one, sqrt_one]
    field_simp

/-- A point of the unit sphere off the attaching boxes lies on the edge. -/
theorem edge_of_sphere {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) (h : a ^ 2 + b ^ 2 = 1)
    (hY : 1 + 3 / 2000 ≤ b / √(a ^ 2 - b ^ 2)) :
    edgeEnd (b / √(a ^ 2 - b ^ 2) - 1) = (stretchLength b)⁻¹ ∧
      farLength (edgeX (b / √(a ^ 2 - b ^ 2) - 1)) (edgeY (b / √(a ^ 2 - b ^ 2) - 1)) =
        (stretchLength a)⁻¹ := by
  obtain ⟨e1, e2⟩ := widths_of_sphere hb hab h
  obtain ⟨hx, hy⟩ := edge_of_ge (u := b / √(a ^ 2 - b ^ 2) - 1) (by linarith)
  rw [edgeEnd, hx, hy, add_sub_cancel, nearLength, farLength, blend_eq_self (by norm_num), e1,
    show (2 : ℝ) - 1 = 1 by norm_num, one_mul, one_mul, one_mul, one_mul, e2]
  exact ⟨rfl, rfl⟩

/-- The radii of the point of ratio `m`. -/
theorem sphere_radii {m : ℝ} (hm : 0 < m) :
    0 < sphereFst m ∧ 0 < sphereSnd m ∧ sphereFst m ^ 2 + sphereSnd m ^ 2 = 1 := by
  have h : 0 < sphereFst m := inv_pos.2 (sqrt_pos.2 (by positivity))
  refine ⟨h, mul_pos hm h, ?_⟩
  rw [sphereSnd, mul_pow, sphereFst, inv_pow, sq_sqrt (by positivity)]
  field_simp

/-- Inverting the ratio exchanges the radii. -/
theorem sphereFst_inv {m : ℝ} (hm : 0 < m) : sphereFst m⁻¹ = sphereSnd m := by
  rw [sphereSnd, sphereFst, sphereFst, inv_pow,
    show 1 + (m ^ 2)⁻¹ = (1 + m ^ 2) / m ^ 2 by field_simp; ring,
    sqrt_div (by positivity), sqrt_sq hm.le, inv_div, div_eq_mul_inv]

/-- Inverting the ratio exchanges the radii. -/
theorem sphereSnd_inv {m : ℝ} (hm : 0 < m) : sphereSnd m⁻¹ = sphereFst m := by
  rw [sphereSnd, sphereFst_inv hm, sphereSnd, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]

/-- The stretched ratio lies on the same side of `1` as the ratio. -/
theorem sphereRatio_lt_one_iff {m : ℝ} (hm : 0 < m) : sphereRatio m < 1 ↔ m < 1 := by
  obtain ⟨ha, hb, -⟩ := sphere_radii hm
  rw [sphereRatio, div_lt_one (stretchLength_pos ha),
    strictMonoOn_stretchLength.lt_iff_lt hb.le ha.le, sphereSnd, mul_lt_iff_lt_one_left ha]

/-- **The gauge is `1` on the unit sphere off the boxes.** -/
theorem lengthGauge_sphere {a b : ℝ} (hb : 0 < b) (hab : b < a) (h : a ^ 2 + b ^ 2 = 1)
    (hY : 1 + 3 / 2000 ≤ b / √(a ^ 2 - b ^ 2)) :
    lengthGauge (stretchLength a)⁻¹ (stretchLength b)⁻¹ = 1 := by
  obtain ⟨e1, e2⟩ := edge_of_sphere hb.le hab h hY
  rw [← e1, ← e2]
  exact lengthGauge_edge (by linarith)

/-- **The gauge is `1` at the middle of the unit sphere.** -/
theorem lengthGauge_middle {a : ℝ} (ha : 0 < a) (h : a ^ 2 + a ^ 2 = 1) :
    lengthGauge (stretchLength a)⁻¹ (stretchLength a)⁻¹ = 1 := by
  have e : sphereSnd 1 = a := by
    rw [sphereSnd, one_mul, sphereFst,
      show (1 : ℝ) + 1 ^ 2 = (a⁻¹) ^ 2 by field_simp; linarith,
      sqrt_sq (inv_nonneg.2 ha.le), inv_inv]
  rw [lengthGauge, if_neg (lt_irrefl _), if_neg (lt_irrefl _), sphereEnd, e,
    div_self (inv_ne_zero (stretchLength_pos ha).ne')]

/-- A smooth function of a real variable with nonzero derivative has a smooth local right
inverse. -/
theorem exists_localRightInverse {f : ℝ → ℝ} {a d : ℝ} (hf : ContDiffAt ℝ ∞ f a)
    (hd : HasDerivAt f d a) (h0 : d ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (f a) ∧ g (f a) = a ∧ ∀ᶠ r in 𝓝 (f a), f (g r) = r := by
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d h0)
  have hA : HasFDerivAt f (A : ℝ →L[ℝ] ℝ) a := by
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [A]
  exact ⟨hf.localInverse hA (by simp), hf.to_localInverse hA (by simp),
    hf.localInverse_apply_image hA (by simp),
    (hf.hasStrictFDerivAt' hA (by simp)).eventually_right_inverse⟩

/-- The product along the edge is smooth with positive derivative after the start. -/
theorem edgeRatio_hasDerivAt {u : ℝ} (hu : -1 < u) :
    ContDiffAt ℝ ∞ edgeRatio u ∧ ∃ d, 0 < d ∧ HasDerivAt edgeRatio d u := by
  obtain ⟨-, -, hy, hx⟩ := edge_bounds hu.le
  have hev : edgeRatio =ᶠ[𝓝 u] fun v => exp (logRatio (edgeX v) (edgeY v)) :=
    (eventually_gt_nhds hu).mono fun v hv => edgeRatio_eq_exp hv
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_log_edgeRatio hu
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ hev, exp (logRatio (edgeX u) (edgeY u)) * d,
    mul_pos (exp_pos _) hd0, hd.exp.congr_of_eventuallyEq hev⟩
  have hX := contDiff_edgeX.contDiffAt (x := u)
  have hY := contDiff_edgeY.contDiffAt (x := u)
  have hB := contDiff_blend.contDiffAt.comp u hX
  have hb : blend (edgeX u) ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_blend _)).ne'
  exact contDiff_exp.contDiffAt.comp u ((((hX.log (hx hu).ne').sub (hB.log hb)).add
    ((hY.log hy.ne').sub (((contDiffAt_const.add (hY.pow 2)).log
      (show (1 + edgeY u ^ 2 : ℝ) ≠ 0 by positivity)).div_const 2))).sub
    ((contDiffAt_const.mul ((contDiffAt_const.sub hB).pow 2)).div
      (contDiffAt_const.add (contDiffAt_const.mul (hY.pow 2)))
      (show (1 + 2 * edgeY u ^ 2 : ℝ) ≠ 0 by positivity)))

/-- The length of `1/w` is smooth along the edge. -/
theorem contDiffAt_edgeEnd {u : ℝ} (hu : -1 ≤ u) : ContDiffAt ℝ ∞ edgeEnd u := by
  refine ContDiffAt.inv ?_ (nearLength_edge_pos hu).ne'
  exact contDiff_stretchLength.contDiffAt.comp u
    ((contDiffAt_const.sub (contDiff_blend.comp contDiff_edgeX).contDiffAt).mul
      ((ContDiffAt.comp (f := fun v => edgeY v ^ 2) u (contDiffAt_widthSnd (sq_nonneg (edgeY u)))
        (contDiff_edgeY.pow 2).contDiffAt).mul
        contDiff_edgeY.contDiffAt))

/-- The gauge off the diagonal, as a function of the ratio, is smooth. -/
theorem contDiffAt_edgeEnd_edgeInv {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ContDiffAt ℝ ∞ (edgeEnd ∘ edgeInv) r := by
  obtain ⟨hu, hur⟩ := edgeInv_spec h0.le h1
  have hu' : -1 < edgeInv r := lt_of_le_of_ne hu fun h => by
    rw [← h, edgeRatio_neg_one] at hur
    exact h0.ne hur
  obtain ⟨hcd, d, hd0, hd⟩ := edgeRatio_hasDerivAt hu'
  obtain ⟨g, hg, hga, hev⟩ := exists_localRightInverse hcd hd hd0.ne'
  rw [hur] at hg hga hev
  have hend : ContDiffAt ℝ ∞ edgeEnd (g r) := contDiffAt_edgeEnd (hga.symm ▸ hu)
  refine (hend.comp r hg).congr_of_eventuallyEq ?_
  have hlow : ∀ᶠ z in 𝓝 r, -1 < g z :=
    continuousAt_const.eventually_lt hg.continuousAt (hga.symm ▸ hu')
  filter_upwards [hev, hlow] with z hz hz'
  rw [comp_apply, comp_apply, ← edgeInv_edgeRatio hz'.le, hz]

/-- Near the axis the length of `1/w` along the edge is constant. -/
theorem edgeEnd_eq_const {u : ℝ} (h : u ≤ -(1 / 2)) : edgeEnd u = edgeEnd (-1) := by
  obtain ⟨hx, hy⟩ := edge_of_le (u := u) (by linarith)
  obtain ⟨hx', hy'⟩ := edge_of_le (u := -1) (by norm_num)
  rw [edgeEnd, edgeEnd, nearLength, nearLength, hx, hy, hx', hy',
    blend_eq_const (by linarith), blend_eq_const (by norm_num)]

/-- Near the diagonal the gauge is given by the point of the sphere with the same ratio. -/
theorem lengthGauge_eq_sphereEnd {m s t : ℝ} (hm : 9 / 10 < m) (hm' : m < 11 / 10) (ht : 0 < t)
    (h : sphereRatio m = s / t) : lengthGauge s t = sphereEnd m / t := by
  have hm0 : 0 < m := by linarith
  have hs : s = sphereRatio m * t := by rw [h, div_mul_cancel₀ _ ht.ne']
  have key : ∀ k : ℝ, 9 / 10 < k → k < 1 →
      edgeEnd (edgeInv (sphereRatio k)) = sphereEnd k := by
    intro k hk hk1
    obtain ⟨ha, hb, hab⟩ := sphere_radii (m := k) (by linarith)
    set a := sphereFst k
    have hlt : sphereSnd k < a := mul_lt_of_lt_one_left ha hk1
    have hY : 1 + 3 / 2000 ≤ sphereSnd k / √(a ^ 2 - sphereSnd k ^ 2) := by
      have hd : 0 < a ^ 2 - sphereSnd k ^ 2 := sub_pos.2 (by nlinarith)
      have h1 : √(a ^ 2 - sphereSnd k ^ 2) ≤ a / 2 := by
        refine (sqrt_le_left (by linarith)).2 ?_
        rw [sphereSnd, mul_pow]
        nlinarith [mul_le_mul_of_nonneg_right
          (show (81 / 100 : ℝ) ≤ k ^ 2 by nlinarith) (sq_nonneg a)]
      rw [le_div_iff₀ (sqrt_pos.2 hd)]
      have h2 : 9 / 10 * a ≤ sphereSnd k := mul_le_mul_of_nonneg_right hk.le ha.le
      nlinarith
    obtain ⟨e1, e2⟩ := edge_of_sphere hb.le hlt hab hY
    set u := sphereSnd k / √(a ^ 2 - sphereSnd k ^ 2) - 1
    have hr : sphereRatio k = edgeRatio u := by
      have e3 : (edgeEnd u)⁻¹ = nearLength (edgeX u) (edgeY u) := inv_inv _
      rw [sphereRatio, edgeRatio, ← e3, e1, e2, inv_inv, div_eq_inv_mul]
    rw [hr, edgeInv_edgeRatio (by linarith [hY]), e1]
    rfl
  rcases lt_trichotomy m 1 with h1 | h1 | h1
  · have hlt : s < t := by
      rw [hs]
      exact mul_lt_of_lt_one_left ht ((sphereRatio_lt_one_iff hm0).2 h1)
    rw [lengthGauge, if_pos hlt, ← h, key m hm h1]
  · subst h1
    have h3 : sphereRatio 1 = 1 := by
      rw [sphereRatio, sphereSnd, one_mul, div_self]
      exact (stretchLength_pos (sphere_radii one_pos).1).ne'
    rw [h3, one_mul] at hs
    rw [lengthGauge, if_neg (by linarith), if_neg (by linarith)]
  · obtain ⟨ha, hb, -⟩ := sphere_radii hm0
    have hinv : sphereRatio m⁻¹ = (sphereRatio m)⁻¹ := by
      rw [sphereRatio, sphereRatio, sphereFst_inv hm0, sphereSnd_inv hm0, inv_div]
    have hi : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    have hi' : 9 / 10 < m⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hm0]
      linarith
    have hpos : 0 < sphereRatio m := div_pos (stretchLength_pos hb) (stretchLength_pos ha)
    have hlt : t < s := by
      have h2 : 1 < sphereRatio m := (inv_lt_one₀ hpos).1
        (hinv ▸ (sphereRatio_lt_one_iff (inv_pos.2 hm0)).2 hi)
      rw [hs]
      exact lt_mul_of_one_lt_left ht h2
    have hts : t / s = sphereRatio m⁻¹ := by
      rw [hinv, h, inv_div]
    rw [lengthGauge, if_neg hlt.not_gt, if_pos hlt, hts, key _ hi' hi, sphereEnd, sphereEnd,
      sphereSnd_inv hm0, hs, sphereRatio]
    have := (stretchLength_pos ha).ne'
    have := (stretchLength_pos hb).ne'
    field_simp

/-- The ratio of the stretched radii in closed form. -/
theorem sphereRatio_eq {m : ℝ} (hm : 0 < m) :
    sphereRatio m = m * exp (3 * (m ^ 2 - 1) / (1 + m ^ 2)) := by
  obtain ⟨ha, -, -⟩ := sphere_radii hm
  have e : 3 * (m ^ 2 - 1) / (1 + m ^ 2) =
      3 * sphereSnd m ^ 2 - 3 * sphereFst m ^ 2 := by
    rw [sphereSnd, mul_pow, sphereFst, inv_pow, sq_sqrt (by positivity)]
    ring
  rw [sphereRatio, e, exp_sub, stretchLength, stretchLength]
  simp only [sphereSnd]
  have := ha.ne'
  field_simp

/-- On the diagonal the gauge is smooth as a function of the ratio. -/
theorem exists_sphereInv :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 1 ∧ g 1 = 1 ∧ ContDiffAt ℝ ∞ sphereEnd 1 ∧
      ∀ᶠ r in 𝓝 1, sphereRatio (g r) = r ∧ 9 / 10 < g r ∧ g r < 11 / 10 := by
  set f := fun m : ℝ => m * exp (3 * (m ^ 2 - 1) / (1 + m ^ 2)) with hf
  have hf1 : f 1 = 1 := by norm_num [hf]
  have hcd : ContDiffAt ℝ ∞ f 1 :=
    contDiffAt_id.mul (contDiff_exp.contDiffAt.comp 1
      ((contDiffAt_const.mul ((contDiffAt_id.pow 2).sub contDiffAt_const)).div
        (contDiffAt_const.add (contDiffAt_id.pow 2)) (by norm_num)))
  have hd : HasDerivAt f 4 1 := by
    have hsq := hasDerivAt_pow 2 (1 : ℝ)
    have := (hasDerivAt_id' (1 : ℝ)).fun_mul
      ((((hsq.sub_const 1).const_mul 3).fun_div (hsq.const_add 1) (by norm_num)).exp)
    refine this.congr_deriv ?_
    norm_num
  obtain ⟨g, hg, hg1, hev⟩ := exists_localRightInverse hcd hd (by norm_num)
  rw [hf1] at hg hg1 hev
  have hend : ContDiffAt ℝ ∞ sphereEnd 1 := by
    have hs : ContDiffAt ℝ ∞ sphereFst 1 :=
      ((contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt (by norm_num)).inv
        (sqrt_pos.2 (by norm_num)).ne'
    exact (contDiff_stretchLength.contDiffAt.comp 1 (contDiffAt_id.mul hs)).inv
      (stretchLength_pos (mul_pos one_pos (sphere_radii one_pos).1)).ne'
  have h1 : ∀ᶠ r in 𝓝 1, g r ∈ Ioo (9 / 10 : ℝ) (11 / 10) :=
    hg.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by norm_num [hg1]) (by norm_num [hg1]))
  refine ⟨g, hg, hg1, hend, ?_⟩
  filter_upwards [hev, h1] with r hr hr'
  exact ⟨(sphereRatio_eq (by linarith [hr'.1])).trans hr, hr'.1, hr'.2⟩

/-- **The gauge is smooth off the origin.** -/
theorem contDiffAt_gauge {p : ℂ × ℂ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ gauge p := by
  suffices key : ∀ q : ℂ × ℂ, q ≠ 0 → ‖q.1‖ ≤ ‖q.2‖ → ContDiffAt ℝ ∞ gauge q by
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · exact key p hp h
    · have hs : gauge = gauge ∘ Prod.swap := funext fun q => lengthGauge_comm _ _
      rw [hs]
      refine (key p.swap (fun e => hp ?_) h).comp p (contDiff_snd.prodMk contDiff_fst).contDiffAt
      simpa using congrArg Prod.swap e
  intro q hq hle
  have hb : q.2 ≠ 0 := fun h => hq (Prod.ext (norm_le_zero_iff.1 (by simpa [h] using hle)) h)
  have ht : 0 < ‖q.2‖ := norm_pos_iff.2 hb
  have hsnd : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ‖z.2‖) q :=
    (contDiffAt_norm ℝ hb).comp q contDiffAt_snd
  have hpos : ∀ᶠ z in 𝓝 q, 0 < ‖z.2‖ :=
    continuousAt_const.eventually_lt hsnd.continuousAt ht
  set r₀ := edgeRatio (-(1 / 2)) with hr₀
  have hr₀0 : 0 < r₀ := edgeRatio_pos (by norm_num)
  have hr₀1 : r₀ < 1 := edgeRatio_lt_one (by norm_num)
  rcases lt_or_ge ‖q.1‖ (r₀ * ‖q.2‖) with hax | hax
  · -- near the axis
    refine ((contDiffAt_const (c := edgeEnd (-1))).div hsnd ht.ne').congr_of_eventuallyEq ?_
    filter_upwards [hpos, (continuous_fst.norm.continuousAt).eventually_lt
      (continuous_const.mul continuous_snd.norm).continuousAt hax] with z hz hz'
    have hr : ‖z.1‖ / ‖z.2‖ < r₀ := (div_lt_iff₀ hz).2 hz'
    obtain ⟨hu, hur⟩ := edgeInv_spec (div_nonneg (norm_nonneg z.1) hz.le) (hr.trans hr₀1)
    have hu' : edgeInv (‖z.1‖ / ‖z.2‖) < -(1 / 2) :=
      (strictMonoOn_edgeRatio.lt_iff_lt hu (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)).1
        (hur.trans_lt hr)
    rw [gauge, lengthGauge, if_pos ((div_lt_one hz).1 (hr.trans hr₀1)), edgeEnd_eq_const hu'.le]
    rfl
  have ha : q.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (mul_pos hr₀0 ht) hax)
  have hr : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ‖z.1‖ / ‖z.2‖) q :=
    ((contDiffAt_norm ℝ ha).comp q contDiffAt_fst).div hsnd ht.ne'
  rcases hle.lt_or_eq with hlt | heq
  · -- between the axis and the diagonal
    refine (((contDiffAt_edgeEnd_edgeInv (div_pos (norm_pos_iff.2 ha) ht)
      ((div_lt_one ht).2 hlt)).comp q hr).div hsnd ht.ne').congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.norm.continuousAt).eventually_lt
      continuous_snd.norm.continuousAt hlt] with z hz
    rw [gauge, lengthGauge, if_pos hz]
    rfl
  · -- at the diagonal
    obtain ⟨g, hg, hg1, hend, hev⟩ := exists_sphereInv
    have hq1 : ‖q.1‖ / ‖q.2‖ = 1 := by rw [heq, div_self ht.ne']
    have hgq : g (‖q.1‖ / ‖q.2‖) = 1 := hq1.symm ▸ hg1
    have hgr : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => g (‖z.1‖ / ‖z.2‖)) q :=
      (hq1.symm ▸ hg : ContDiffAt ℝ ∞ g (‖q.1‖ / ‖q.2‖)).comp q hr
    refine (((hgq.symm ▸ hend : ContDiffAt ℝ ∞ sphereEnd (g (‖q.1‖ / ‖q.2‖))).comp q hgr).div
      hsnd ht.ne').congr_of_eventuallyEq ?_
    filter_upwards [(hq1 ▸ hr.continuousAt.tendsto).eventually hev, hpos] with z ⟨h1, h2, h3⟩ hz
    exact lengthGauge_eq_sphereEnd h2 h3 hz h1

end Lasagna.SphereSquare.Handlebody

end
