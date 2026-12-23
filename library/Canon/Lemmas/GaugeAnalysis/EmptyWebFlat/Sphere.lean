/-
Pairs of complex numbers for the 3-sphere in which the Hopf link at infinity is the two axes.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames

/-!
# The Hopf link at infinity as two axes

An affine map of `ℝ⁴` onto pairs of complex numbers sends a point inside the ball to zero and the
two circles of the standard Hopf link at infinity to the points with one vanishing component.  The
ray from that point gives the inverse, defined on the non-zero pairs up to positive factors.  The
arc between the circles becomes the pairs of positive reals.

## Main definitions

* `GaugeAnalysis.EmptyWebFlat.linkPair`: the affine map.
* `GaugeAnalysis.EmptyWebFlat.rayPoint`: the point of the sphere on a ray.

## Main results

* `GaugeAnalysis.EmptyWebFlat.mem_sharpSet_iff`, `GaugeAnalysis.EmptyWebFlat.mem_hopfArc_iff`: the link
  and the arc.
-/

open scoped ContDiff Topology
open Set InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

/-- The height of the centre of the rays. -/
def centre (r : ℝ) : ℝ := (1 - 3 * r ^ 2 / 64) / (1 + 3 * r ^ 2 / 64)

/-- The slope of the two planes. -/
def slant (r : ℝ) : ℝ := r / (4 * (1 + 3 * r ^ 2 / 64))

theorem centre_sq_lt_one {r : ℝ} (hr : 0 < r) : centre r ^ 2 < 1 := by
  rw [centre, div_pow, div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos hr]

theorem slant_pos {r : ℝ} (hr : 0 < r) : 0 < slant r := by
  unfold slant
  positivity

/-- The affine map to pairs of complex numbers. -/
def linkPair (r : ℝ) (p : Four) : ℂ × ℂ :=
  (⟨p 3 - centre r - slant r * p 0, -p 2⟩, ⟨centre r - p 3 - slant r * p 0, -p 1⟩)

/-- The direction of the ray of a pair. -/
def rayDir (r : ℝ) (v : ℂ × ℂ) : Four :=
  WithLp.toLp 2 ![-(v.1.re + v.2.re) / (2 * slant r), -v.2.im, -v.1.im, (v.1.re - v.2.re) / 2]

/-- The radicand of the quadratic equation of the ray. -/
def rayDisc (r : ℝ) (v : ℂ × ℂ) : ℝ :=
  centre r ^ 2 * rayDir r v 3 ^ 2 + (1 - centre r ^ 2) * ‖rayDir r v‖ ^ 2

/-- The distance along the ray to the sphere, in units of its direction. -/
def rayTime (r : ℝ) (v : ℂ × ℂ) : ℝ :=
  (Real.sqrt (rayDisc r v) - centre r * rayDir r v 3) / ‖rayDir r v‖ ^ 2

/-- The point of the ray at that distance. -/
def rayValue (r : ℝ) (v : ℂ × ℂ) : Four :=
  WithLp.toLp 2 fun k => ![0, 0, 0, centre r] k + rayTime r v * rayDir r v k

variable {r : ℝ}

theorem rayDir_ne_zero (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) : rayDir r v ≠ 0 := by
  intro h
  refine hv ?_
  have e := fun k => congrArg (fun p : Four => p k) h
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [rayDir, (slant_pos hr).ne'] at e0 e1 e2 e3
  refine Prod.ext (Complex.ext ?_ e2) (Complex.ext ?_ e1) <;> simp <;> linarith

theorem rayDir_norm_sq_pos (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < ‖rayDir r v‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.2 (rayDir_ne_zero hr hv))

theorem rayDisc_pos (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < rayDisc r v :=
  add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos (sub_pos.2 (centre_sq_lt_one hr)) (rayDir_norm_sq_pos hr hv))

theorem rayTime_pos (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < rayTime r v := by
  have h1 := rayDir_norm_sq_pos hr hv
  refine div_pos ?_ h1
  have h := Real.sq_sqrt (rayDisc_pos hr hv).le
  have h2 : (centre r * rayDir r v 3) ^ 2 < Real.sqrt (rayDisc r v) ^ 2 := by
    rw [h, rayDisc, mul_pow]
    linarith [mul_pos (sub_pos.2 (centre_sq_lt_one hr)) h1]
  linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq h2 (Real.sqrt_nonneg _))).2]

theorem sum_sq_rayValue (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) : ‖rayValue r v‖ = 1 := by
  have h1 := rayDir_norm_sq_pos hr hv
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  have ht : rayTime r v * ‖rayDir r v‖ ^ 2 + centre r * rayDir r v 3 =
      Real.sqrt (rayDisc r v) := by
    rw [rayTime, div_mul_cancel₀ _ h1.ne']
    ring
  have hs : (rayTime r v * ‖rayDir r v‖ ^ 2 + centre r * rayDir r v 3) ^ 2 = rayDisc r v := by
    rw [ht, Real.sq_sqrt (rayDisc_pos hr hv).le]
  have hn : ‖rayDir r v‖ ^ 2 = rayDir r v 0 ^ 2 + rayDir r v 1 ^ 2 + rayDir r v 2 ^ 2 +
      rayDir r v 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  refine mul_right_cancel₀ h1.ne' ?_
  simp only [rayValue, rayDisc] at *
  simp
  linear_combination hs - rayTime r v ^ 2 * ‖rayDir r v‖ ^ 2 * hn

open Classical in
/-- The point of the sphere on the ray of a pair. -/
def rayPoint (r : ℝ) (v : ℂ × ℂ) : ThreeSphere :=
  if h : ‖rayValue r v‖ = 1 then ⟨rayValue r v, mem_sphere_zero_iff_norm.2 h⟩ else fromInfinity 0

theorem coe_rayPoint (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) :
    (rayPoint r v : Four) = rayValue r v := by
  rw [rayPoint, dif_pos (sum_sq_rayValue hr hv)]

/-- The pair of the point on a ray is a positive multiple of the pair. -/
theorem linkPair_rayPoint (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) :
    linkPair r (rayPoint r v) = rayTime r v • v := by
  rw [coe_rayPoint hr hv]
  have hs := (slant_pos hr).ne'
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [linkPair, rayValue, rayDir] <;> field_simp <;> ring

theorem rayDir_linkPair (hr : 0 < r) (p : Four) :
    rayDir r (linkPair r p) = WithLp.toLp 2 fun k => p k - ![0, 0, 0, centre r] k := by
  have hs := (slant_pos hr).ne'
  refine four_ext fun k => ?_
  fin_cases k <;> simp [rayDir, linkPair] <;> field_simp <;> ring

theorem linkPair_ne_zero (hr : 0 < r) (p : ThreeSphere) : linkPair r p ≠ 0 := by
  intro h
  have e := rayDir_linkPair hr (p : Four)
  rw [h] at e
  have hk := fun k => congrArg (fun q : Four => q k) e
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  simp [rayDir] at h0 h1 h2 h3
  have := sum_sq p
  rw [← h0, ← h1, ← h2, show (p : Four) 3 = centre r by linarith] at this
  linarith [centre_sq_lt_one hr]

/-- Each point lies on the ray of its pair, at distance one. -/
theorem rayPoint_linkPair (hr : 0 < r) (p : ThreeSphere) : rayPoint r (linkPair r p) = p := by
  have hv := linkPair_ne_zero hr p
  have hd := rayDir_linkPair hr (p : Four)
  have hp := sum_sq p
  set c := centre r
  have hn : ‖rayDir r (linkPair r p)‖ ^ 2 = 1 - 2 * c * (p : Four) 3 + c ^ 2 := by
    rw [hd, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp
    linear_combination hp
  have h3 : rayDir r (linkPair r p) 3 = (p : Four) 3 - c := by rw [hd]; simp
  have hp3 : (p : Four) 3 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((p : Four) 0), sq_nonneg ((p : Four) 1), sq_nonneg ((p : Four) 2)]
  have hnn : 0 ≤ 1 - c * (p : Four) 3 := by
    nlinarith [sq_nonneg (c - (p : Four) 3), centre_sq_lt_one hr]
  have hdisc : rayDisc r (linkPair r p) = (1 - c * (p : Four) 3) ^ 2 := by
    rw [rayDisc, hn, h3]
    ring
  have ht : rayTime r (linkPair r p) = 1 := by
    rw [rayTime, hdisc, Real.sqrt_sq hnn, h3, div_eq_one_iff_eq (rayDir_norm_sq_pos hr hv).ne', hn]
    ring
  refine Subtype.ext ((coe_rayPoint hr hv).trans (four_ext fun k => ?_))
  simp [rayValue, ht, hd, c]

/-- The point depends only on the ray. -/
theorem rayPoint_smul (hr : 0 < r) {v : ℂ × ℂ} (hv : v ≠ 0) {l : ℝ} (hl : 0 < l) :
    rayPoint r (l • v) = rayPoint r v := by
  have hd : rayDir r (l • v) = l • rayDir r v := four_ext fun k => by
    fin_cases k <;> simp [rayDir] <;> ring
  have hdisc : rayDisc r (l • v) = l ^ 2 * rayDisc r v := by
    simp only [rayDisc, hd, norm_smul, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos hl]
    ring
  have ht : rayTime r (l • v) = rayTime r v / l := by
    simp only [rayTime, hdisc, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le, hd, norm_smul,
      PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hl]
    field_simp
  refine Subtype.ext ?_
  rw [coe_rayPoint hr (smul_ne_zero hl.ne' hv), coe_rayPoint hr hv]
  refine four_ext fun k => ?_
  simp [rayValue, ht, hd]
  field_simp

/-- Two pairs have one point exactly when they lie on one ray. -/
theorem rayPoint_eq_iff (hr : 0 < r) {v v' : ℂ × ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    rayPoint r v = rayPoint r v' ↔ ∃ l : ℝ, 0 < l ∧ v' = l • v := by
  constructor
  · intro h
    refine ⟨rayTime r v / rayTime r v', div_pos (rayTime_pos hr hv) (rayTime_pos hr hv'), ?_⟩
    have e := (linkPair_rayPoint hr hv).symm.trans (h ▸ linkPair_rayPoint hr hv')
    rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ (rayTime_pos hr hv').ne']
  · rintro ⟨l, hl, rfl⟩
    exact (rayPoint_smul hr hv hl).symm

theorem contDiff_linkPair (r : ℝ) : ContDiff ℝ ∞ (linkPair r) := by
  have c : ∀ k : Fin 4, ContDiff ℝ ∞ fun p : Four => p k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)
  have hmk : ∀ {a b : Four → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun p => (⟨a p, b p⟩ : ℂ) := fun ha hb =>
    Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
  exact (hmk (((c 3).sub contDiff_const).sub (contDiff_const.mul (c 0))) (c 2).neg).prodMk
    (hmk ((contDiff_const.sub (c 3)).sub (contDiff_const.mul (c 0))) (c 1).neg)

theorem contDiffOn_rayValue (hr : 0 < r) : ContDiffOn ℝ ∞ (rayValue r) {v | v ≠ 0} := by
  have hre1 : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him1 : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hre2 : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him2 : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hd : ∀ k, ContDiff ℝ ∞ fun v : ℂ × ℂ => rayDir r v k := by
    intro k
    fin_cases k
    · exact (hre1.add hre2).neg.div_const _
    · exact him2.neg
    · exact him1.neg
    · exact (hre1.sub hre2).div_const _
  have hdir : ContDiff ℝ ∞ (rayDir r) := contDiff_euclidean.2 hd
  have hn := hdir.norm_sq ℝ
  have hdisc : ContDiff ℝ ∞ (rayDisc r) :=
    (contDiff_const.mul ((hd 3).pow 2)).add (contDiff_const.mul hn)
  have ht : ContDiffOn ℝ ∞ (rayTime r) {v | v ≠ 0} :=
    ((hdisc.contDiffOn.sqrt fun v hv => (rayDisc_pos hr hv).ne').sub
      (contDiff_const.mul (hd 3)).contDiffOn).div hn.contDiffOn
        fun v hv => (rayDir_norm_sq_pos hr hv).ne'
  exact contDiffOn_euclidean.2 fun k => contDiffOn_const.add (ht.mul (hd k).contDiffOn)

/-! ### The link and the arc -/

theorem fromInfinity_injective : Function.Injective fromInfinity :=
  WebAtlas.signedPoint_false ▸ WebAtlas.signedPoint_injective _

theorem continuous_fromInfinity : Continuous fromInfinity :=
  WebAtlas.signedPoint_false ▸ continuous_signedPoint _

theorem linkPair_fromInfinity (r : ℝ) (y : Space) :
    linkPair r (fromInfinity y) = (2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2))) •
      ((⟨-(‖y‖ ^ 2 + r * y 0 / 4 - 3 * r ^ 2 / 64), (1 + 3 * r ^ 2 / 64) * y 2⟩ : ℂ),
        (⟨‖y‖ ^ 2 - r * y 0 / 4 - 3 * r ^ 2 / 64, -((1 + 3 * r ^ 2 / 64) * y 1)⟩ : ℂ)) := by
  have h1 : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + 3 * r ^ 2 / 64 ≠ 0 := by positivity
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    simp [linkPair, fromInfinity, centre, slant] <;> field_simp <;> ring

theorem linkPair_south (r : ℝ) {p : ThreeSphere} (hp : ∀ y, fromInfinity y ≠ p) :
    linkPair r p = (⟨-1 - centre r, 0⟩, ⟨centre r + 1, 0⟩) := by
  have hs := sum_sq p
  have h3 : (p : Four) 3 = -1 := by
    by_contra hne
    have hlt : ((standardSigns false 3 : ℤ) : ℝ) * (p : Four) 3 < 1 := by
      have : -1 < (p : Four) 3 := lt_of_le_of_ne (by
        nlinarith [sq_nonneg ((p : Four) 0), sq_nonneg ((p : Four) 1), sq_nonneg ((p : Four) 2)])
        (Ne.symm hne)
      simp [standardSigns]
      linarith
    exact hp _ (WebAtlas.signedPoint_false ▸ signedPoint_coords _ hlt)
  rw [h3] at hs
  obtain ⟨h0, h1, h2⟩ : (p : Four) 0 = 0 ∧ (p : Four) 1 = 0 ∧ (p : Four) 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ((p : Four) 0), sq_nonneg ((p : Four) 1),
      sq_nonneg ((p : Four) 2)]
  simp only [linkPair, h0, h1, h2, h3, mul_zero, sub_zero, neg_zero, sub_neg_eq_add]

/-- The Hopf link at infinity is where one component vanishes. -/
theorem mem_sharpSet_iff (hr : 0 < r) (p : ThreeSphere) :
    p ∈ sharpSet Web.empty r ↔ (linkPair r p).1 = 0 ∨ (linkPair r p).2 = 0 := by
  rw [sharpSet, show (Web.empty).carrier = ∅ by simp [Web.empty], image_empty, empty_union]
  by_cases hp : ∀ y, fromInfinity y ≠ p
  · rw [linkPair_south r hp]
    refine iff_of_false (fun ⟨y, _, e⟩ => hp y e) ?_
    have := centre_sq_lt_one hr
    simp [Complex.ext_iff]
    constructor <;> intro h <;> nlinarith
  push Not at hp
  obtain ⟨y, rfl⟩ := hp
  rw [fromInfinity_injective.mem_set_image, linkPair_fromInfinity,
    Prod.smul_fst, Prod.smul_snd, smul_eq_zero,
    smul_eq_zero]
  have hc : (2 : ℝ) / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)) ≠ 0 := by positivity
  have hk : (1 : ℝ) + 3 * r ^ 2 / 64 ≠ 0 := by positivity
  have hn := norm_sq_space y
  simp only [hc, false_or, Complex.ext_iff, Complex.zero_re, Complex.zero_im, neg_eq_zero,
    mul_eq_zero, hk, hopfLink, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨by rw [hn, h]; linarith, h⟩
    · exact Or.inr ⟨by rw [hn, h]; linarith, h⟩
  · rintro (⟨h', h⟩ | ⟨h', h⟩) <;> rw [hn, h] at h'
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩

/-- Off the link the arc is where both components are positive reals. -/
theorem mem_hopfArc_iff (hr : 0 < r) {y : Space} (hy : fromInfinity y ∉ sharpSet Web.empty r) :
    fromInfinity y ∈ hopfArc r ↔ (y 1 = 0 ∧ y 2 = 0 ∧
      0 < (linkPair r (fromInfinity y)).1.re ∧ 0 < (linkPair r (fromInfinity y)).2.re) := by
  have hc : (0 : ℝ) < 2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)) := by positivity
  have hk : (1 : ℝ) + 3 * r ^ 2 / 64 ≠ 0 := by positivity
  have hn := norm_sq_space y
  rw [mem_sharpSet_iff hr, linkPair_fromInfinity] at hy
  rw [hopfArc, fromInfinity_injective.mem_set_image, linkPair_fromInfinity]
  simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, smul_eq_mul, mul_pos_iff_of_pos_left hc,
    hopfSegment, mem_ofPred_eq, neg_pos]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [hn, h1, h2]
  constructor
  · rintro ⟨ha, hb⟩
    have h3 : -(3 * r / 8) < y 0 := lt_of_le_of_ne ha fun h => hy <| Or.inl <| by
      rw [Prod.smul_fst, smul_eq_zero]
      right
      apply Complex.ext <;> simp [hn, h1, h2, ← h]
      ring
    have h4 : y 0 < -(r / 8) := lt_of_le_of_ne hb fun h => hy <| Or.inr <| by
      rw [Prod.smul_snd, smul_eq_zero]
      right
      apply Complex.ext <;> simp [hn, h1, h2, h]
      ring
    constructor <;> nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h4)]
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra h
      nlinarith [not_le.1 h]
    · by_contra h
      rcases le_total (y 0) (r / 8) with h' | h' <;> nlinarith [not_le.1 h]

end GaugeAnalysis.EmptyWebFlat

end
