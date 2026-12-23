/-
The surgery along a capped tube and the solid torus of the side of the cap.
-/
import Canon.Lemmas.Knot.Solvable.CapTube
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.DehnSurgeryManifold

/-!
# The side of the cap in the surgery

The surgery along the framing of a tube is the exterior with a solid torus glued to it, the disc
coordinate `e^{it}` over the parameter `t`.  For a capped tube the side `σ` of the exterior and
the half `σ Re ≥ 0` of the glued solid torus make up a solid torus, with an explicit parameter
that is an open embedding of `S¹ × ℂ` and does not depend on the tube on the dividing torus.

## Main results

* `Knot.Tube.isDehnSurgery_zeroSurgerySpace`: the glued space is the surgery.
* `Knot.CappedTube.IsCapped.solidTorus`, `Knot.CappedTube.IsCapped.isOpenEmbedding_solidTorus`.
* `Knot.CappedTube.IsCapped.image_solidTorus_ball`: its complement is the other side.
-/

open Set Metric Real Topology Manifold3
open scoped Manifold ComplexConjugate

noncomputable section

namespace Knot

open CappedTube (Sphere₃)

namespace Tube

variable {L : Link (𝓡 3) Sphere₃ 1} (T : Tube L)

/-- The boundary torus, by the parameter of the core and the point of the meridian circle. -/
def framingTorus (x : Circle × Circle) : T.exterior :=
  ⟨T.solidTorusMap 0 (SolidTorusExtension.circleToDisc x.2, x.1),
    T.apply_mem_exterior_iff.2 (Circle.norm_coe x.2).ge⟩

theorem framingTorus_exp (t : ℝ) (v : Circle) :
    (T.framingTorus (Circle.exp t, v) : Sphere₃) = T 0 (t, (v : ℂ)) :=
  T.solidTorusMap_exp 0 _ t

theorem isClosedEmbedding_framingTorus : IsClosedEmbedding T.framingTorus := by
  have hd : Continuous (SolidTorusExtension.circleToDisc) :=
    continuous_subtype_val.subtype_mk _
  refine Continuous.isClosedEmbedding ?_ fun x y h => ?_
  · exact ((T.continuous_solidTorusMap 0).comp
      ((hd.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
  · have := T.injective_solidTorusMap 0 (congrArg Subtype.val h)
    exact Prod.ext (congrArg Prod.snd this)
      (Circle.ext (congrArg (fun z => ((z : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)) this))

theorem range_framingTorus : range T.framingTorus = Subtype.val ⁻¹' T.boundaryTorus 0 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe x.2⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩
    exact ⟨(Circle.exp t, ⟨w, hw⟩), Subtype.ext ((T.framingTorus_exp t ⟨w, hw⟩).trans h)⟩

/-- The surgery along the framing of a tube, as a glued space. -/
abbrev ZeroSurgerySpace : Type := GluedSpace T.framingTorus torusToSolidTorus

/-- The exterior in the surgery. -/
def toSurgery : C(T.exterior, T.ZeroSurgerySpace) :=
  ⟨GluedSpace.inl _ _, GluedSpace.continuous_inl⟩

/-- The glued solid torus in the surgery. -/
def newTorus : C(closedBall (0 : ℂ) 1 × Circle, T.ZeroSurgerySpace) :=
  ⟨GluedSpace.inr _ _, GluedSpace.continuous_inr⟩

theorem isClosedEmbedding_torusToSolidTorus : IsClosedEmbedding torusToSolidTorus :=
  ⟨isEmbedding_torusToSolidTorus, by
    rw [range_torusToSolidTorus]
    exact isClosed_eq (by fun_prop) continuous_const⟩

/-- **The glued space is the surgery along the framing of the tube.** -/
theorem isDehnSurgery_zeroSurgerySpace :
    IsDehnSurgery T (fun _ => 0) (fun _ => 1) T.ZeroSurgerySpace := by
  refine (isDehnSurgery_iff_nonempty_homeomorph_gluedSpace T 0 1 T.framingTorus
    T.isClosedEmbedding_framingTorus.isEmbedding T.range_framingTorus (fun u => ?_) _).2
    ⟨Homeomorph.refl _⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
  rw [T.framingTorus_exp, tubeCurve_exp]
  simp

instance : CompactSpace T.ZeroSurgerySpace :=
  T.isDehnSurgery_zeroSurgerySpace.compactSpace_and_t2Space.1

instance : T2Space T.ZeroSurgerySpace :=
  T.isDehnSurgery_zeroSurgerySpace.compactSpace_and_t2Space.2

theorem isClosedEmbedding_toSurgery : IsClosedEmbedding T.toSurgery :=
  GluedSpace.isClosedEmbedding_inl T.isClosedEmbedding_framingTorus
    isClosedEmbedding_torusToSolidTorus

theorem isClosedEmbedding_newTorus : IsClosedEmbedding T.newTorus :=
  GluedSpace.isClosedEmbedding_inr T.isClosedEmbedding_framingTorus
    isClosedEmbedding_torusToSolidTorus

theorem surgery_cases (m : T.ZeroSurgerySpace) :
    (∃ x, T.toSurgery x = m) ∨ ∃ p, T.newTorus p = m :=
  (GluedSpace.exists_inl_or_inr m).imp (fun ⟨x, h⟩ => ⟨x, h.symm⟩) fun ⟨x, h⟩ => ⟨x, h.symm⟩

/-- The seam of the surgery. -/
theorem toSurgery_eq_newTorus_iff {x : T.exterior} {p : closedBall (0 : ℂ) 1 × Circle} :
    T.toSurgery x = T.newTorus p ↔
      ∃ t : ℝ, (x : Sphere₃) = T 0 (t, (p.2 : ℂ)) ∧ (p.1 : ℂ) = Complex.exp (t * Complex.I) := by
  change GluedSpace.inl _ _ x = GluedSpace.inr _ _ p ↔ _
  rw [GluedSpace.inl_eq_inr_iff T.isClosedEmbedding_framingTorus.injective
    isClosedEmbedding_torusToSolidTorus.injective]
  constructor
  · rintro ⟨⟨a, b⟩, rfl, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = a := ⟨_, Circle.exp_arg a⟩
    exact ⟨t, T.framingTorus_exp t b, Circle.coe_exp t⟩
  · rintro ⟨t, hx, hp⟩
    refine ⟨(Circle.exp t, p.2), Subtype.ext (hx.trans (T.framingTorus_exp t p.2).symm), ?_⟩
    exact Prod.ext (Subtype.ext (hp.trans (Circle.coe_exp t).symm)) rfl

end Tube

namespace CappedTube

open SphereTube

variable {σ ε c δ r : ℝ} {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L}

/-- A number of modulus one is an exponential. -/
theorem exists_eq_exp_of_norm_eq_one {v : ℂ} (h : ‖v‖ = 1) :
    ∃ t : ℝ, v = Complex.exp (t * Complex.I) := by
  refine ⟨Complex.arg v, ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v, h, Complex.ofReal_one, one_mul]

/-- The caps that are allowed: they reach less far than the gap. -/
def IsCapRadius (ε δ r : ℝ) : Prop := 1 ≤ r ∧ (radius ε + 1) * (r ^ 2 - 1) ≤ δ

/-- The part of a cap in the exterior. -/
def capExterior (T : Tube L) (σ ε δ r : ℝ) : Set T.exterior :=
  {x | -δ < σ * x.1.1 0 ∧
    ‖(↑(radius ε * ‖wCoord x.1.1‖) : ℂ) - mirror σ (zCoord x.1.1)‖ <
      r * ‖(↑(radius ε * ‖wCoord x.1.1‖) : ℂ) + mirror σ (zCoord x.1.1)‖}

/-- The part of a cap in the glued solid torus. -/
def capTorus (σ r : ℝ) : Set (closedBall (0 : ℂ) 1 × Circle) :=
  {p | ‖1 - mirror σ (p.1 : ℂ)‖ < r * ‖1 + mirror σ (p.1 : ℂ)‖}

/-- A cap in the surgery. -/
def capSet (T : Tube L) (σ ε δ r : ℝ) : Set T.ZeroSurgerySpace :=
  T.toSurgery '' capExterior T σ ε δ r ∪ T.newTorus '' capTorus σ r

theorem zCoord_continuous : Continuous fun x : Sphere₃ => zCoord x.1 :=
  differentiable_zCoord.continuous.comp continuous_subtype_val

theorem wCoord_continuous : Continuous fun x : Sphere₃ => wCoord x.1 :=
  differentiable_wCoord.continuous.comp continuous_subtype_val

theorem isOpen_capExterior : IsOpen (capExterior T σ ε δ r) := by
  have hz : Continuous fun x : T.exterior => mirror σ (zCoord x.1.1) :=
    (continuous_mirror σ).comp (zCoord_continuous.comp continuous_subtype_val)
  have hw : Continuous fun x : T.exterior => (↑(radius ε * ‖wCoord x.1.1‖) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (wCoord_continuous.comp continuous_subtype_val).norm)
  exact (isOpen_lt continuous_const (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
    (continuous_subtype_val.comp continuous_subtype_val)))).inter
    (isOpen_lt (hw.sub hz).norm (continuous_const.mul (hw.add hz).norm))

theorem isOpen_capTorus : IsOpen (capTorus σ r) := by
  have h : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => mirror σ (p.1 : ℂ) :=
    (continuous_mirror σ).comp (by fun_prop)
  exact isOpen_lt (continuous_const.sub h).norm (continuous_const.mul (continuous_const.add h).norm)

namespace IsCapped

variable (hT : IsCapped σ ε c T)
include hT

theorem radius_mul_le (hr : IsCapRadius ε δ r) :
    radius ε * (r ^ 2 - 1) ≤ δ ∧ r ^ 2 - 1 ≤ δ := by
  have h : (0 : ℝ) ≤ r ^ 2 - 1 := by nlinarith [hr.1]
  exact ⟨by nlinarith [hr.2], by nlinarith [hr.2, hT.one_le_radius]⟩

/-- A point of the half disc of coordinates lies in the exterior, beyond the gap. -/
theorem linkPoint_mem (hδ : IsGap σ c δ T) (hr : IsCapRadius ε δ r) (φ : Circle) {v : ℂ}
    (hv : ‖v‖ ≤ 1) (h : ‖1 - v‖ < r * ‖1 + v‖) :
    -δ < σ * (linkPoint φ (radius ε • mirror σ v)).1 0 ∧
      linkPoint φ (radius ε • mirror σ v) ∈ T.exterior := by
  have hR := radius_pos hT.eps_pos
  have hgap : -δ < σ * (linkPoint φ (radius ε • mirror σ v)).1 0 := by
    set s := (√(1 + ‖radius ε • mirror σ v‖ ^ 2))⁻¹
    have hs : 0 < s := by positivity
    have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2
      (le_add_of_nonneg_right (sq_nonneg _)))
    have hre := neg_lt_re_of_norm_lt hr.1 hv h
    rw [linkPoint_apply_zero, show (radius ε • mirror σ v).re = radius ε * (σ * v.re) by
      simp [mirror], show σ * (s * (radius ε * (σ * v.re))) = s * (radius ε * v.re) by
      linear_combination s * radius ε * v.re * hT.sigma]
    have h1 : -δ < radius ε * v.re := by nlinarith [(hT.radius_mul_le hr).1]
    by_cases hp : 0 ≤ v.re
    · exact (neg_lt_zero.2 hδ.pos).trans_le (by positivity)
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1)
        (mul_nonneg hR.le (neg_nonneg.2 (le_of_not_ge hp)))]
  refine ⟨hgap, (hT.mem_exterior_iff_of_gap hδ hgap).2 ?_⟩
  rw [zCoord_linkPoint, wCoord_linkPoint, norm_smul, norm_smul, norm_smul, Circle.norm_coe,
    norm_mirror hT.sigma, mul_one, Real.norm_eq_abs (radius ε), abs_of_pos hR]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR.le hv) (norm_nonneg _)).trans_eq
    (mul_comm _ _)

/-- The seam of a point in the coordinates of the cap. -/
theorem toSurgery_linkPoint_eq_newTorus (hδ : IsGap σ c δ T) (hr : IsCapRadius ε δ r) (φ : Circle)
    {v : ℂ} (hv : ‖v‖ = 1) (h : ‖1 - v‖ < r * ‖1 + v‖) :
    T.toSurgery ⟨linkPoint φ (radius ε • mirror σ v), (hT.linkPoint_mem hδ hr φ hv.le h).2⟩ =
      T.newTorus (⟨mirror σ v, by simp [norm_mirror hT.sigma, hv]⟩, φ) := by
  obtain ⟨t, ht⟩ := exists_eq_exp_of_norm_eq_one ((norm_mirror hT.sigma v).trans hv)
  refine T.toSurgery_eq_newTorus_iff.2 ⟨t, ?_, ht⟩
  have hre := neg_lt_re_of_norm_lt hr.1 hv.le h
  have hcos : cos t = σ * v.re := by
    have := congrArg Complex.re ht
    simpa [mirror, Complex.exp_ofReal_mul_I_re] using this.symm
  rw [hT.apply_circle ?_ φ, ← ht]
  rw [hcos, ← mul_assoc, hT.sigma, one_mul]
  linarith [(hT.radius_mul_le hr).2, hδ.le, hδ.pos]

/-- The two parts of a cap agree on the seam. -/
theorem mem_capExterior_iff_mem_capTorus (hδ : IsGap σ c δ T) (hr : IsCapRadius ε δ r)
    {x : T.exterior} {p : closedBall (0 : ℂ) 1 × Circle} (h : T.toSurgery x = T.newTorus p) :
    x ∈ capExterior T σ ε δ r ↔ p ∈ capTorus σ r := by
  obtain ⟨t, hx, hp⟩ := T.toSurgery_eq_newTorus_iff.1 h
  have hp' : mirror σ (p.1 : ℂ) = mirror σ (Complex.exp (t * Complex.I)) := by rw [hp]
  have hn : ‖mirror σ (p.1 : ℂ)‖ = 1 := by
    rw [hp', norm_mirror hT.sigma, Complex.norm_exp_ofReal_mul_I]
  have hre : (mirror σ (p.1 : ℂ)).re = σ * cos t := by
    simp [hp, mirror, Complex.exp_ofReal_mul_I_re]
  by_cases ht : σ * cos t ≤ -c
  · refine iff_of_false (fun hh => ?_) fun hh => ?_
    · have := hδ.far_le t _ ht (Circle.norm_coe p.2).le
      rw [← hx] at this
      exact absurd hh.1 this.not_gt
    · have := neg_lt_re_of_norm_lt hr.1 hn.le hh
      rw [hre] at this
      linarith [(hT.radius_mul_le hr).2, hδ.le, hδ.pos]
  rw [not_le] at ht
  have hR := radius_pos hT.eps_pos
  rw [hT.apply_circle ht] at hx
  set s := (√(1 + ‖radius ε • Complex.exp (t * Complex.I)‖ ^ 2))⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s * radius ε ≤ 1 := by
    rw [hs, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, sq_abs,
      inv_mul_le_one₀ (by positivity), Real.le_sqrt hR.le (by positivity)]
    linarith
  have hz : mirror σ (zCoord x.1.1) = (↑(radius ε * s) : ℂ) * mirror σ (p.1 : ℂ) := by
    rw [hx, zCoord_linkPoint, ← hs, mirror_real_smul, mirror_real_smul, smul_smul, hp,
      Complex.real_smul, mul_comm s]
  have hw : radius ε * ‖wCoord x.1.1‖ = radius ε * s := by
    rw [hx, wCoord_linkPoint, ← hs, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos hs0]
  have hx0 : σ * x.1.1 0 = s * radius ε * (σ * cos t) := by
    rw [hx, linkPoint_apply_zero, ← hs]
    simp [Complex.exp_ofReal_mul_I_re]
    ring
  have key : ‖(↑(radius ε * ‖wCoord x.1.1‖) : ℂ) - mirror σ (zCoord x.1.1)‖ <
      r * ‖(↑(radius ε * ‖wCoord x.1.1‖) : ℂ) + mirror σ (zCoord x.1.1)‖ ↔
      p ∈ capTorus σ r := by
    rw [hw, hz, ← mul_one_sub, ← mul_one_add, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mul_pos hR hs0), mul_left_comm r,
      mul_lt_mul_iff_right₀ (mul_pos hR hs0)]
    rfl
  refine ⟨fun hh => key.1 hh.2, fun hh => ⟨?_, key.2 hh⟩⟩
  have := neg_lt_re_of_norm_lt hr.1 hn.le hh
  rw [hre] at this
  rw [hx0]
  by_cases hp0 : 0 ≤ σ * cos t
  · exact (neg_lt_zero.2 hδ.pos).trans_le (by positivity)
  · nlinarith [(hT.radius_mul_le hr).2]

theorem toSurgery_mem_capSet_iff (hδ : IsGap σ c δ T) (hr : IsCapRadius ε δ r) (x : T.exterior) :
    T.toSurgery x ∈ capSet T σ ε δ r ↔ x ∈ capExterior T σ ε δ r := by
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, h⟩ | ⟨p, hp, h⟩)
  · rwa [T.isClosedEmbedding_toSurgery.injective h] at hy
  · exact (hT.mem_capExterior_iff_mem_capTorus hδ hr h.symm).2 hp

theorem newTorus_mem_capSet_iff (hδ : IsGap σ c δ T) (hr : IsCapRadius ε δ r)
    (p : closedBall (0 : ℂ) 1 × Circle) :
    T.newTorus p ∈ capSet T σ ε δ r ↔ p ∈ capTorus σ r := by
  refine ⟨?_, fun h => Or.inr ⟨p, h, rfl⟩⟩
  rintro (⟨y, hy, h⟩ | ⟨q, hq, h⟩)
  · exact (hT.mem_capExterior_iff_mem_capTorus hδ hr h).1 hy
  · rwa [T.isClosedEmbedding_newTorus.injective h] at hq

theorem isOpen_capSet (hδ : IsGap σ c δ T) (hr : IsCapRadius ε δ r) :
    IsOpen (capSet T σ ε δ r) :=
  GluedSpace.isOpen_iff.2
    ⟨by
      rw [show GluedSpace.inl _ _ ⁻¹' capSet T σ ε δ r = capExterior T σ ε δ r from
        Set.ext (hT.toSurgery_mem_capSet_iff hδ hr)]
      exact isOpen_capExterior, by
      rw [show GluedSpace.inr _ _ ⁻¹' capSet T σ ε δ r = capTorus σ r from
        Set.ext (hT.newTorus_mem_capSet_iff hδ hr)]
      exact isOpen_capTorus⟩

/-- A chosen gap. -/
def gap : ℝ := hT.exists_gap.choose

theorem isGap_gap : IsGap σ c hT.gap T := hT.exists_gap.choose_spec

/-- The radius of the solid torus of the cap. -/
def capRadius : ℝ := √(1 + hT.gap / (radius ε + 1))

theorem one_lt_capRadius : 1 < hT.capRadius := by
  have := hT.isGap_gap.pos
  have := radius_pos hT.eps_pos
  have h : 0 < hT.gap / (radius ε + 1) := by positivity
  rw [capRadius, Real.lt_sqrt zero_le_one]
  linarith

theorem isCapRadius (hr : 1 ≤ r) (hle : r ≤ hT.capRadius) : IsCapRadius ε hT.gap r := by
  have := hT.isGap_gap.pos
  have hR := radius_pos hT.eps_pos
  refine ⟨hr, ?_⟩
  have h2 := pow_le_pow_left₀ (zero_le_one.trans hr) hle 2
  rw [capRadius, Real.sq_sqrt (by positivity), ← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)] at h2
  linarith

/-- The parameters of the solid torus of the cap. -/
abbrev CapDomain : Type := {q : Circle × ℂ // ‖q.2‖ < hT.capRadius}

theorem norm_cayley_lt (q : hT.CapDomain) (h : 0 ≤ q.1.2.re) :
    ‖1 - cayley q.1.2‖ < hT.capRadius * ‖1 + cayley q.1.2‖ := by
  have h0 := one_add_ne_zero_of_re_nonneg h
  have h1 := norm_pos_iff.2 (one_add_cayley_ne_zero h0)
  have e : ‖q.1.2‖ = ‖1 - cayley q.1.2‖ / ‖1 + cayley q.1.2‖ := by
    rw [← norm_div, ← cayley, cayley_cayley h0]
  have := q.2
  rwa [e, div_lt_iff₀ h1] at this

/-- The cap as a map: the exterior for `Re ≥ 0`, the glued solid torus otherwise. -/
def capMap (q : hT.CapDomain) : T.ZeroSurgerySpace :=
  if h : 0 ≤ q.1.2.re then
    T.toSurgery ⟨linkPoint q.1.1 (radius ε • mirror σ (cayley q.1.2)),
      (hT.linkPoint_mem hT.isGap_gap (hT.isCapRadius hT.one_lt_capRadius.le le_rfl) _
        (norm_cayley_le_one h) (hT.norm_cayley_lt q h)).2⟩
  else T.newTorus (⟨mirror σ (conj (cayley (-q.1.2))), by
    rw [mem_closedBall_zero_iff, norm_mirror hT.sigma, Complex.norm_conj]
    exact norm_cayley_le_one (by simp; linarith)⟩, q.1.1)

theorem capMap_of_nonpos (q : hT.CapDomain) (h : q.1.2.re ≤ 0) :
    hT.capMap q = T.newTorus (⟨mirror σ (conj (cayley (-q.1.2))), by
      rw [mem_closedBall_zero_iff, norm_mirror hT.sigma, Complex.norm_conj]
      exact norm_cayley_le_one (by simpa using h)⟩, q.1.1) := by
  by_cases h0 : 0 ≤ q.1.2.re
  · rw [capMap, dif_pos h0, hT.toSurgery_linkPoint_eq_newTorus hT.isGap_gap
      (hT.isCapRadius hT.one_lt_capRadius.le le_rfl) _
      (norm_cayley_of_re_eq_zero (le_antisymm h h0)) (hT.norm_cayley_lt q h0)]
    congr 3
    rw [cayley_neg (le_antisymm h h0)]
  · rw [capMap, dif_neg h0]

theorem continuous_capMap : Continuous hT.capMap := by
  have hre : Continuous fun q : hT.CapDomain => q.1.2.re := by fun_prop
  have hA : IsClosed {q : hT.CapDomain | 0 ≤ q.1.2.re} := isClosed_le continuous_const hre
  have hB : IsClosed {q : hT.CapDomain | q.1.2.re ≤ 0} := isClosed_le hre continuous_const
  rw [← continuousOn_univ, show (univ : Set hT.CapDomain) =
    {q | 0 ≤ q.1.2.re} ∪ {q | q.1.2.re ≤ 0} from
      (eq_univ_of_forall fun q : hT.CapDomain => le_total 0 q.1.2.re).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;>
    rw [continuousOn_iff_continuous_domRestrict]
  · let A := {q : hT.CapDomain // 0 ≤ q.1.2.re}
    have hc : Continuous fun q : A => cayley q.1.1.2 :=
      continuousOn_cayley.comp_continuous (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)) fun q =>
        one_add_ne_zero_of_re_nonneg q.2
    have hf : Continuous fun q : A => q.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hm : Continuous fun q : A => mirror σ (cayley q.1.1.2) := (continuous_mirror σ).comp hc
    have hs : Continuous fun q : A => radius ε • mirror σ (cayley q.1.1.2) :=
      hm.const_smul (radius ε)
    have hl : Continuous fun q : A => linkPoint q.1.1.1 (radius ε • mirror σ (cayley q.1.1.2)) :=
      continuous_linkPoint' hf hs
    have hmem : ∀ q : A,
        linkPoint q.1.1.1 (radius ε • mirror σ (cayley q.1.1.2)) ∈ T.exterior := fun q =>
      (hT.linkPoint_mem hT.isGap_gap (hT.isCapRadius hT.one_lt_capRadius.le le_rfl) _
        (norm_cayley_le_one q.2) (hT.norm_cayley_lt q.1 q.2)).2
    have hg : Continuous fun q : A => T.toSurgery ⟨_, hmem q⟩ :=
      T.toSurgery.continuous.comp (hl.subtype_mk hmem)
    refine hg.congr fun q : A => ?_
    show _ = hT.capMap q.1
    rw [capMap, dif_pos q.2]
  · let B := {q : hT.CapDomain // q.1.2.re ≤ 0}
    have hc : Continuous fun q : B => cayley (-q.1.1.2) :=
      continuousOn_cayley.comp_continuous (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)).neg fun q =>
        one_add_ne_zero_of_re_nonneg (by simpa using q.2)
    have hmem : ∀ q : B, mirror σ (conj (cayley (-q.1.1.2))) ∈ closedBall (0 : ℂ) 1 := fun q => by
      rw [mem_closedBall_zero_iff, norm_mirror hT.sigma, Complex.norm_conj]
      exact norm_cayley_le_one (by simpa using q.2)
    have hg : Continuous fun q : B => T.newTorus (⟨_, hmem q⟩, q.1.1.1) :=
      T.newTorus.continuous.comp ((((continuous_mirror σ).comp
        (Complex.continuous_conj.comp hc)).subtype_mk hmem).prodMk (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val)))
    exact hg.congr fun q : B => (hT.capMap_of_nonpos q.1 q.2).symm

theorem injective_capMap : Function.Injective hT.capMap := by
  rintro ⟨⟨φ, u⟩, hu⟩ ⟨⟨φ', u'⟩, hu'⟩ h
  have hR := (radius_pos hT.eps_pos).ne'
  have hmixed : ∀ {a b : hT.CapDomain}, 0 ≤ a.1.2.re → b.1.2.re < 0 →
      hT.capMap a ≠ hT.capMap b := fun {a b} ha hb e => by
    rw [capMap, dif_pos ha, capMap, dif_neg hb.not_ge] at e
    obtain ⟨t, -, ht⟩ := T.toSurgery_eq_newTorus_iff.1 e
    have h1 := congrArg (‖·‖) ht
    simp only [norm_mirror hT.sigma, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I] at h1
    exact (norm_cayley_lt_one (u := -b.1.2) (by simpa using hb)).ne h1
  rcases le_or_gt 0 u.re with hre | hre <;> rcases le_or_gt 0 u'.re with hre' | hre'
  · rw [capMap, dif_pos hre, capMap, dif_pos hre'] at h
    obtain ⟨rfl, hz⟩ :=
      linkPoint_injective (congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective h))
    have := congrArg (mirror σ) (smul_right_injective ℂ hR hz)
    rw [mirror_mirror hT.sigma, mirror_mirror hT.sigma] at this
    have := congrArg cayley this
    rw [cayley_cayley (one_add_ne_zero_of_re_nonneg hre),
      cayley_cayley (one_add_ne_zero_of_re_nonneg hre')] at this
    subst this
    rfl
  · exact absurd h (hmixed hre hre')
  · exact absurd h.symm (hmixed hre' hre)
  · rw [capMap, dif_neg hre.not_ge, capMap, dif_neg hre'.not_ge] at h
    have h' := T.isClosedEmbedding_newTorus.injective h
    obtain rfl : φ = φ' := congrArg Prod.snd h'
    have := congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => mirror σ (p.1 : ℂ)) h'
    simp only [mirror_mirror hT.sigma] at this
    have := congrArg cayley ((starRingEnd ℂ).injective this)
    rw [cayley_cayley (one_add_ne_zero_of_re_nonneg (by simp; linarith)),
      cayley_cayley (one_add_ne_zero_of_re_nonneg (by simp; linarith))] at this
    obtain rfl := neg_injective this
    rfl

/-- The cap of a radius is the image of the disc of that radius. -/
theorem image_capMap (hr : 1 ≤ r) (hle : r ≤ hT.capRadius) :
    hT.capMap '' {q | ‖q.1.2‖ < r} = capSet T σ ε hT.gap r := by
  have hR := radius_pos hT.eps_pos
  have hrad := hT.isCapRadius hr hle
  have hcay : ∀ {v : ℂ}, 1 + v ≠ 0 → (‖cayley v‖ < r ↔ ‖1 - v‖ < r * ‖1 + v‖) := fun {v} hv => by
    rw [cayley, norm_div, div_lt_iff₀ (norm_pos_iff.2 hv)]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨φ, u⟩, hu⟩, hlt, rfl⟩
    change ‖u‖ < r at hlt
    rcases le_or_gt 0 u.re with hre | hre
    · rw [capMap, dif_pos hre]
      have h0 := one_add_ne_zero_of_re_nonneg hre
      have hv : ‖1 - cayley u‖ < r * ‖1 + cayley u‖ :=
        (hcay (one_add_cayley_ne_zero h0)).1 (by rwa [cayley_cayley h0])
      refine Or.inl ⟨_, ⟨(hT.linkPoint_mem hT.isGap_gap hrad φ (norm_cayley_le_one hre) hv).1,
        ?_⟩, rfl⟩
      set s := (√(1 + ‖radius ε • mirror σ (cayley u)‖ ^ 2))⁻¹ with hsdef
      have hs : 0 < s := by positivity
      simp only [zCoord_linkPoint, wCoord_linkPoint, ← hsdef, mirror_real_smul,
        mirror_mirror hT.sigma, smul_smul]
      rw [norm_smul s, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hs,
        Complex.real_smul, mul_comm (radius ε) s, ← mul_one_sub, ← mul_one_add, norm_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hs hR), mul_left_comm r]
      exact mul_lt_mul_of_pos_left hv (mul_pos hs hR)
    · rw [hT.capMap_of_nonpos _ hre.le]
      have h0 : 1 + -u ≠ 0 := one_add_ne_zero_of_re_nonneg (by simp; linarith)
      have hv : ‖1 - cayley (-u)‖ < r * ‖1 + cayley (-u)‖ :=
        (hcay (one_add_cayley_ne_zero h0)).1 (by rwa [cayley_cayley h0, norm_neg])
      refine Or.inr ⟨_, ?_, rfl⟩
      show ‖1 - mirror σ (mirror σ _)‖ < r * ‖1 + mirror σ (mirror σ _)‖
      rwa [mirror_mirror hT.sigma, ← map_one (starRingEnd ℂ), ← map_sub, ← map_add,
        Complex.norm_conj, Complex.norm_conj]
  · rintro _ (⟨x, hx, rfl⟩ | ⟨⟨w, φ⟩, hw, rfl⟩)
    · obtain ⟨hgap, hlt⟩ := hx
      have hw0 := hT.wCoord_ne_zero hT.isGap_gap hgap x.2
      have hext := (hT.mem_exterior_iff_of_gap hT.isGap_gap hgap).1 x.2
      obtain ⟨φ, hφ⟩ := exists_eq_linkPoint hw0
      have hn : 0 < ‖wCoord x.1.1‖ := norm_pos_iff.2 hw0
      set v := mirror σ ((radius ε * ‖wCoord x.1.1‖)⁻¹ • zCoord x.1.1) with hvdef
      have hz : mirror σ (zCoord x.1.1) = (↑(radius ε * ‖wCoord x.1.1‖) : ℂ) * v := by
        rw [hvdef, mirror_real_smul, ← Complex.real_smul, smul_smul,
          mul_inv_cancel₀ (by positivity), one_smul]
      have hv1 : ‖v‖ ≤ 1 := by
        rw [hvdef, norm_mirror hT.sigma, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
        exact hext
      rw [hz, ← mul_one_sub, ← mul_one_add, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (mul_pos hR hn), mul_left_comm r,
        mul_lt_mul_iff_right₀ (mul_pos hR hn)] at hlt
      have h0 : 1 + v ≠ 0 := fun e => by
        rw [e, norm_zero, mul_zero] at hlt
        exact (norm_nonneg _).not_gt hlt
      have hu : ‖cayley v‖ < r := (hcay h0).2 hlt
      refine ⟨⟨(φ, cayley v), hu.trans_le hle⟩, hu, ?_⟩
      rw [capMap, dif_pos (re_cayley_nonneg_of_norm_le hv1)]
      refine congrArg T.toSurgery (Subtype.ext ?_)
      show linkPoint φ (radius ε • mirror σ (cayley (cayley v))) = (x : Sphere₃)
      rw [cayley_cayley h0, hvdef, mirror_mirror hT.sigma, smul_smul,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      exact hφ.symm
    · have hn : ‖conj (mirror σ (w : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_conj, norm_mirror hT.sigma]
        exact mem_closedBall_zero_iff.1 w.2
      have hlt : ‖1 - conj (mirror σ (w : ℂ))‖ < r * ‖1 + conj (mirror σ (w : ℂ))‖ := by
        rwa [← map_one (starRingEnd ℂ), ← map_sub, ← map_add, Complex.norm_conj,
          Complex.norm_conj]
      have h0 : 1 + conj (mirror σ (w : ℂ)) ≠ 0 := fun e => by
        rw [e, norm_zero, mul_zero] at hlt
        exact (norm_nonneg _).not_gt hlt
      have hu : ‖-cayley (conj (mirror σ (w : ℂ)))‖ < r := by
        rw [norm_neg]
        exact (hcay h0).2 hlt
      refine ⟨⟨(φ, -cayley (conj (mirror σ (w : ℂ)))), hu.trans_le hle⟩, hu, ?_⟩
      rw [hT.capMap_of_nonpos _ (by simpa using re_cayley_nonneg_of_norm_le hn)]
      refine congrArg T.newTorus (Prod.ext (Subtype.ext ?_) rfl)
      simp only [neg_neg, cayley_cayley h0, Complex.conj_conj, mirror_mirror hT.sigma]

/-- The radial map of the plane into the disc of the cap; it fixes the unit circle. -/
def stretch (y : ℂ) : ℂ :=
  (hT.capRadius / √(‖y‖ ^ 2 + (hT.capRadius ^ 2 - 1))) • y

theorem norm_stretch (y : ℂ) :
    ‖hT.stretch y‖ = hT.capRadius * ‖y‖ / √(‖y‖ ^ 2 + (hT.capRadius ^ 2 - 1)) := by
  rw [stretch, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
    (zero_le_one.trans hT.one_lt_capRadius.le) (Real.sqrt_nonneg _)), div_mul_eq_mul_div]

theorem norm_stretch_lt (y : ℂ) : ‖hT.stretch y‖ < hT.capRadius := by
  have h1 := hT.one_lt_capRadius
  have h2 : (0 : ℝ) < hT.capRadius ^ 2 - 1 := by nlinarith
  rw [hT.norm_stretch, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left ((Real.lt_sqrt (norm_nonneg y)).2 (by linarith)) (by linarith)

theorem stretch_of_norm_eq_one {y : ℂ} (h : ‖y‖ = 1) : hT.stretch y = y := by
  rw [stretch, h, one_pow, add_sub_cancel,
    Real.sqrt_sq (zero_le_one.trans hT.one_lt_capRadius.le),
    div_self (zero_lt_one.trans hT.one_lt_capRadius).ne', one_smul]

/-- The radial map as a homeomorphism onto the disc of the cap. -/
def stretchHomeomorph : Circle × ℂ ≃ₜ hT.CapDomain where
  toFun q := ⟨(q.1, hT.stretch q.2), hT.norm_stretch_lt q.2⟩
  invFun q := (q.1.1, (√(hT.capRadius ^ 2 - 1) / √(hT.capRadius ^ 2 - ‖q.1.2‖ ^ 2)) • q.1.2)
  left_inv q := by
    have h1 := hT.one_lt_capRadius
    have h2 : (0 : ℝ) < hT.capRadius ^ 2 - 1 := by nlinarith
    refine Prod.ext rfl ?_
    have hs : hT.capRadius ^ 2 - ‖hT.stretch q.2‖ ^ 2 =
        hT.capRadius ^ 2 * (hT.capRadius ^ 2 - 1) / (‖q.2‖ ^ 2 + (hT.capRadius ^ 2 - 1)) := by
      rw [hT.norm_stretch, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    show (√(hT.capRadius ^ 2 - 1) / √(hT.capRadius ^ 2 - ‖hT.stretch q.2‖ ^ 2)) •
      hT.stretch q.2 = q.2
    rw [hs, stretch, smul_smul, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (zero_le_one.trans h1.le)]
    have := Real.sqrt_pos.2 h2
    field_simp
    exact one_smul ℝ q.2
  right_inv q := by
    have h1 := hT.one_lt_capRadius
    have h2 : (0 : ℝ) < hT.capRadius ^ 2 - 1 := by nlinarith
    have h3 : (0 : ℝ) < hT.capRadius ^ 2 - ‖q.1.2‖ ^ 2 := by
      have := q.2
      nlinarith [norm_nonneg q.1.2]
    refine Subtype.ext (Prod.ext rfl ?_)
    show hT.stretch ((√(hT.capRadius ^ 2 - 1) / √(hT.capRadius ^ 2 - ‖q.1.2‖ ^ 2)) • q.1.2) =
      q.1.2
    rw [stretch, norm_smul, smul_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow,
      div_pow, Real.sq_sqrt h2.le, Real.sq_sqrt h3.le,
      show (hT.capRadius ^ 2 - 1) / (hT.capRadius ^ 2 - ‖q.1.2‖ ^ 2) * ‖q.1.2‖ ^ 2 +
          (hT.capRadius ^ 2 - 1) =
        hT.capRadius ^ 2 * (hT.capRadius ^ 2 - 1) / (hT.capRadius ^ 2 - ‖q.1.2‖ ^ 2) by
        field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (zero_le_one.trans h1.le)]
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 h3
    field_simp
    exact one_smul ℝ q.1.2
  continuous_toFun := by
    have h2 : (0 : ℝ) < hT.capRadius ^ 2 - 1 := by nlinarith [hT.one_lt_capRadius]
    refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    exact (continuous_const.div
      (Real.continuous_sqrt.comp ((continuous_snd.norm.pow 2).add continuous_const))
      fun q : Circle × ℂ => (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) h2)).ne').smul
      continuous_snd
  continuous_invFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    have hy : Continuous fun q : hT.CapDomain => q.1.2 :=
      continuous_snd.comp continuous_subtype_val
    refine (continuous_const.div (Real.continuous_sqrt.comp
      (continuous_const.sub (hy.norm.pow 2))) fun q : hT.CapDomain => ?_).smul hy
    have := q.2
    exact (Real.sqrt_pos.2 (show 0 < hT.capRadius ^ 2 - ‖q.1.2‖ ^ 2 by
      nlinarith [norm_nonneg q.1.2])).ne'

/-- **The solid torus of the side of the cap.** -/
def solidTorus : C(Circle × ℂ, T.ZeroSurgerySpace) :=
  ⟨fun q => hT.capMap (hT.stretchHomeomorph q),
    hT.continuous_capMap.comp hT.stretchHomeomorph.continuous⟩

theorem isOpenMap_capMap : IsOpenMap hT.capMap := by
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, hlt⟩ : ∃ r, max 1 ‖q.1.2‖ < r ∧ r < hT.capRadius :=
    exists_between (max_lt hT.one_lt_capRadius q.2)
  set K : Set hT.CapDomain := {p | ‖p.1.2‖ ≤ r}
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    have e : Subtype.val '' K = (univ : Set Circle) ×ˢ closedBall (0 : ℂ) r := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨p, hp, h⟩
        rw [← h]
        exact ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩
      · rintro ⟨-, hb⟩
        exact ⟨⟨(a, b), (mem_closedBall_zero_iff.1 hb).trans_lt hlt⟩,
          mem_closedBall_zero_iff.1 hb, rfl⟩
    rw [e]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  have hrest : IsCompact (hT.capMap '' (K \ U)) :=
    (hK.diff hU).image hT.continuous_capMap
  have hr1 : 1 ≤ r := ((le_max_left _ _).trans_lt hr).le
  refine Filter.mem_of_superset
    (((hT.isOpen_capSet hT.isGap_gap (hT.isCapRadius hr1 hlt.le)).sdiff hrest.isClosed).mem_nhds
      ⟨?_, ?_⟩) ?_
  · rw [← hT.image_capMap hr1 hlt.le]
    exact ⟨q, (le_max_right _ _).trans_lt hr, rfl⟩
  · rintro ⟨p, hp, he⟩
    exact hp.2 ((hT.injective_capMap he) ▸ hq)
  · rintro _ ⟨hcap, hnot⟩
    rw [← hT.image_capMap hr1 hlt.le] at hcap
    obtain ⟨p, hp, rfl⟩ := hcap
    by_contra hne
    exact hnot ⟨p, ⟨(show ‖p.1.2‖ < r from hp).le, fun h => hne ⟨p, h, rfl⟩⟩, rfl⟩

/-- **The solid torus of the cap is an open embedding.** -/
theorem isOpenEmbedding_solidTorus : IsOpenEmbedding hT.solidTorus :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap hT.continuous_capMap hT.injective_capMap
    hT.isOpenMap_capMap).comp hT.stretchHomeomorph.isOpenEmbedding

theorem mem_capExterior_one_iff (x : T.exterior) :
    x ∈ capExterior T σ ε hT.gap 1 ↔ 0 < σ * x.1.1 0 := by
  have key : ∀ a : ℝ, ‖(a : ℂ) - mirror σ (zCoord x.1.1)‖ <
      1 * ‖(a : ℂ) + mirror σ (zCoord x.1.1)‖ ↔ 0 < a * (σ * x.1.1 0) := fun a => by
    rw [one_mul, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [mirror, zCoord, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun h => ?_, fun h => ⟨(neg_lt_zero.2 hT.isGap_gap.pos).trans h, (key _).2 ?_⟩⟩
  · exact pos_of_mul_pos_right ((key _).1 h.2)
      (mul_nonneg (radius_pos hT.eps_pos).le (norm_nonneg _))
  · exact mul_pos (mul_pos (radius_pos hT.eps_pos) (norm_pos_iff.2 (hT.wCoord_ne_zero hT.isGap_gap
      ((neg_lt_zero.2 hT.isGap_gap.pos).trans h) x.2))) h

omit hT in
theorem mem_capTorus_one_iff (p : closedBall (0 : ℂ) 1 × Circle) :
    p ∈ capTorus σ 1 ↔ 0 < σ * (p.1 : ℂ).re := by
  show ‖1 - mirror σ (p.1 : ℂ)‖ < 1 * ‖1 + mirror σ (p.1 : ℂ)‖ ↔ _
  rw [one_mul, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [mirror, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  constructor <;> intro h <;> nlinarith

theorem norm_stretch_lt_one_iff (y : ℂ) : ‖hT.stretch y‖ < 1 ↔ ‖y‖ < 1 := by
  have h1 := hT.one_lt_capRadius
  have h2 : (0 : ℝ) < hT.capRadius ^ 2 - 1 := by nlinarith
  rw [hT.norm_stretch, div_lt_one (by positivity), Real.lt_sqrt (by positivity)]
  constructor <;> intro h
  · by_contra hc
    nlinarith [mul_nonneg h2.le (show 0 ≤ ‖y‖ ^ 2 - 1 by nlinarith [norm_nonneg y])]
  · have h' : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    nlinarith [mul_pos h2 (show 0 < 1 - ‖y‖ ^ 2 by linarith)]

/-- The open solid torus is the cap of radius one. -/
theorem image_solidTorus_ball : hT.solidTorus '' {u | ‖u.2‖ < 1} = capSet T σ ε hT.gap 1 := by
  rw [← hT.image_capMap le_rfl hT.one_lt_capRadius.le]
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hT.stretchHomeomorph u, (hT.norm_stretch_lt_one_iff u.2).2 hu, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨hT.stretchHomeomorph.symm q, ?_,
      congrArg hT.capMap (hT.stretchHomeomorph.apply_symm_apply q)⟩
    have h : (hT.stretchHomeomorph (hT.stretchHomeomorph.symm q)).1.2 =
        hT.stretch (hT.stretchHomeomorph.symm q).2 := rfl
    rw [hT.stretchHomeomorph.apply_symm_apply] at h
    show ‖(hT.stretchHomeomorph.symm q).2‖ < 1
    rw [← hT.norm_stretch_lt_one_iff, ← h]
    exact hq

/-- Outside the open solid torus lies the other side of the exterior. -/
theorem toSurgery_notMem_image_iff (x : T.exterior) :
    T.toSurgery x ∈ (hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ ↔ σ * x.1.1 0 ≤ 0 := by
  rw [hT.image_solidTorus_ball, mem_compl_iff,
    hT.toSurgery_mem_capSet_iff hT.isGap_gap (hT.isCapRadius le_rfl hT.one_lt_capRadius.le),
    hT.mem_capExterior_one_iff, not_lt]

/-- Outside the open solid torus lies the other half of the glued solid torus. -/
theorem newTorus_notMem_image_iff (p : closedBall (0 : ℂ) 1 × Circle) :
    T.newTorus p ∈ (hT.solidTorus '' {u | ‖u.2‖ < 1})ᶜ ↔ σ * (p.1 : ℂ).re ≤ 0 := by
  rw [hT.image_solidTorus_ball, mem_compl_iff,
    hT.newTorus_mem_capSet_iff hT.isGap_gap (hT.isCapRadius le_rfl hT.one_lt_capRadius.le),
    mem_capTorus_one_iff, not_lt]

/-- The dividing torus in the exterior. -/
theorem solidTorus_of_re_nonneg (φ : Circle) {y : ℂ} (hy : ‖y‖ = 1) (h : 0 ≤ y.re) :
    ∃ x : T.exterior, (x : Sphere₃) = linkPoint φ (radius ε • cayley y) ∧
      hT.solidTorus (φ, y) = T.toSurgery x := by
  have e : (hT.stretchHomeomorph (φ, y)).1.2 = y := hT.stretch_of_norm_eq_one hy
  have h' : 0 ≤ (hT.stretchHomeomorph (φ, y)).1.2.re := by rw [e]; exact h
  refine ⟨_, ?_, dif_pos h'⟩
  show linkPoint φ (radius ε • mirror σ (cayley (hT.stretch y))) = _
  rw [hT.stretch_of_norm_eq_one hy, mirror_of_re_eq_zero σ (by rw [re_cayley, hy]; simp)]

/-- The dividing torus in the glued solid torus. -/
theorem solidTorus_of_re_nonpos (φ : Circle) {y : ℂ} (hy : ‖y‖ = 1) (h : y.re ≤ 0) :
    ∃ p : closedBall (0 : ℂ) 1 × Circle, (p.1 : ℂ) = conj (cayley (-y)) ∧ p.2 = φ ∧
      hT.solidTorus (φ, y) = T.newTorus p := by
  have e : (hT.stretchHomeomorph (φ, y)).1.2 = y := hT.stretch_of_norm_eq_one hy
  refine ⟨_, ?_, rfl, hT.capMap_of_nonpos _ (e.symm ▸ h)⟩
  show mirror σ (conj (cayley (-hT.stretch y))) = _
  rw [hT.stretch_of_norm_eq_one hy, mirror_of_re_eq_zero σ]
  rw [Complex.conj_re, re_cayley, norm_neg, hy]
  simp

end IsCapped

end CappedTube

end Knot
