/-
Balls of the cone of infinite angle about axis points, with the axis removed.
-/
import Canon.Lemmas.Hyperbolic.InfiniteCone.Comparison
import Canon.Lemmas.Hyperbolic.Detour
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Punctured balls of the cone of infinite angle

A ball about an axis point, less the axis, is in polar coordinates a convex set, so simply
connected, and its distance is the infimum of the lengths of its paths.

## Main definitions

* `Hyperbolic.InfiniteCone.axisPt`, `InfiniteCone.shift` (rotation about the axis).
* `Hyperbolic.InfiniteCone.punctured`: the punctured ball about `axisPt 0`, with
  `InfiniteCone.polarBox`, its set of coordinates.

## Main results

* `Hyperbolic.InfiniteCone.exists_path_punctured`: short paths avoiding the axis.
-/

open Real Set Metric Filter Topology unitInterval
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.InfiniteCone

open ConeModel HypConvex

/-- The point of the axis at height `ζ`. -/
def axisPt (ζ : ℝ) : InfiniteCone :=
  ⟨0, 0, ζ, le_rfl, fun _ => rfl⟩

/-- A point at distance zero from the axis is an axis point. -/
theorem eq_axisPt {p : InfiniteCone} (h : p.rad = 0) : p = axisPt p.height :=
  InfiniteCone.ext h (p.ang_eq_zero h) rfl

/-- The hyperbolic cosine of the distance to an axis point. -/
theorem cosh_dist_axisPt (p : InfiniteCone) (ζ : ℝ) :
    cosh (dist p (axisPt ζ)) = cosh (p.height - ζ) * cosh p.rad := by
  simp [cosh_dist, coshDist, cylCosh, axisPt]

/-- The distance from the axis does not increase distances. -/
theorem abs_rad_sub_le_dist (p q : InfiniteCone) : |p.rad - q.rad| ≤ dist p q := by
  have h : cosh (p.rad - q.rad) ≤ cosh (dist p q) := by
    rw [cosh_dist, coshDist, cylCosh, cosh_sub]
    have h1 := one_le_cosh (p.height - q.height)
    have h2 := cos_le_one (gap p.ang q.ang)
    have h3 := mul_nonneg (sinh_nonneg_iff.2 p.rad_nonneg) (sinh_nonneg_iff.2 q.rad_nonneg)
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos (cosh_pos p.rad) (cosh_pos q.rad)).le,
      mul_le_mul_of_nonneg_left h2 h3]
  rwa [cosh_le_cosh, abs_of_nonneg dist_nonneg] at h

/-- The height does not increase distances. -/
theorem abs_height_sub_le_dist (p q : InfiniteCone) : |p.height - q.height| ≤ dist p q := by
  have h : cosh (p.height - q.height) ≤ cosh (dist p q) := by
    rw [cosh_dist, coshDist, cylCosh]
    have h1 := one_le_cosh (p.height - q.height)
    have h2 := cos_le_one (gap p.ang q.ang)
    have h3 := mul_nonneg (sinh_nonneg_iff.2 p.rad_nonneg) (sinh_nonneg_iff.2 q.rad_nonneg)
    have h4 := one_le_cosh (p.rad - q.rad)
    rw [cosh_sub p.rad] at h4
    nlinarith [mul_le_mul_of_nonneg_left h2 h3,
      mul_nonneg (sub_nonneg.2 h1) (mul_nonneg h3 zero_le_one), mul_le_mul_of_nonneg_left h4
        (cosh_pos (p.height - q.height)).le]
  rwa [cosh_le_cosh, abs_of_nonneg dist_nonneg] at h

/-- The distance from the axis is continuous. -/
theorem continuous_rad : Continuous InfiniteCone.rad :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
    simpa [Real.dist_eq] using abs_rad_sub_le_dist p q).continuous

/-- The height is continuous. -/
theorem continuous_height : Continuous InfiniteCone.height :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
    simpa [Real.dist_eq] using abs_height_sub_le_dist p q).continuous

/-- A map into the cone is continuous if its polar coordinates are. -/
theorem continuousOn_ofPolar {A : Type*} [TopologicalSpace A] {S : Set A} {r θ ζ : A → ℝ}
    (hr : ∀ a, 0 ≤ r a) (h₁ : ContinuousOn r S) (h₂ : ContinuousOn θ S) (h₃ : ContinuousOn ζ S) :
    ContinuousOn (fun a => ofPolar (r a) (θ a) (ζ a) (hr a)) S := by
  intro a ha
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hc : ContinuousOn (fun b => cylCosh (ζ b - ζ a) (r b) (r a) (gap (θ b) (θ a))) S := by
    unfold cylCosh gap
    fun_prop
  have h1 : Tendsto (fun b => arcosh (cylCosh (ζ b - ζ a) (r b) (r a) (gap (θ b) (θ a))))
      (𝓝[S] a) (𝓝 (arcosh 1)) := by
    have e : cylCosh (ζ a - ζ a) (r a) (r a) (gap (θ a) (θ a)) = 1 := by
      rw [← cosh_dist_ofPolar _ _ _ _ (hr a) (hr a), dist_self, cosh_zero]
    refine (continuousOn_arcosh 1 self_mem_Ici).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact e ▸ (hc a ha).tendsto
    · exact Eventually.of_forall fun b => one_le_cylCosh _ (hr b) (hr a) _
  rw [arcosh_zero] at h1
  refine h1.congr fun b => ?_
  rw [← cosh_dist_ofPolar _ _ _ _ (hr b) (hr a), arcosh_cosh dist_nonneg]

/-- Off the axis the angle is continuous. -/
theorem continuousAt_ang {p : InfiniteCone} (hp : p.rad ≠ 0) :
    ContinuousAt InfiniteCone.ang p := by
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro e he
  set ρ := p.rad
  have hρ : 0 < ρ := lt_of_le_of_ne p.rad_nonneg (Ne.symm hp)
  set φ := min (e / 2) (π / 2) with hφ
  have hφ0 : 0 < φ := lt_min (half_pos he) (half_pos pi_pos)
  have hcos : cos φ < 1 := by
    have := strictAntiOn_cos (left_mem_Icc.2 pi_pos.le)
      ⟨hφ0.le, (min_le_right _ _).trans (half_le_self pi_pos.le)⟩ hφ0
    rwa [cos_zero] at this
  set m := sinh (ρ / 2) * sinh ρ * (1 - cos φ) with hm
  have hm0 : 0 < m := mul_pos (mul_pos (sinh_pos_iff.2 (half_pos hρ)) (sinh_pos_iff.2 hρ))
    (sub_pos.2 hcos)
  refine ⟨min (ρ / 2) (arcosh (1 + m)), lt_min (half_pos hρ)
    (arcosh_pos (by linarith)), fun {q} hq => ?_⟩
  have hr := abs_le.1 (abs_rad_sub_le_dist q p)
  have hq1 : dist q p < ρ / 2 := hq.trans_le (min_le_left _ _)
  have hq2 : cosh (dist q p) < 1 + m := by
    rw [← cosh_arcosh (x := 1 + m) (by linarith)]
    exact cosh_lt_cosh.2 (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (arcosh_nonneg (by linarith))]
      exact hq.trans_le (min_le_right _ _))
  rw [Real.dist_eq]
  by_contra hge
  have hg : φ ≤ gap q.ang p.ang :=
    le_min ((min_le_left _ _).trans (by linarith [not_lt.1 hge]))
      ((min_le_right _ _).trans (half_le_self pi_pos.le))
  have hc : cos (gap q.ang p.ang) ≤ cos φ :=
    cos_le_cos_of_nonneg_of_le_pi hφ0.le (gap_le_pi _ _) hg
  have hs : sinh (ρ / 2) ≤ sinh q.rad := sinh_le_sinh.2 (by linarith [hr.1])
  rw [cosh_dist, coshDist, cylCosh] at hq2
  have h1 := one_le_cosh (q.height - p.height)
  have h2 := one_le_cosh (q.rad - p.rad)
  rw [cosh_sub q.rad] at h2
  have h3 : m ≤ sinh q.rad * sinh p.rad * (1 - cos (gap q.ang p.ang)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hs (sinh_nonneg_iff.2 hρ.le)) (by linarith)
      (sub_pos.2 hcos).le (mul_nonneg (sinh_nonneg_iff.2 q.rad_nonneg) (sinh_nonneg_iff.2 hρ.le))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (mul_pos (cosh_pos q.rad) (cosh_pos p.rad)).le]

/-- The rotation through `a` about the axis. -/
def shiftFun (a : ℝ) (p : InfiniteCone) : InfiniteCone :=
  ofPolar p.rad (p.ang + a) p.height p.rad_nonneg

/-- The rotation through `a` does not move the axis and adds `a` to the other angles. -/
theorem shiftFun_shiftFun (a b : ℝ) (p : InfiniteCone) :
    shiftFun a (shiftFun b p) = shiftFun (b + a) p := by
  by_cases h : p.rad = 0
  · simp [shiftFun, ofPolar, h]
  · simp [shiftFun, ofPolar, h, add_assoc]

/-- The rotation about the axis. -/
def shift (a : ℝ) : InfiniteCone ≃ᵢ InfiniteCone where
  toFun := shiftFun a
  invFun := shiftFun (-a)
  left_inv p := by
    rw [shiftFun_shiftFun, add_neg_cancel, shiftFun, add_zero]
    exact ofPolar_rad_ang_height p
  right_inv p := by
    rw [shiftFun_shiftFun, neg_add_cancel, shiftFun, add_zero]
    exact ofPolar_rad_ang_height p
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [← arcosh_cosh (dist_nonneg (x := shiftFun a p)), shiftFun, shiftFun, cosh_dist_ofPolar,
      dist_def, coshDist, gap, gap, add_sub_add_right_eq_sub]

/-- The rotation in polar coordinates. -/
theorem shift_apply (a : ℝ) (p : InfiniteCone) :
    shift a p = ofPolar p.rad (p.ang + a) p.height p.rad_nonneg :=
  rfl

/-- The rotation keeps the distance from the axis. -/
theorem rad_shift (a : ℝ) (p : InfiniteCone) : (shift a p).rad = p.rad :=
  rfl

/-- The rotation keeps the height. -/
theorem height_shift (a : ℝ) (p : InfiniteCone) : (shift a p).height = p.height :=
  rfl

/-- Off the axis the rotation through `a` adds `a` to the angle. -/
theorem ang_shift {a : ℝ} {p : InfiniteCone} (hp : p.rad ≠ 0) :
    (shift a p).ang = p.ang + a := by
  rw [shift_apply, ofPolar]
  exact if_neg hp

/-- The rotation fixes the axis. -/
theorem shift_axisPt (a ζ : ℝ) : shift a (axisPt ζ) = axisPt ζ :=
  InfiniteCone.ext rfl (if_pos rfl) rfl

/-- The rotation keeps the distances to the axis points. -/
theorem dist_shift_axisPt (a ζ : ℝ) (p : InfiniteCone) :
    dist (shift a p) (axisPt ζ) = dist p (axisPt ζ) := by
  conv_lhs => rw [← shift_axisPt a ζ]
  exact (shift a).isometry.dist_eq p (axisPt ζ)

/-- The ball of radius `ρ` about `axisPt 0` without the axis. -/
def punctured (ρ : ℝ) : Set InfiniteCone :=
  ball (axisPt 0) ρ ∩ {p | 0 < p.rad}

/-- The polar coordinates of the punctured ball. -/
def polarBox (ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {v | 0 < v.1 ∧ cosh v.2.2 * cosh v.1 < cosh ρ}

/-- The punctured ball is open. -/
theorem isOpen_punctured (ρ : ℝ) : IsOpen (punctured ρ) :=
  isOpen_ball.inter (isOpen_lt continuous_const continuous_rad)

/-- The box of polar coordinates is open. -/
theorem isOpen_polarBox (ρ : ℝ) : IsOpen (polarBox ρ) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt
    (show Continuous fun v : ℝ × ℝ × ℝ => cosh v.2.2 * cosh v.1 by fun_prop) continuous_const)

/-- The box of polar coordinates is convex. -/
theorem convex_polarBox (ρ : ℝ) : Convex ℝ (polarBox ρ) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_⟩
  · have := convex_Ioi (0 : ℝ) hu.1 hv.1 ha hb hab
    simpa using this
  · have key : ∀ v : ℝ × ℝ × ℝ, cosh v.2.2 * cosh v.1 = (exp (v.2.2 + v.1) + exp (v.2.2 - v.1) +
        exp (-v.2.2 + v.1) + exp (-v.2.2 - v.1)) / 4 := fun v => by
      rw [cosh_eq, cosh_eq, exp_add, exp_add, exp_sub, exp_sub, exp_neg v.1]
      field_simp
      ring
    have hj : ∀ x y : ℝ, exp (a * x + b * y) ≤ a * exp x + b * exp y := fun x y => by
      simpa using convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
    have h1 := hj (u.2.2 + u.1) (v.2.2 + v.1)
    have h2 := hj (u.2.2 - u.1) (v.2.2 - v.1)
    have h3 := hj (-u.2.2 + u.1) (-v.2.2 + v.1)
    have h4 := hj (-u.2.2 - u.1) (-v.2.2 - v.1)
    have hu' := hu.2
    have hv' := hv.2
    rw [key] at hu' hv' ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [show a * u.2.2 + b * v.2.2 + (a * u.1 + b * v.1) =
        a * (u.2.2 + u.1) + b * (v.2.2 + v.1) by ring,
      show a * u.2.2 + b * v.2.2 - (a * u.1 + b * v.1) =
        a * (u.2.2 - u.1) + b * (v.2.2 - v.1) by ring,
      show -(a * u.2.2 + b * v.2.2) + (a * u.1 + b * v.1) =
        a * (-u.2.2 + u.1) + b * (-v.2.2 + v.1) by ring,
      show -(a * u.2.2 + b * v.2.2) - (a * u.1 + b * v.1) =
        a * (-u.2.2 - u.1) + b * (-v.2.2 - v.1) by ring]
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      linarith
    · have : a * cosh ρ + b * cosh ρ = cosh ρ := by rw [← add_mul, hab, one_mul]
      linarith [mul_lt_mul_of_pos_left hu' ha', mul_le_mul_of_nonneg_left hv'.le hb]

/-- The box of polar coordinates is nonempty. -/
theorem polarBox_nonempty {ρ : ℝ} (hρ : 0 < ρ) : (polarBox ρ).Nonempty :=
  ⟨(ρ / 2, 0, 0), half_pos hρ, by
    simp [abs_of_pos hρ, abs_of_pos (half_pos hρ), half_lt_self hρ]⟩

/-- The point with given polar coordinates, the distance from the axis clipped to be nonnegative. -/
def ofTriple (v : ℝ × ℝ × ℝ) : InfiniteCone :=
  ofPolar (max v.1 0) v.2.1 v.2.2 (le_max_right _ _)

/-- The polar coordinates of a point. -/
def triple (p : InfiniteCone) : ℝ × ℝ × ℝ :=
  (p.rad, p.ang, p.height)

/-- The point with given polar coordinates depends continuously on them. -/
theorem continuous_ofTriple : Continuous ofTriple :=
  continuousOn_univ.1 <| continuousOn_ofPolar (fun _ => le_max_right _ _)
    (by fun_prop) (by fun_prop) (by fun_prop)

/-- The point of the polar coordinates of a point is the point. -/
theorem ofTriple_triple (p : InfiniteCone) : ofTriple (triple p) = p := by
  simp only [ofTriple, triple, max_eq_left p.rad_nonneg, ofPolar_rad_ang_height]

/-- Off the axis the polar coordinates are continuous. -/
theorem continuousOn_triple : ContinuousOn triple {p | 0 < p.rad} := fun _ hp =>
  (continuous_rad.continuousAt.prodMk
    ((continuousAt_ang hp.ne').prodMk continuous_height.continuousAt)).continuousWithinAt

/-- The condition on polar coordinates of the ball about `axisPt 0`. -/
theorem mem_ball_axisPt_iff {ρ : ℝ} (hρ : 0 < ρ) {p : InfiniteCone} :
    p ∈ ball (axisPt 0) ρ ↔ cosh p.height * cosh p.rad < cosh ρ := by
  rw [mem_ball, ← show cosh (dist p (axisPt 0)) = cosh p.height * cosh p.rad by
    rw [cosh_dist_axisPt, sub_zero], cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hρ]

/-- The coordinates of the punctured ball fill the box. -/
theorem triple_mem_polarBox {ρ : ℝ} (hρ : 0 < ρ) {p : InfiniteCone} (hp : p ∈ punctured ρ) :
    triple p ∈ polarBox ρ :=
  ⟨hp.2, (mem_ball_axisPt_iff hρ).1 hp.1⟩

/-- The points of the box give points of the punctured ball with those coordinates. -/
theorem ofTriple_mem_punctured {ρ : ℝ} (hρ : 0 < ρ) {v : ℝ × ℝ × ℝ} (hv : v ∈ polarBox ρ) :
    ofTriple v ∈ punctured ρ ∧ triple (ofTriple v) = v := by
  have hm : max v.1 0 = v.1 := max_eq_left hv.1.le
  refine ⟨⟨(mem_ball_axisPt_iff hρ).2 ?_, ?_⟩, ?_⟩
  · simpa [ofTriple, ofPolar, hm] using hv.2
  · simpa [ofTriple, ofPolar, hm] using hv.1
  · simp [triple, ofTriple, ofPolar, hm, hv.1.ne']

/-- The punctured ball is connected. -/
theorem isPreconnected_punctured {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected (punctured ρ) := by
  convert (convex_polarBox ρ).isPreconnected.image ofTriple continuous_ofTriple.continuousOn
  exact Subset.antisymm (fun p hp => ⟨triple p, triple_mem_polarBox hρ hp, ofTriple_triple p⟩)
    (image_subset_iff.2 fun v hv => (ofTriple_mem_punctured hρ hv).1)

/-- A point at angle `π` further is strictly further away, unless one of the points is on the
axis. -/
theorem dist_lt_dist_shift_pi {p q : InfiniteCone} (hp : 0 < p.rad) (hq : 0 < q.rad)
    (h : p.ang = q.ang) : dist p q < dist p (shift π q) := by
  rw [← abs_of_nonneg (dist_nonneg (x := p) (y := q)),
    ← abs_of_nonneg (dist_nonneg (x := p) (y := shift π q)), ← cosh_lt_cosh, cosh_dist, cosh_dist]
  simp only [coshDist, cylCosh, rad_shift, height_shift, ang_shift hq.ne', h, gap_self]
  rw [gap, sub_add_cancel_left, abs_neg, abs_of_pos pi_pos, min_self, cos_zero, cos_pi]
  nlinarith [mul_pos (sinh_pos_iff.2 hp) (sinh_pos_iff.2 hq)]

/-- The unit interval has length one. -/
theorem eVariationOn_coe_unitInterval : eVariationOn (fun t : I => (t : ℝ)) univ = 1 := by
  have h := (Subtype.mono_coe (· ∈ Icc (0 : ℝ) 1)).monotoneOn univ |>.eVariationOn_eq
    (mem_univ (0 : I)) (mem_univ (1 : I))
  rw [show (univ : Set I) ∩ Icc 0 1 = univ from eq_univ_of_forall fun t =>
    ⟨mem_univ t, unitInterval.nonneg', unitInterval.le_one'⟩] at h
  rw [h]
  simp

/-- The path along a segment has at most the length of the segment. -/
theorem eVariationOn_segment_le {c : ℝ → InfiniteCone} {p q : InfiniteCone}
    (hc : IsSegment c p q) : eVariationOn (fun t : I => c t) univ ≤ edist p q := by
  have hlip : LipschitzOnWith (dist p q).toNNReal c (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      rw [hc.dist_eq s hs t ht, Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
  have h := hlip.comp_eVariationOn_le (g := fun t : I => (t : ℝ)) (s := univ) fun t _ => t.2
  rw [eVariationOn_coe_unitInterval, mul_one] at h
  exact h.trans_eq (by rw [edist_dist]; rfl)

variable {ρ : ℝ} {p q : InfiniteCone}

/-- A segment of the punctured ball that misses the axis is a short path. -/
theorem exists_path_of_segment {c : ℝ → InfiniteCone} (hc : IsSegment c p q)
    (hsub : MapsTo c (Icc 0 1) (punctured ρ)) :
    ∃ a : Path p q, (∀ t, a t ∈ punctured ρ) ∧ eVariationOn a univ ≤ edist p q :=
  ⟨⟨⟨fun t => c t, continuousOn_iff_continuous_domRestrict.1 hc.continuousOn⟩,
    by simp [hc.zero], by simp [hc.one]⟩, fun t => hsub t.2, eVariationOn_segment_le hc⟩

/-- Two points at the same angle are joined in the punctured ball by a segment. -/
theorem exists_path_of_ang_eq (hρ : 0 < ρ) (hp : p ∈ punctured ρ) (hq : q ∈ punctured ρ)
    (h : p.ang = q.ang) :
    ∃ a : Path p q, (∀ t, a t ∈ punctured ρ) ∧ eVariationOn a univ ≤ edist p q := by
  obtain ⟨c, hc, hcb⟩ := (isHypBall (axisPt 0) hρ).segment p hp.1 q hq.1
  refine exists_path_of_segment hc fun t ht => ⟨hcb ht, ?_⟩
  by_contra hle
  have h0 : (c t).rad = 0 := le_antisymm (not_lt.1 hle) (c t).rad_nonneg
  have h1 := dist_triangle p (c t) (shift π q)
  rw [eq_axisPt h0, dist_comm (axisPt _), dist_shift_axisPt, ← eq_axisPt h0,
    dist_comm q (c t), hc.dist_left ht, hc.dist_right ht] at h1
  linarith [dist_lt_dist_shift_pi hp.2 hq.2 h]

/-- An arc of a circle about the axis is a path of length at most radius times angle, in the sense
of `sinh`. -/
theorem exists_path_arc (r θ θ' ζ : ℝ) (hr : 0 ≤ r) :
    ∃ a : Path (ofPolar r θ ζ hr) (ofPolar r θ' ζ hr),
      (∀ t, dist (a t) (axisPt ζ) = r ∧ (a t).rad = r) ∧
        eVariationOn a univ ≤ ENNReal.ofReal (sinh r * |θ' - θ|) := by
  have hs : 0 ≤ sinh r := sinh_nonneg_iff.2 hr
  set K : ℝ≥0 := (sinh r * |θ' - θ|).toNNReal with hK
  set c : ℝ → InfiniteCone := fun t => ofPolar r (θ + t * (θ' - θ)) ζ hr with hc
  have hlip : LipschitzWith K c := LipschitzWith.of_dist_le_mul fun s t => by
    set φ := (s - t) * (θ' - θ) with hφ
    have hb : |sinh r * φ| = K * dist s t := by
      rw [hK, hφ, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hs (abs_nonneg _)), abs_mul, abs_mul,
        abs_of_nonneg hs]
      ring
    rw [← hb, ← abs_of_nonneg (dist_nonneg (x := c s) (y := c t)), ← cosh_le_cosh, hc,
      cosh_dist_ofPolar, cylCosh, sub_self, cosh_zero, one_mul]
    have hg : gap (θ + s * (θ' - θ)) (θ + t * (θ' - θ)) ≤ |φ| := by
      rw [gap, show θ + s * (θ' - θ) - (θ + t * (θ' - θ)) = φ by rw [hφ]; ring]
      exact min_le_left _ _
    set g := gap (θ + s * (θ' - θ)) (θ + t * (θ' - θ))
    have h1 := one_sub_sq_div_two_le_cos (x := g)
    have h2 : g ^ 2 ≤ φ ^ 2 := by
      rw [← sq_abs φ]
      exact pow_le_pow_left₀ (gap_nonneg _ _) hg 2
    have h3 : (|sinh r * φ| / 2) ^ 2 ≤ sinh (|sinh r * φ| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (self_le_sinh_iff.2 (by positivity)) 2
    have h4 : cosh (sinh r * φ) = 1 + 2 * sinh (|sinh r * φ| / 2) ^ 2 := by
      conv_lhs => rw [← cosh_abs, ← mul_div_cancel₀ |sinh r * φ| two_ne_zero, cosh_two_mul, cosh_sq]
      ring
    rw [div_pow, sq_abs, mul_pow] at h3
    nlinarith [cosh_sq r, mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hs)]
  refine ⟨⟨⟨fun t => c t, hlip.continuous.comp continuous_subtype_val⟩, by simp [hc],
    by simp [hc]⟩, fun t => ⟨?_, rfl⟩, ?_⟩
  · show dist (c t) (axisPt ζ) = r
    rw [← arcosh_cosh (dist_nonneg (x := c t)), cosh_dist_axisPt]
    simp [hc, ofPolar, arcosh_cosh hr]
  · have h := hlip.lipschitzOnWith.comp_eVariationOn_le (g := fun t : I => (t : ℝ)) (s := univ)
      (t := univ) (mapsTo_univ _ _)
    rw [eVariationOn_coe_unitInterval] at h
    refine h.trans_eq ?_
    rw [mul_one, hK]
    rfl

/-- The distance in a punctured ball is the infimum of the lengths of its paths. -/
theorem exists_path_punctured (hρ : 0 < ρ) (hp : p ∈ punctured ρ) (hq : q ∈ punctured ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Path p q, (∀ t, a t ∈ punctured ρ) ∧
      eVariationOn a univ ≤ edist p q + ENNReal.ofReal δ := by
  obtain ⟨c, hc, hcb⟩ := (isHypBall (axisPt 0) hρ).segment p hp.1 q hq.1
  by_cases hmiss : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).rad
  · obtain ⟨a, ha, hal⟩ := exists_path_of_segment (ρ := ρ) hc fun t ht => ⟨hcb ht, hmiss t ht⟩
    exact ⟨a, ha, hal.trans le_self_add⟩
  push Not at hmiss
  obtain ⟨t, ht, h0'⟩ := hmiss
  have h0 : (c t).rad = 0 := le_antisymm h0' (c t).rad_nonneg
  set ζ := (c t).height
  have hz : dist (axisPt ζ) (axisPt 0) < ρ := by
    rw [← eq_axisPt h0]
    exact hcb ht
  have hcont : ContinuousAt (fun x : ℝ => 2 * x + sinh x * |q.ang - p.ang|) 0 := by fun_prop
  obtain ⟨e, he, he'⟩ := Metric.continuousAt_iff.1 hcont δ hδ
  set η := min (e / 2) ((ρ - dist (axisPt ζ) (axisPt 0)) / 2) with hη
  have hη0 : 0 < η := lt_min (half_pos he) (half_pos (sub_pos.2 hz))
  have hsum : 2 * η + sinh η * |q.ang - p.ang| < δ := by
    have := he' (x := η) (by rw [dist_zero_right, norm_of_nonneg hη0.le]
                             exact (min_le_left _ _).trans_lt (half_lt_self he))
    rw [Real.dist_eq] at this
    simpa using (le_abs_self _).trans_lt this
  have hin : ∀ θ, dist (ofPolar η θ ζ hη0.le) (axisPt ζ) = η := fun θ => by
    rw [← arcosh_cosh (dist_nonneg (x := ofPolar η θ ζ hη0.le)), cosh_dist_axisPt]
    simp [ofPolar, arcosh_cosh hη0.le]
  have hball : ∀ x, dist x (axisPt ζ) = η → x ∈ ball (axisPt 0) ρ := fun x hx => by
    rw [mem_ball]
    linarith [dist_triangle x (axisPt ζ) (axisPt 0), min_le_right (e / 2)
      ((ρ - dist (axisPt ζ) (axisPt 0)) / 2), sub_pos.2 hz]
  have hu : ∀ θ, ofPolar η θ ζ hη0.le ∈ punctured ρ := fun θ => ⟨hball _ (hin θ), hη0⟩
  have hang : ∀ θ, (ofPolar η θ ζ hη0.le).ang = θ := fun θ => if_neg hη0.ne'
  obtain ⟨a₁, h₁, l₁⟩ := exists_path_of_ang_eq hρ hp (hu p.ang) (hang _).symm
  obtain ⟨a₂, h₂, l₂⟩ := exists_path_arc η p.ang q.ang ζ hη0.le
  obtain ⟨a₃, h₃, l₃⟩ := exists_path_of_ang_eq hρ (hu q.ang) hq (hang _)
  refine ⟨(a₁.trans a₂).trans a₃, fun s => ?_, ?_⟩
  · have : ∀ y ∈ range ((a₁.trans a₂).trans a₃), y ∈ punctured ρ := by
      rw [Path.trans_range, Path.trans_range]
      rintro _ ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
      · exact h₁ u
      · exact ⟨hball _ (h₂ u).1, (hη0.trans_eq (h₂ u).2.symm :)⟩
      · exact h₃ u
    exact this _ (mem_range_self s)
  · refine ((Path.eVariationOn_trans_le _ _).trans
      (add_le_add (Path.eVariationOn_trans_le _ _) le_rfl)).trans ?_
    refine (add_le_add (add_le_add l₁ l₂) l₃).trans ?_
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg
      (mul_nonneg (sinh_nonneg_iff.2 hη0.le) (abs_nonneg _)),
      ← ENNReal.ofReal_add (by positivity) dist_nonneg, ← ENNReal.ofReal_add dist_nonneg hδ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : dist p (c t) + dist (c t) q = dist p q := by
      rw [hc.dist_left ht, hc.dist_right ht]; ring
    rw [eq_axisPt h0] at e1
    linarith [dist_triangle p (axisPt ζ) (ofPolar η p.ang ζ hη0.le),
      dist_triangle (ofPolar η q.ang ζ hη0.le) (axisPt ζ) q, hin p.ang, hin q.ang,
      dist_comm (axisPt ζ) (ofPolar η p.ang ζ hη0.le)]

end Hyperbolic.InfiniteCone
