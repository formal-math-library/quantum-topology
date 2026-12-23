/-
A bounding pair on the torus with two punctures.
-/
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.StableMappingClass.BoundingPair.PairCurves
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusShear
import Canon.Lemmas.Topology.CircleDegree
import Canon.Published2.DehnTwist.Band
import Canon.Surface.BoundingPair
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The torus with two punctures

Without the points `(-1, i)` and `(-1, -i)` the torus `S¹ × S¹` is a surface on which the parallel
circles `S¹ × {1}` and `S¹ × {-1}` are no longer isotopic, since there is a puncture on either side.
They form a bounding pair.

## Main results

* `Published2.TwicePuncturedTorus.isBoundingPair`: the two circles form a bounding pair.
* `Published2.TwicePuncturedTorus.isBoundingPair_core`: so do the cores of two disjoint bands.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.TwicePuncturedTorus

/-- A function on the torus that vanishes at the two punctures. -/
def height (p : Circle × Circle) : ℂ :=
  (1 + (p.2 : ℂ).re : ℝ) + (1 - (p.2 : ℂ).re : ℝ) * (p.1 : ℂ)

theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The torus without the points `(-1, i)` and `(-1, -i)`. -/
def space : Opens (Circle × Circle) :=
  ⟨{p | height p ≠ 0}, isOpen_ne_fun continuous_height continuous_const⟩

/-- The function vanishes only over the imaginary points, at `-1`. -/
theorem height_eq_zero {p : Circle × Circle} (h : height p = 0) :
    p.1 = -1 ∧ (p.2 : ℂ).re = 0 := by
  have hr : |(p.2 : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have h3 : ((1 + (p.2 : ℂ).re : ℝ) : ℂ) = -((1 - (p.2 : ℂ).re : ℝ) * (p.1 : ℂ)) :=
    eq_neg_of_add_eq_zero_left h
  have h4 := congrArg norm h3
  rw [norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at h4
  have h5 : (p.2 : ℂ).re = 0 := by linarith
  refine ⟨Circle.ext ?_, h5⟩
  rw [height, h5, add_zero, sub_zero, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_neg, Circle.coe_one]
  exact eq_neg_of_add_eq_zero_right h

/-- A point off the two vertical circles through the punctures lies in the surface. -/
theorem mem_space_of_re_ne {p : Circle × Circle} (h : (p.2 : ℂ).re ≠ 0) : p ∈ space :=
  fun h0 => h (height_eq_zero h0).2

/-- A point off `-1` lies in the surface. -/
theorem mem_space_of_ne {p : Circle × Circle} (h : p.1 ≠ -1) : p ∈ space :=
  fun h0 => h (height_eq_zero h0).1

/-- A part of the surface over a connected set of heights is connected. -/
theorem isPreconnected_part {T : Set Circle} (hT : IsPreconnected T) :
    IsPreconnected {x : space | x.1.2 ∈ T} := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact isPreconnected_empty
  have h1 : ∀ w : Circle, ((1 : Circle), w) ∈ space := fun w =>
    mem_space_of_ne fun h => by
      have h2 := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at h2
  let s : Circle → space := fun w => ⟨(1, w), h1 w⟩
  have hs : Continuous s := by fun_prop
  refine isPreconnected_of_forall (s w₀) fun x hx => ?_
  have hpi : Circle.exp Real.pi = -1 := Circle.ext (by simp)
  have hmem : ∀ t : Icc (0 : ℝ) 1,
      (Circle.exp (t * Complex.arg (x.1.1 : ℂ)), x.1.2) ∈ space := by
    intro t h0
    obtain ⟨h2, h3⟩ := height_eq_zero h0
    have h4 : Circle.exp (t * Complex.arg (x.1.1 : ℂ)) = -1 := h2
    have h5 := congrArg (fun z : Circle => (z : ℂ).re) h4
    have h6 : Real.cos (t * Complex.arg (x.1.1 : ℂ)) = -1 := by
      have : ((Circle.exp (t * Complex.arg (x.1.1 : ℂ)) : Circle) : ℂ).re =
          Real.cos (t * Complex.arg (x.1.1 : ℂ)) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      rw [← this]
      simpa using h5
    have ha := Complex.abs_arg_le_pi (x.1.1 : ℂ)
    have h7 : |t * Complex.arg (x.1.1 : ℂ)| ≤ |Complex.arg (x.1.1 : ℂ)| := by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) t.2.2
    have h8 : |Complex.arg (x.1.1 : ℂ)| = Real.pi := by
      refine le_antisymm ha (not_lt.1 fun hlt => ?_)
      have h9 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl (h7.trans_lt hlt)
      rw [Real.cos_abs, Real.cos_pi, h6] at h9
      exact lt_irrefl _ h9
    refine x.2 ?_
    have h10 : x.1.1 = -1 := by
      rw [← Circle.exp_arg x.1.1]
      rcases (abs_eq Real.pi_pos.le).1 h8 with h | h
      · exact h ▸ hpi
      · rw [h, Circle.exp_neg, hpi, inv_neg, inv_one]
    have h11 : (x.1.2 : ℂ).re = 0 := h3
    simp [height, h10, h11]
  let c : Icc (0 : ℝ) 1 → space := fun t =>
    ⟨(Circle.exp (t * Complex.arg (x.1.1 : ℂ)), x.1.2), hmem t⟩
  have hc : Continuous c := by fun_prop
  refine ⟨s '' T ∪ range c, ?_, Or.inl ⟨w₀, hw₀, rfl⟩, Or.inr ⟨⟨1, by norm_num, le_rfl⟩, ?_⟩,
    (hT.image s hs.continuousOn).union (s x.1.2) ⟨_, hx, rfl⟩ ⟨⟨0, le_rfl, by norm_num⟩, ?_⟩
      (isPreconnected_range hc)⟩
  · rintro _ (⟨w, hw, rfl⟩ | ⟨t, rfl⟩)
    exacts [hw, hx]
  · exact Subtype.ext (Prod.ext (by simp [c]) rfl)
  · exact Subtype.ext (Prod.ext (by simp [c, s]) rfl)

/-- The circle at height `w`, one of `1` and `-1`. -/
def circle (w : Circle) : Set space :=
  {x | x.1.2 = w}

/-- The circles over the real heights lie in the surface. -/
theorem mem_space_of_real (z : Circle) {w : Circle} (hw : w = 1 ∨ w = -1) : (z, w) ∈ space := by
  refine mem_space_of_re_ne ?_
  rcases hw with rfl | rfl <;> simp

/-- No isotopy carries the circle over `1` to the circle over `-1`. -/
theorem not_isotopic : ¬ Surface.IsotopicWithCompactSupport (circle 1) (circle (-1)) := by
  rintro ⟨F, hF, h0, -, h1⟩
  have hu : ∀ x : space, height x.1 ≠ 0 := fun x => x.2
  let u : C(space, Circle) :=
    ⟨fun x => ⟨height x.1 / (‖height x.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hu x))])⟩,
      Continuous.subtype_mk ((continuous_height.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp (continuous_height.comp continuous_subtype_val).norm)
        fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hu x))) _⟩
  have hu1 : ∀ x ∈ circle 1, u x = 1 := by
    rintro ⟨⟨z, w⟩, hx⟩ (rfl : w = 1)
    refine Circle.ext ?_
    change height (z, 1) / (‖height (z, 1)‖ : ℂ) = 1
    norm_num [height]
  have hu2 : ∀ x ∈ circle (-1), u x = x.1.1 := by
    rintro ⟨⟨z, w⟩, hx⟩ (rfl : w = -1)
    refine Circle.ext ?_
    change height (z, -1) / (‖height (z, -1)‖ : ℂ) = z
    norm_num [height, Circle.norm_coe z]
  let s : C(Circle, space) := ⟨fun z => ⟨(z, 1), mem_space_of_real z (.inl rfl)⟩, by fun_prop⟩
  have hs : ∀ z, F 1 (s z) ∈ circle (-1) := fun z => h1.subset ⟨_, rfl, rfl⟩
  let v : C(Circle, Circle) := ⟨fun z => (F 1 (s z)).1.1, by fun_prop⟩
  have hv : Function.Bijective v := by
    refine ⟨fun z z' h => ?_, fun z => ?_⟩
    · have h2 : F 1 (s z) = F 1 (s z') := Subtype.ext (Prod.ext h ((hs z).trans (hs z').symm))
      exact congrArg (fun x : space => x.1.1) ((F 1).injective h2)
    · obtain ⟨x, hx, hxz⟩ := h1.superset
        (show (⟨(z, -1), mem_space_of_real z (.inr rfl)⟩ : space) ∈ circle (-1) from rfl)
      refine ⟨x.1.1, ?_⟩
      have h3 : s x.1.1 = x := Subtype.ext (Prod.ext rfl (Eq.symm hx))
      change (F 1 (s x.1.1)).1.1 = z
      rw [h3, hxz]
  have hhom : (ContinuousMap.const Circle (1 : Circle)).Homotopic v :=
    ⟨{ toFun := fun p => u (F p.1 (s p.2))
       continuous_toFun := u.continuous.comp
        (hF.comp (continuous_fst.prodMk (s.continuous.comp continuous_snd)))
       map_zero_left := fun z => by
        rw [h0]
        exact hu1 _ rfl
       map_one_left := fun z => hu2 _ (hs z) }⟩
  have hd := Circle.degree_eq_of_homotopic hhom
  rw [Circle.degree_const] at hd
  let e : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective v hv) v.continuous
  rcases Circle.degree_homeomorph e with h | h
  · exact one_ne_zero (h.symm.trans hd.symm)
  · exact neg_ne_zero.2 one_ne_zero (h.symm.trans hd.symm)

/-- The annulus around the circle over `1` or, for `true`, over `-1`. -/
def collar (i : Bool) (p : Circle × Icc (0 : ℝ) 1) : Circle × Circle :=
  (p.1, if i then -Circle.exp (p.2 - 1 / 2) else Circle.exp (1 / 2 - p.2))

theorem collar_re (i : Bool) (p : Circle × Icc (0 : ℝ) 1) :
    ((collar i p).2 : ℂ).re = (if i then -1 else 1) * Real.cos (p.2 - 1 / 2) := by
  cases i
  · change (Circle.exp (1 / 2 - p.2) : ℂ).re = 1 * _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, one_mul, ← Real.cos_neg, neg_sub]
  · change ((-Circle.exp (p.2 - 1 / 2) : Circle) : ℂ).re = -1 * _
    rw [Circle.coe_neg, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, neg_one_mul]

theorem collar_im (i : Bool) (p : Circle × Icc (0 : ℝ) 1) :
    ((collar i p).2 : ℂ).im = Real.sin (1 / 2 - p.2) := by
  cases i
  · change (Circle.exp (1 / 2 - p.2) : ℂ).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  · change ((-Circle.exp (p.2 - 1 / 2) : Circle) : ℂ).im = _
    rw [Circle.coe_neg, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← Real.sin_neg,
      neg_sub]

theorem collar_mem_space (i : Bool) (p : Circle × Icc (0 : ℝ) 1) : collar i p ∈ space := by
  refine mem_space_of_re_ne ?_
  have h : 0 < Real.cos (p.2 - 1 / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [p.2.2.1, Real.pi_gt_three], by linarith [p.2.2.2, Real.pi_gt_three]⟩
  rw [collar_re]
  exact mul_ne_zero (by cases i <;> norm_num) h.ne'

/-- The annuli in the surface. -/
def annulus (i : Bool) (p : Circle × Icc (0 : ℝ) 1) : space :=
  ⟨collar i p, collar_mem_space i p⟩

theorem isEmbedding_annulus (i : Bool) : IsEmbedding (annulus i) := by
  have hc : Continuous (annulus i) := by
    refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    cases i
    · change Continuous fun p : Circle × Icc (0 : ℝ) 1 => Circle.exp (1 / 2 - p.2)
      fun_prop
    · change Continuous fun p : Circle × Icc (0 : ℝ) 1 => -Circle.exp (p.2 - 1 / 2)
      fun_prop
  refine (hc.isClosedEmbedding fun p q h => ?_).isEmbedding
  have h1 : collar i p = collar i q := congrArg Subtype.val h
  have h2 := congrArg (fun x : Circle × Circle => (x.2 : ℂ).im) h1
  simp only [collar_im] at h2
  have h3 : ∀ t : Icc (0 : ℝ) 1, 1 / 2 - (t : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun t =>
    ⟨by linarith [t.2.2, Real.pi_gt_three], by linarith [t.2.1, Real.pi_gt_three]⟩
  have h4 := Real.injOn_sin (h3 p.2) (h3 q.2) h2
  exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (by linarith))

/-- The open annuli are open. -/
theorem annulus_image (i : Bool) : annulus i '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
    {x | Real.cos (1 / 2) < (if i then -1 else 1) * (x.1.2 : ℂ).re} := by
  ext x
  constructor
  · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
    change _ < _ * ((collar i p).2 : ℂ).re
    rw [collar_re, ← mul_assoc, show ((if i then -1 else 1 : ℝ) * if i then -1 else 1) = 1 by
      cases i <;> norm_num, one_mul, ← Real.cos_abs (p.2 - 1 / 2)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  · intro h
    let v : Circle := if i then -x.1.2 else x.1.2
    have hv : Real.cos (1 / 2) < Real.cos (Complex.arg (v : ℂ)) := by
      have h1 : (v : ℂ).re = (if i then -1 else 1) * (x.1.2 : ℂ).re := by
        cases i <;> simp [v]
      rw [Complex.cos_arg v.coe_ne_zero, Circle.norm_coe, div_one, h1]
      exact h
    have ha : |Complex.arg (v : ℂ)| < 1 / 2 := by
      by_contra hle
      rw [← Real.cos_abs (Complex.arg (v : ℂ))] at hv
      exact absurd hv (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
        (Complex.abs_arg_le_pi _) (not_lt.1 hle)))
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
    have hexp : Circle.exp (Complex.arg (v : ℂ)) = v := Circle.exp_arg v
    cases i
    · refine ⟨(x.1.1, ⟨1 / 2 - Complex.arg (v : ℂ), by linarith, by linarith⟩),
        ⟨by change 0 < 1 / 2 - Complex.arg (v : ℂ); linarith,
          by change 1 / 2 - Complex.arg (v : ℂ) < 1; linarith⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      change Circle.exp (1 / 2 - (1 / 2 - Complex.arg (v : ℂ))) = x.1.2
      rw [sub_sub_cancel, hexp]
      rfl
    · refine ⟨(x.1.1, ⟨1 / 2 + Complex.arg (v : ℂ), by linarith, by linarith⟩),
        ⟨by change 0 < 1 / 2 + Complex.arg (v : ℂ); linarith,
          by change 1 / 2 + Complex.arg (v : ℂ) < 1; linarith⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      change -Circle.exp (1 / 2 + Complex.arg (v : ℂ) - 1 / 2) = x.1.2
      rw [add_sub_cancel_left, hexp]
      exact neg_neg _

/-- The cores of the annuli. -/
theorem annulus_image_core (i : Bool) :
    annulus i '' {p | (p.2 : ℝ) = 1 / 2} = circle (if i then -1 else 1) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (collar i p).2 = _
    have hp' : (p.2 : ℝ) = 1 / 2 := hp
    cases i <;> simp [collar, hp']
  · intro hx
    refine ⟨(x.1.1, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, Subtype.ext (Prod.ext rfl ?_)⟩
    have hx' : x.1.2 = if i then -1 else 1 := hx
    rw [hx']
    cases i <;> simp [annulus, collar]

/-- **A bounding pair.** -/
theorem isBoundingPair : Surface.IsBoundingPair (circle 1) (circle (-1)) := by
  have hup : IsPreconnected {w : Circle | 0 ≤ (w : ℂ).im} := by
    convert (isPreconnected_Icc (a := (0 : ℝ)) (b := Real.pi)).image Circle.exp
      Circle.exp.continuous.continuousOn using 1
    ext w
    constructor
    · exact fun h => ⟨Complex.arg (w : ℂ), ⟨Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi _⟩,
        Circle.exp_arg w⟩
    · rintro ⟨t, ht, rfl⟩
      change 0 ≤ (Circle.exp t : ℂ).im
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_mem_Icc ht
  have hlow : IsPreconnected {w : Circle | (w : ℂ).im ≤ 0} := by
    convert hup.image (fun w => -w) continuous_neg.continuousOn using 1
    ext w
    exact ⟨fun h => ⟨-w, by simpa using h, neg_neg w⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  have h := StableMappingClass.isBoundingPair_of_sides (e := annulus)
    (C := {x | x.1.2 ∈ {w : Circle | 0 ≤ (w : ℂ).im}})
    (D := {x | x.1.2 ∈ {w : Circle | (w : ℂ).im ≤ 0}}) isEmbedding_annulus
    (fun i => ?_) (fun i p => ?_) ?_ ?_ ?_ ?_ ?_ (isPreconnected_part hup)
    (isPreconnected_part hlow) false ?_
  · rwa [annulus_image_core, annulus_image_core] at h
  · rw [annulus_image]
    exact isOpen_lt continuous_const (by fun_prop)
  · have hπ := Real.pi_gt_three
    obtain ⟨t0, t1⟩ := p.2.2
    constructor
    · change 0 ≤ ((collar i p).2 : ℂ).im ↔ _
      rw [collar_im]
      refine ⟨fun h => ?_, fun h => Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
      by_contra hlt
      exact absurd h (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)))
    · change ((collar i p).2 : ℂ).im ≤ 0 ↔ _
      rw [collar_im]
      refine ⟨fun h => ?_, fun h => Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith)⟩
      by_contra hlt
      exact absurd h (not_le.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hcos : ∀ t : Icc (0 : ℝ) 1, 0 < Real.cos (t - 1 / 2) := fun t =>
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [t.2.1, Real.pi_gt_three], by linarith [t.2.2, Real.pi_gt_three]⟩
    have h1 := congrArg (fun x : space => (x.1.2 : ℂ).re) hq
    change ((collar true q).2 : ℂ).re = ((collar false p).2 : ℂ).re at h1
    rw [collar_re, collar_re] at h1
    simp only [if_true, Bool.false_eq_true, if_false] at h1
    linarith [hcos p.2, hcos q.2]
  · have h : IsClosed {x : space | 0 ≤ (x.1.2 : ℂ).im} := isClosed_le continuous_const (by fun_prop)
    exact h
  · have h : IsClosed {x : space | (x.1.2 : ℂ).im ≤ 0} := isClosed_le (by fun_prop) continuous_const
    exact h
  · exact eq_univ_of_forall fun x => le_total (0 : ℝ) (x.1.2 : ℂ).im
  · rw [show (⋃ i, annulus i '' {p | (p.2 : ℝ) = 1 / 2}) = _ from iSup_bool_eq, annulus_image_core,
      annulus_image_core]
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (x.1.2 : ℂ).im = 0 := le_antisymm h2 h1
      have h4 : (x.1.2 : ℂ).re ^ 2 + (x.1.2 : ℂ).im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using Circle.normSq_coe x.1.2
      rw [h3] at h4
      rcases sq_eq_one_iff.1 (show (x.1.2 : ℂ).re ^ 2 = 1 by linarith) with e | e
      · exact Or.inr (Circle.ext (Complex.ext (by simpa using e) (by simpa using h3)))
      · exact Or.inl (Circle.ext (Complex.ext (by simpa using e) (by simpa using h3)))
    · rintro (h | h) <;> · have h' : x.1.2 = _ := h
                           simp [h']
  · rw [annulus_image_core, annulus_image_core]
    exact not_isotopic

/-- The orientation of the surface. -/
def orientation : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) space :=
  Surface.torusOrientation.restrictOpens space

theorem band_mem_space {a : ℝ} (ha : a = 0 ∨ a = Real.pi) (p : Circle × Icc (0 : ℝ) 1) :
    Surface.TorusShear.band a p ∈ space := by
  refine mem_space_of_re_ne ?_
  change (Circle.exp (a + p.2 - 1 / 2) : ℂ).re ≠ 0
  have h : 0 < Real.cos (p.2 - 1 / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [p.2.2.1, Real.pi_gt_three], by linarith [p.2.2.2, Real.pi_gt_three]⟩
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_sub_assoc]
  rcases ha with rfl | rfl
  · rw [zero_add]
    exact h.ne'
  · rw [add_comm, Real.cos_add_pi]
    exact neg_ne_zero.2 h.ne'

theorem contMDiff_band {a : ℝ} (ha : a = 0 ∨ a = Real.pi) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞
      fun p => (⟨Surface.TorusShear.band a p, band_mem_space ha p⟩ : space) :=
  Manifold.contMDiff_opens_iff.2 (Surface.TorusShear.contMDiff_band a)

theorem preserves_band {a : ℝ} (ha : a = 0 ∨ a = Real.pi) :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves orientation
      fun p => (⟨Surface.TorusShear.band a p, band_mem_space ha p⟩ : space) := fun p =>
  Manifold.Orientation.PreservesAt.of_comp_left
    (Surface.torusOrientation.restrictOpens_preserves space _)
    (Surface.TorusShear.preserves_band a p)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_band ha).mdifferentiableAt (by simp))

/-- The band of the torus around the circle over `exp (i a)`, in the surface. -/
def band (a : ℝ) (ha : a = 0 ∨ a = Real.pi) :
    DehnTwist.AnnularBand ((𝓡 1).prod (𝓡 1)) space where
  toFun p := ⟨Surface.TorusShear.band a p, band_mem_space ha p⟩
  isEmbedding := (Surface.TorusShear.isEmbedding_band a).codRestrict _ _
  contMDiff := Manifold.contMDiff_opens_iff.2 (Surface.TorusShear.contMDiff_band a)
  bijective_mfderiv p := by
    obtain ⟨A, hA, -⟩ := preserves_band ha p
    exact ⟨fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm)),
      fun w => (A.surjective w).imp fun v hv => (hA v).symm.trans hv⟩

theorem range_core {a : ℝ} (ha : a = 0 ∨ a = Real.pi) :
    range (band a ha).core = circle (Circle.exp a) := by
  have h : ∀ z, ((band a ha).core z : Circle × Circle) = (z, Circle.exp a) := fun z => by
    change (z, Circle.exp (a + 1 / 2 - 1 / 2)) = _
    rw [add_sub_cancel_right]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact congrArg Prod.snd (h z)
  · intro hx
    exact ⟨x.1.1, Subtype.ext ((h _).trans (Prod.ext rfl (Eq.symm hx)))⟩

/-- The bands around the two circles are disjoint. -/
theorem disjoint_band :
    Disjoint (range (band 0 (.inl rfl))) (range (band Real.pi (.inr rfl))) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hcos : ∀ t : Icc (0 : ℝ) 1, 0 < Real.cos (t - 1 / 2) := fun t =>
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [t.2.1, Real.pi_gt_three], by linarith [t.2.2, Real.pi_gt_three]⟩
  have h1 := congrArg (fun x : space => (x.1.2 : ℂ).re) hq
  change (Circle.exp (Real.pi + q.2 - 1 / 2) : ℂ).re = (Circle.exp (0 + p.2 - 1 / 2) : ℂ).re at h1
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    add_sub_assoc, add_comm, Real.cos_add_pi, zero_add] at h1
  linarith [hcos p.2, hcos q.2]

/-- The cores of the two bands form a bounding pair. -/
theorem isBoundingPair_core : Surface.IsBoundingPair (range (band 0 (.inl rfl)).core)
    (range (band Real.pi (.inr rfl)).core) := by
  rw [range_core, range_core, Circle.exp_zero,
    show Circle.exp Real.pi = -1 from Circle.ext (by simp)]
  exact isBoundingPair

end Published2.TwicePuncturedTorus
