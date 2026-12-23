/-
The fundamental group of the torus without a point, free on the two coordinate circles.
-/
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Canon.Lemmas.FundamentalGroup.PuncturedTorus.Basic
import Canon.Surface.PuncturedTorus
import Mathlib.Analysis.Convex.PathConnected

/-!
# The fundamental group of the once-punctured torus

Paths of `Surface.puncturedTorus`, the torus without `(1, 1)`, are described by lifts to the plane
under `(s, t) ↦ (exp s, exp t)`; two paths with lifts joined by segments that miss the preimages
of the puncture are homotopic (`Surface.puncturedTorus.homotopic_of_lifts`).

The fundamental group at `(-1, -1)` is free on the classes of the two coordinate circles through
this point (`Surface.puncturedTorus.exists_mulEquiv_freeGroup`): the open set of the points with
both coordinates different from `1` is simply connected, and the two sheets `Re b < Re a` and
`Re a < Re b` are diamonds in angle coordinates round the open arcs `a = 1`, `b ≠ 1` and `b = 1`,
`a ≠ 1`.
-/

open Set Real unitInterval FundamentalGroup

namespace Surface.puncturedTorus

/-- The map `(s, t) ↦ (exp s, exp t)` of the plane to the torus. -/
noncomputable def expPair : C(ℝ × ℝ, Circle × Circle) :=
  ⟨fun v => (Circle.exp v.1, Circle.exp v.2), by fun_prop⟩

/-- The values of `expPair`. -/
@[simp] theorem expPair_apply (v : ℝ × ℝ) : expPair v = (Circle.exp v.1, Circle.exp v.2) := rfl

/-- An angle strictly between two consecutive multiples of `2π` does not give the point `1`. -/
theorem exp_ne_one {x : ℝ} (k : ℤ) (h0 : 2 * π * k < x) (h1 : x < 2 * π * (k + 1)) :
    Circle.exp x ≠ 1 := by
  intro h
  rw [← Circle.exp_zero] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := pi_pos
  have e : x = 2 * π * m := by linarith
  rw [e] at h0 h1
  have h2 : (k : ℝ) < m := lt_of_mul_lt_mul_left h0 (by positivity)
  have h3 : (m : ℝ) < k + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
  norm_cast at h2 h3
  omega

/-- An angle in `(0, 2π)` does not give the point `1`. -/
theorem exp_ne_one_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * π) : Circle.exp x ≠ 1 :=
  exp_ne_one 0 (by simpa using h0) (by simpa using h1)

/-- A non-zero angle in `[-π, π]` does not give the point `1`. -/
theorem exp_ne_one_of_abs_le {x : ℝ} (h : x ≠ 0) (h1 : |x| ≤ π) : Circle.exp x ≠ 1 := by
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hpi := pi_pos
  rcases lt_or_gt_of_ne h with h | h
  · exact exp_ne_one (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact exp_ne_one_of_mem h (by linarith)

/-- A point of the torus whose first coordinate is not `1` is not the puncture. -/
theorem ne_one_of_fst {p : Circle × Circle} (h : p.1 ≠ 1) : p ≠ 1 :=
  fun e => h (congrArg Prod.fst e)

/-- A point of the torus whose second coordinate is not `1` is not the puncture. -/
theorem ne_one_of_snd {p : Circle × Circle} (h : p.2 ≠ 1) : p ≠ 1 :=
  fun e => h (congrArg Prod.snd e)

/-- The plane path `P` is a lift of the path `p` of the punctured torus. -/
def IsLift {a b : puncturedTorus} {v w : ℝ × ℝ} (p : Path a b) (P : Path v w) : Prop :=
  ∀ t, (p t : Circle × Circle) = expPair (P t)

/-- Lifts of two composable paths concatenate to a lift of the composite. -/
theorem IsLift.trans {a b c : puncturedTorus} {u v w : ℝ × ℝ} {p : Path a b} {q : Path b c}
    {P : Path u v} {Q : Path v w} (hp : IsLift p P) (hq : IsLift q Q) :
    IsLift (p.trans q) (P.trans Q) := fun t => by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact hp _
  · exact hq _

/-- A lift run backwards is a lift of the reversed path. -/
theorem IsLift.symm {a b : puncturedTorus} {v w : ℝ × ℝ} {p : Path a b} {P : Path v w}
    (hp : IsLift p P) : IsLift p.symm P.symm :=
  fun t => hp (unitInterval.symm t)

/-- The constant path lifts a constant path. -/
theorem isLift_refl {a : puncturedTorus} {v : ℝ × ℝ} (h : (a : Circle × Circle) = expPair v) :
    IsLift (Path.refl a) (Path.refl v) :=
  fun _ => h

/-- Two paths of the punctured torus with lifts that have the same end points and are joined at
every moment by a segment missing the puncture are homotopic. -/
theorem homotopic_of_lifts {a b : puncturedTorus} {v w : ℝ × ℝ} {p q : Path a b}
    {P Q : Path v w} (hp : IsLift p P) (hq : IsLift q Q)
    (h : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, expPair ((1 - s) • P t + s • Q t) ≠ 1) : p.Homotopic q := by
  have hc : Continuous fun x : I × I =>
      expPair ((1 - (x.1 : ℝ)) • P x.2 + (x.1 : ℝ) • Q x.2) := by fun_prop
  refine ⟨{ toFun := fun x => ⟨_, h x.2 x.1 x.1.2⟩
            continuous_toFun := hc.subtype_mk fun x => h x.2 x.1 x.1.2
            map_zero_left := fun t => Subtype.ext ?_
            map_one_left := fun t => Subtype.ext ?_
            prop' := fun s t ht => Subtype.ext ?_ }⟩
  · simpa using (hp t).symm
  · simpa using (hq t).symm
  · show expPair ((1 - (s : ℝ)) • P t + (s : ℝ) • Q t) = (p t : Circle × Circle)
    rcases ht with rfl | rfl
    · rw [P.source, Q.source, ← add_smul, sub_add_cancel, one_smul, hp, P.source]
    · rw [P.target, Q.target, ← add_smul, sub_add_cancel, one_smul, hp, P.target]

/-- The path of the punctured torus with a given lift. -/
noncomputable def pathOfLift {a b : puncturedTorus} {v w : ℝ × ℝ} (P : Path v w)
    (h : ∀ t, expPair (P t) ≠ 1) (ha : (a : Circle × Circle) = expPair v)
    (hb : (b : Circle × Circle) = expPair w) : Path a b where
  toFun t := ⟨expPair (P t), h t⟩
  continuous_toFun := (expPair.continuous.comp P.continuous).subtype_mk h
  source' := Subtype.ext (show expPair (P 0) = a.1 by rw [P.source, ha])
  target' := Subtype.ext (show expPair (P 1) = b.1 by rw [P.target, hb])

/-- The given lift lifts the path it defines. -/
theorem isLift_pathOfLift {a b : puncturedTorus} {v w : ℝ × ℝ} (P : Path v w)
    (h : ∀ t, expPair (P t) ≠ 1) (ha : (a : Circle × Circle) = expPair v)
    (hb : (b : Circle × Circle) = expPair w) : IsLift (pathOfLift P h ha hb) P :=
  fun _ => rfl

/-- The coordinates of the segment between two points of the plane. -/
theorem segment_coord (v w : ℝ × ℝ) (t : I) :
    Path.segment v w t = ((1 - (t : ℝ)) * v.1 + t * w.1, (1 - (t : ℝ)) * v.2 + t * w.2) := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  rfl

/-- The base point `(-1, -1)`. -/
noncomputable def basePoint : puncturedTorus :=
  ⟨expPair (π, π), ne_one_of_fst (exp_ne_one_of_mem pi_pos (by linarith [pi_pos]))⟩

/-- The angle `3π` gives the same point as the angle `π`. -/
theorem exp_three_pi : Circle.exp (3 * π) = Circle.exp π :=
  Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩

/-- The angle `-π` gives the same point as the angle `π`. -/
theorem exp_neg_pi : Circle.exp (-π) = Circle.exp π :=
  Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

/-- The segment along the line `t = π` misses the puncture. -/
theorem expPair_segment_fst_ne_one (s s' : ℝ) (t : I) :
    expPair (Path.segment (s, π) (s', π) t) ≠ 1 := by
  rw [segment_coord]
  refine ne_one_of_snd ?_
  show Circle.exp ((1 - (t : ℝ)) * π + t * π) ≠ 1
  rw [← add_mul, sub_add_cancel, one_mul]
  exact exp_ne_one_of_mem pi_pos (by linarith [pi_pos])

/-- The segment along the line `s = π` misses the puncture. -/
theorem expPair_segment_snd_ne_one (s s' : ℝ) (t : I) :
    expPair (Path.segment (π, s) (π, s') t) ≠ 1 := by
  rw [segment_coord]
  refine ne_one_of_fst ?_
  show Circle.exp ((1 - (t : ℝ)) * π + t * π) ≠ 1
  rw [← add_mul, sub_add_cancel, one_mul]
  exact exp_ne_one_of_mem pi_pos (by linarith [pi_pos])

/-- The first coordinate circle through the base point. -/
noncomputable def loopFst : Path basePoint basePoint :=
  pathOfLift (Path.segment (π, π) (3 * π, π)) (expPair_segment_fst_ne_one π (3 * π)) rfl
    (by simp [basePoint, exp_three_pi])

/-- The second coordinate circle through the base point. -/
noncomputable def loopSnd : Path basePoint basePoint :=
  pathOfLift (Path.segment (π, π) (π, 3 * π)) (expPair_segment_snd_ne_one π (3 * π)) rfl
    (by simp [basePoint, exp_three_pi])

/-! ### The cover by a square and two diamonds -/

/-- The sheet `Re b < Re a` round the arc `a = 1`, `b ≠ 1`. -/
def diamond : Set (Circle × Circle) := {p | (p.2 : ℂ).re < (p.1 : ℂ).re}

/-- The points with both coordinates different from `1`. -/
def square : Set (Circle × Circle) := {p | p.1 ≠ 1 ∧ p.2 ≠ 1}

/-- The angle of a point of the circle measured from `exp c`. -/
noncomputable def angleFrom (c : ℝ) (a : Circle) : ℝ := Complex.arg (a / Circle.exp c : Circle)

/-- The angle from `exp c` gives the point back. -/
theorem exp_add_angleFrom (c : ℝ) (a : Circle) : Circle.exp (c + angleFrom c a) = a := by
  rw [Circle.exp_add, angleFrom, Circle.exp_arg, mul_div_cancel]

/-- The angle from `exp c` lies in `(-π, π]`. -/
theorem angleFrom_mem (c : ℝ) (a : Circle) : angleFrom c a ∈ Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- The angle of `exp (c + x)` from `exp c` is `x` when `|x| < π`. -/
theorem angleFrom_exp {c x : ℝ} (hx : |x| < π) : angleFrom c (Circle.exp (c + x)) = x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [angleFrom, Circle.exp_add, mul_div_cancel_left, Circle.arg_exp h1 h2.le]

/-- The image of a convex part of a window of angles is simply connected. -/
theorem isSimplyConnected_image {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hne : K.Nonempty)
    (hb : ∀ v ∈ K, |v.1| < π ∧ |v.2| < π) (c : ℝ × ℝ) :
    IsSimplyConnected ((fun v => expPair (c + v)) '' K) := by
  obtain ⟨v₀, hv₀⟩ := hne
  let θ : Circle × Circle → ℝ × ℝ := fun p => (angleFrom c.1 p.1, angleFrom c.2 p.2)
  have hθ : ∀ v ∈ K, θ (expPair (c + v)) = v := fun v hv =>
    Prod.ext (angleFrom_exp (hb v hv).1) (angleFrom_exp (hb v hv).2)
  refine PuncturedTorus.isSimplyConnected_of_deformation
    (fun q => expPair (c + ((1 - q.1) • θ q.2 + q.1 • v₀))) ?_ ?_ ?_
    (mem_image_of_mem _ hv₀) ?_
  · have hslit : ∀ (c x : ℝ), |x| < π →
        ContinuousAt (angleFrom c) (Circle.exp (c + x)) := by
      intro c x hx
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      have hne : (((Circle.exp (c + x) / Circle.exp c : Circle)) : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff_arg]
        refine ⟨fun h => ?_, Circle.coe_ne_zero _⟩
        have e : angleFrom c (Circle.exp (c + x)) = π := h
        rw [angleFrom_exp hx] at e
        linarith
      have hdiv : ContinuousAt (fun a : Circle => ((a / Circle.exp c : Circle) : ℂ))
          (Circle.exp (c + x)) := by fun_prop
      exact (Complex.continuousAt_arg hne).comp_of_eq hdiv rfl
    have hθc : ContinuousOn θ ((fun v => expPair (c + v)) '' K) := by
      rintro p ⟨v, hv, rfl⟩
      have h1 : ContinuousAt (fun q : Circle × Circle => angleFrom c.1 q.1) (expPair (c + v)) :=
        (hslit c.1 v.1 (hb v hv).1).comp_of_eq continuousAt_fst rfl
      have h2 : ContinuousAt (fun q : Circle × Circle => angleFrom c.2 q.2) (expPair (c + v)) :=
        (hslit c.2 v.2 (hb v hv).2).comp_of_eq continuousAt_snd rfl
      exact (h1.prodMk h2).continuousWithinAt
    refine expPair.continuous.comp_continuousOn (continuousOn_const.add ?_)
    refine ContinuousOn.add ?_ (by fun_prop)
    exact (continuousOn_const.sub continuousOn_fst).smul
      (hθc.comp continuousOn_snd fun q hq => hq.2)
  · rintro t ⟨h0, h1⟩ p ⟨v, hv, rfl⟩
    refine ⟨(1 - t) • v + t • v₀, hK hv hv₀ (by linarith) h0 (by ring), ?_⟩
    show _ = expPair (c + ((1 - t) • θ (expPair (c + v)) + t • v₀))
    rw [hθ v hv]
  · rintro p ⟨v, hv, rfl⟩
    show expPair (c + ((1 - (0 : ℝ)) • θ (expPair (c + v)) + (0 : ℝ) • v₀)) = _
    rw [hθ v hv, sub_zero, one_smul, zero_smul, add_zero]
  · intro p _
    simp

/-- The real part of `exp x`. -/
theorem re_exp (x : ℝ) : (Circle.exp x : ℂ).re = cos x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `exp x`. -/
theorem im_exp (x : ℝ) : (Circle.exp x : ℂ).im = sin x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The sheet is the image of the diamond `|s| + |t| < π` about `(0, π)`. -/
theorem mem_diamond_iff (v : ℝ × ℝ) (h1 : |v.1| ≤ π) (h2 : |v.2| ≤ π) :
    expPair ((0, π) + v) ∈ diamond ↔ |v.1| + |v.2| < π := by
  show (Circle.exp (π + v.2) : ℂ).re < (Circle.exp (0 + v.1) : ℂ).re ↔ _
  rw [re_exp, re_exp, zero_add, ← cos_abs v.1,
    show cos (π + v.2) = cos (π - |v.2|) by rw [cos_pi_sub, cos_abs, add_comm, cos_add_pi]]
  have := abs_nonneg v.2
  rw [strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ⟨abs_nonneg _, h1⟩]
  constructor <;> intro h <;> linarith

/-- The part of the sheet on one side of the arc, as an image. -/
theorem diamond_inter_eq (P : ℝ → Prop) :
    diamond ∩ {p | P (angleFrom 0 p.1)} =
      (fun v => expPair ((0, π) + v)) '' {v | |v.1| + |v.2| < π ∧ P v.1} := by
  ext p
  constructor
  · rintro ⟨hp, hP⟩
    have e : expPair ((0, π) + (angleFrom 0 p.1, angleFrom π p.2)) = p :=
      Prod.ext (exp_add_angleFrom 0 p.1) (exp_add_angleFrom π p.2)
    refine ⟨(angleFrom 0 p.1, angleFrom π p.2), ⟨?_, hP⟩, e⟩
    refine (mem_diamond_iff _ ?_ ?_).1 (e.symm ▸ hp)
    · exact abs_le.2 ⟨(angleFrom_mem 0 p.1).1.le, (angleFrom_mem 0 p.1).2⟩
    · exact abs_le.2 ⟨(angleFrom_mem π p.2).1.le, (angleFrom_mem π p.2).2⟩
  · rintro ⟨v, ⟨hv, hP⟩, rfl⟩
    have h1 := abs_nonneg v.1
    have h2 := abs_nonneg v.2
    refine ⟨(mem_diamond_iff v (by linarith) (by linarith)).2 hv, ?_⟩
    show P (angleFrom 0 (Circle.exp (0 + v.1)))
    rwa [angleFrom_exp (by linarith)]

/-- On the sheet, the sign of the imaginary part of `a` is the sign of the angle of `a`. -/
theorem im_lt_zero_iff_of_mem_diamond {p : Circle × Circle} (hp : p ∈ diamond) :
    ((p.1 : ℂ).im < 0 ↔ angleFrom 0 p.1 < 0) ∧ (0 < (p.1 : ℂ).im ↔ 0 < angleFrom 0 p.1) := by
  obtain ⟨v, ⟨hv, -⟩, rfl⟩ : p ∈ (fun v => expPair ((0, π) + v)) ''
      {v | |v.1| + |v.2| < π ∧ True} := (diamond_inter_eq fun _ => True).subset ⟨hp, trivial⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg v.2)) hv)
  show ((Circle.exp (0 + v.1) : ℂ).im < 0 ↔ angleFrom 0 (Circle.exp (0 + v.1)) < 0) ∧
    (0 < (Circle.exp (0 + v.1) : ℂ).im ↔ 0 < angleFrom 0 (Circle.exp (0 + v.1)))
  rw [angleFrom_exp (abs_lt.2 ⟨h1, h2⟩), im_exp, zero_add]
  rcases lt_trichotomy v.1 0 with h | h | h
  · have := sin_neg_of_neg_of_neg_pi_lt h h1
    exact ⟨iff_of_true this h, iff_of_false (not_lt.2 this.le) (not_lt.2 h.le)⟩
  · simp [h]
  · have := sin_pos_of_pos_of_lt_pi h h2
    exact ⟨iff_of_false (not_lt.2 this.le) (not_lt.2 h.le), iff_of_true this h⟩

/-- The diamond and its two halves are convex. -/
theorem convex_diamond_part {s : Set ℝ} (hs : Convex ℝ s) :
    Convex ℝ {v : ℝ × ℝ | |v.1| + |v.2| < π ∧ v.1 ∈ s} := by
  rintro v ⟨hv, hvs⟩ w ⟨hw, hws⟩ a b ha hb hab
  refine ⟨?_, hs hvs hws ha hb hab⟩
  have h1 : |a * v.1 + b * w.1| ≤ a * |v.1| + b * |w.1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h2 : |a * v.2 + b * w.2| ≤ a * |v.2| + b * |w.2| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  show |a * v.1 + b * w.1| + |a * v.2 + b * w.2| < π
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    subst hab
    simpa using hw
  · have h3 : a * (|v.1| + |v.2|) + b * (|w.1| + |w.2|) < (a + b) * π := by
      rw [add_mul a b π]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv ha')
        (mul_le_mul_of_nonneg_left hw.le hb)
    rw [hab, one_mul] at h3
    linarith

/-- The sheet, and its two sides, are simply connected. -/
theorem isSimplyConnected_diamond_part {s : Set ℝ} (hs : Convex ℝ s) {x : ℝ} (hx : x ∈ s)
    (hxπ : |x| < π) : IsSimplyConnected (diamond ∩ {p | angleFrom 0 p.1 ∈ s}) := by
  rw [diamond_inter_eq (· ∈ s)]
  refine isSimplyConnected_image (convex_diamond_part hs) ⟨(x, 0), by simpa using hxπ, hx⟩
    (fun v hv => ?_) _
  have h1 := abs_nonneg v.1
  have h2 := abs_nonneg v.2
  constructor <;> linarith [hv.1]

/-- The square is simply connected. -/
theorem isSimplyConnected_square : IsSimplyConnected square := by
  have h : square = (fun v => expPair ((π, π) + v)) '' (Ioo (-π) π ×ˢ Ioo (-π) π) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have key : ∀ a : Circle, a ≠ 1 → angleFrom π a ∈ Ioo (-π) π := fun a ha => by
        refine ⟨(angleFrom_mem π a).1, lt_of_le_of_ne (angleFrom_mem π a).2 fun e => ha ?_⟩
        rw [← exp_add_angleFrom π a, e, ← two_mul, Circle.exp_two_pi]
      exact ⟨(angleFrom π p.1, angleFrom π p.2), ⟨key _ h1, key _ h2⟩,
        Prod.ext (exp_add_angleFrom π p.1) (exp_add_angleFrom π p.2)⟩
    · rintro ⟨v, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      exact ⟨exp_ne_one_of_mem (show 0 < π + v.1 by linarith) (show π + v.1 < 2 * π by linarith),
        exp_ne_one_of_mem (show 0 < π + v.2 by linarith) (show π + v.2 < 2 * π by linarith)⟩
  rw [h]
  exact isSimplyConnected_image ((convex_Ioo _ _).prod (convex_Ioo _ _))
    ⟨(0, 0), by constructor <;> simp [pi_pos]⟩
    (fun v hv => ⟨abs_lt.2 hv.1, abs_lt.2 hv.2⟩) _

/-- The two sheets: `Re b < Re a` and `Re a < Re b`. -/
def sheet : Fin 2 → Set (Circle × Circle) := ![diamond, Prod.swap ⁻¹' diamond]

/-- The side of a sheet where the angle crossing it is negative. -/
def negSide : Fin 2 → Set (Circle × Circle) :=
  ![diamond ∩ {p | (p.1 : ℂ).im < 0}, Prod.swap ⁻¹' (diamond ∩ {p | (p.1 : ℂ).im < 0})]

/-- The side of a sheet where the angle crossing it is positive. -/
def posSide : Fin 2 → Set (Circle × Circle) :=
  ![diamond ∩ {p | 0 < (p.1 : ℂ).im}, Prod.swap ⁻¹' (diamond ∩ {p | 0 < (p.1 : ℂ).im})]

/-- A point of the circle with real part `1` is `1`. -/
theorem eq_one_of_re_eq {a : Circle} (h : (a : ℂ).re = 1) : a = 1 := by
  have h1 := Circle.re_sq_add_im_sq a
  rw [h] at h1
  exact Circle.ext (Complex.ext (by simpa using h) (by simp; nlinarith))

/-- A point of the sheet is not the puncture and has `b ≠ 1`; it has `a = 1` exactly when the
imaginary part of `a` vanishes. -/
theorem diamond_facts {p : Circle × Circle} (hp : p ∈ diamond) :
    p ≠ 1 ∧ p.2 ≠ 1 ∧ (p.1 = 1 ↔ (p.1 : ℂ).im = 0) := by
  have hp' : (p.2 : ℂ).re < (p.1 : ℂ).re := hp
  have h2 : p.2 ≠ 1 := fun h => by
    rw [h] at hp'
    have := (Circle.re_mem_Icc p.1).2
    simp at hp'
    linarith
  refine ⟨ne_one_of_snd h2, h2, fun h => by simp [h], fun h => ?_⟩
  have h1 := Circle.re_sq_add_im_sq p.1
  have h3 := (Circle.re_mem_Icc p.2).1
  rw [h] at h1
  refine eq_one_of_re_eq ?_
  nlinarith

/-- The meeting of the sheet with the square consists of its two sides. -/
theorem diamond_inter_square :
    diamond ∩ square = diamond ∩ {p | (p.1 : ℂ).im < 0} ∪ diamond ∩ {p | 0 < (p.1 : ℂ).im} := by
  ext p
  refine ⟨fun ⟨hd, ha, _⟩ => ?_, ?_⟩
  · rcases lt_or_gt_of_ne (fun h => ha ((diamond_facts hd).2.2.2 h)) with h | h
    exacts [Or.inl ⟨hd, h⟩, Or.inr ⟨hd, h⟩]
  · rintro (⟨hd, h⟩ | ⟨hd, h⟩) <;>
    · refine ⟨hd, fun e => ?_, (diamond_facts hd).2.1⟩
      simp [e] at h

/-- The exchange of the two factors preserves the square. -/
theorem swap_preimage_square : Prod.swap ⁻¹' square = square := by
  ext p
  exact and_comm

/-- The exchange of the two factors preserves simple connectedness. -/
theorem isSimplyConnected_swap {S : Set (Circle × Circle)} (hS : IsSimplyConnected S) :
    IsSimplyConnected (Prod.swap ⁻¹' S) := by
  have e : Prod.swap ⁻¹' S = (Homeomorph.prodComm Circle Circle) '' S := by
    rw [Homeomorph.image_eq_preimage_symm]
    rfl
  rw [e, (Homeomorph.prodComm Circle Circle).isEmbedding.isSimplyConnected_image]
  exact hS

/-- A subset of the torus avoiding the puncture is simply connected in the punctured torus when
it is in the torus. -/
theorem isSimplyConnected_preimage {S : Set (Circle × Circle)} (hS : ∀ p ∈ S, p ≠ 1)
    (h : IsSimplyConnected S) :
    IsSimplyConnected ((Subtype.val : puncturedTorus → Circle × Circle) ⁻¹' S) := by
  have e : (Subtype.val : puncturedTorus → Circle × Circle) '' (Subtype.val ⁻¹' S) = S := by
    rw [image_preimage_eq_inter_range, inter_eq_left]
    exact fun p hp => ⟨⟨p, hS p hp⟩, rfl⟩
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, e]
  exact h

/-- The sheets, with their sides, are open simply connected and avoid the puncture. -/
theorem sheet_facts (i : Fin 2) :
    (IsOpen (sheet i) ∧ IsOpen (negSide i) ∧ IsOpen (posSide i)) ∧
      (IsSimplyConnected (sheet i) ∧ IsSimplyConnected (negSide i) ∧
        IsSimplyConnected (posSide i)) ∧
      (∀ p ∈ sheet i, p ≠ 1) ∧ sheet i ∩ square = negSide i ∪ posSide i := by
  have hpi := pi_pos
  have ho : IsOpen diamond := isOpen_lt (by fun_prop) (by fun_prop)
  have ho1 : IsOpen (diamond ∩ {p | (p.1 : ℂ).im < 0}) :=
    ho.inter (isOpen_lt (by fun_prop) continuous_const)
  have ho2 : IsOpen (diamond ∩ {p | 0 < (p.1 : ℂ).im}) :=
    ho.inter (isOpen_lt continuous_const (by fun_prop))
  have hs : IsSimplyConnected diamond := by
    simpa using isSimplyConnected_diamond_part convex_univ (mem_univ 0) (by simpa using hpi)
  have hs1 : IsSimplyConnected (diamond ∩ {p | (p.1 : ℂ).im < 0}) := by
    have e : diamond ∩ {p | (p.1 : ℂ).im < 0} = diamond ∩ {p | angleFrom 0 p.1 ∈ Iio 0} :=
      Set.ext fun p => and_congr_right fun h => (im_lt_zero_iff_of_mem_diamond h).1
    rw [e]
    exact isSimplyConnected_diamond_part (convex_Iio 0)
      (show (-(π / 2)) ∈ Iio (0 : ℝ) by simp; linarith)
      (by rw [abs_neg, abs_of_pos] <;> linarith)
  have hs2 : IsSimplyConnected (diamond ∩ {p | 0 < (p.1 : ℂ).im}) := by
    have e : diamond ∩ {p | 0 < (p.1 : ℂ).im} = diamond ∩ {p | angleFrom 0 p.1 ∈ Ioi 0} :=
      Set.ext fun p => and_congr_right fun h => (im_lt_zero_iff_of_mem_diamond h).2
    rw [e]
    exact isSimplyConnected_diamond_part (convex_Ioi 0)
      (show π / 2 ∈ Ioi (0 : ℝ) by simp; linarith) (by rw [abs_of_pos] <;> linarith)
  fin_cases i
  · exact ⟨⟨ho, ho1, ho2⟩, ⟨hs, hs1, hs2⟩, fun p hp => (diamond_facts hp).1,
      diamond_inter_square⟩
  · refine ⟨⟨ho.preimage continuous_swap, ho1.preimage continuous_swap,
      ho2.preimage continuous_swap⟩, ⟨isSimplyConnected_swap hs, isSimplyConnected_swap hs1,
      isSimplyConnected_swap hs2⟩, fun p hp h => (diamond_facts hp).1 (by rw [h]; rfl), ?_⟩
    show Prod.swap ⁻¹' diamond ∩ square = _
    rw [← swap_preimage_square, ← preimage_inter, diamond_inter_square, preimage_union]
    rfl

/-- The square and the two sheets cover the punctured torus. -/
theorem mem_square_or_sheet {p : Circle × Circle} (hp : p ≠ 1) :
    p ∈ square ∨ ∃ i, p ∈ sheet i := by
  have key : ∀ a b : Circle, a = 1 → b ≠ 1 → (b : ℂ).re < (a : ℂ).re := fun a b ha hb => by
    rw [ha]
    exact lt_of_le_of_ne (Circle.re_mem_Icc b).2 fun h => hb (eq_one_of_re_eq h)
  by_cases h1 : p.1 = 1
  · exact Or.inr ⟨0, key p.1 p.2 h1 fun h2 => hp (Prod.ext h1 h2)⟩
  · by_cases h2 : p.2 = 1
    · exact Or.inr ⟨1, key p.2 p.1 h2 h1⟩
    · exact Or.inl ⟨h1, h2⟩

/-- The punctured torus is path connected. -/
instance : PathConnectedSpace puncturedTorus := by
  let v : puncturedTorus → Circle × Circle := Subtype.val
  have hY : IsPathConnected (v ⁻¹' square) :=
    (isSimplyConnected_preimage (fun p hp => ne_one_of_fst hp.1)
      isSimplyConnected_square).isPathConnected
  have hbase : basePoint ∈ v ⁻¹' square :=
    ⟨exp_ne_one_of_mem pi_pos (by linarith [pi_pos]),
      exp_ne_one_of_mem pi_pos (by linarith [pi_pos])⟩
  have key : ∀ p : puncturedTorus, Joined basePoint p := by
    intro p
    rcases mem_square_or_sheet p.2 with h | ⟨i, h⟩
    · exact (hY.joinedIn _ hbase _ h).joined
    · obtain ⟨-, ⟨hs, hn, -⟩, hne, hi⟩ := sheet_facts i
      obtain ⟨q, hq⟩ := hn.isPathConnected.nonempty
      have hq' : q ∈ sheet i ∩ square := hi ▸ Or.inl hq
      exact (hY.joinedIn _ hbase ⟨q, hne q hq'.1⟩ hq'.2).joined.trans
        ((isSimplyConnected_preimage hne hs).isPathConnected.joinedIn _ hq'.1 _ h).joined
  exact ⟨⟨basePoint⟩, fun p q => (key p).symm.trans (key q)⟩

/-- A coordinate circle crosses its sheet from the negative to the positive side. -/
theorem crossing {i : Fin 2} {l : Path basePoint basePoint} {f : ℝ → ℝ × ℝ} (hf : Continuous f)
    (hl : ∀ t : I, (l t : Circle × Circle) = expPair (f (π + t * (2 * π))))
    (hfne : ∀ x, expPair (f x) ≠ 1) (hbase : (basePoint : Circle × Circle) = expPair (f π))
    (hbase' : (basePoint : Circle × Circle) = expPair (f (3 * π)))
    (hsq : ∀ x, (π ≤ x ∧ x ≤ 3 * π / 2) ∨ (5 * π / 2 ≤ x ∧ x ≤ 3 * π) →
      expPair (f x) ∈ square)
    (hsheet : ∀ x, 3 * π / 2 ≤ x → x ≤ 5 * π / 2 → expPair (f x) ∈ sheet i)
    (hneg : expPair (f (3 * π / 2)) ∈ negSide i) (hpos : expPair (f (5 * π / 2)) ∈ posSide i)
    (hlin : ∀ (x y s : ℝ), expPair ((1 - s) • f x + s • f y) ≠ 1) :
    ∃ (a b : puncturedTorus) (ζm : Path basePoint a) (κ : Path a b) (ζp : Path basePoint b),
      (∀ t, (ζm t : Circle × Circle) ∈ square) ∧ (∀ t, (κ t : Circle × Circle) ∈ sheet i) ∧
      (∀ t, (ζp t : Circle × Circle) ∈ square) ∧ (a : Circle × Circle) ∈ negSide i ∧
      (b : Circle × Circle) ∈ posSide i ∧ ((ζm.trans κ).trans ζp.symm).Homotopic l := by
  have hpi := pi_pos
  let line : ∀ x y : ℝ, Path (f x) (f y) := fun x y =>
    ((Path.segment x y).map hf)
  have hline : ∀ x y : ℝ, ∀ t : I, line x y t = f ((1 - (t : ℝ)) * x + t * y) := fun x y t => by
    show f (Path.segment x y t) = _
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    rfl
  let pt : ℝ → puncturedTorus := fun x => ⟨expPair (f x), hfne x⟩
  have hne : ∀ x y : ℝ, ∀ t : I, expPair (line x y t) ≠ 1 := fun x y t => by
    rw [hline]; exact hfne _
  let ζm := pathOfLift (a := basePoint) (b := pt (3 * π / 2)) (line π (3 * π / 2)) (hne _ _)
    hbase rfl
  let κ := pathOfLift (a := pt (3 * π / 2)) (b := pt (5 * π / 2))
    (line (3 * π / 2) (5 * π / 2)) (hne _ _) rfl rfl
  let ζp := pathOfLift (a := basePoint) (b := pt (5 * π / 2)) (line (3 * π) (5 * π / 2)) (hne _ _)
    hbase' rfl
  refine ⟨_, _, ζm, κ, ζp, fun t => ?_, fun t => ?_, fun t => ?_, hneg, hpos, ?_⟩
  · show expPair (line π (3 * π / 2) t) ∈ square
    rw [hline]
    exact hsq _ (Or.inl ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩)
  · show expPair (line (3 * π / 2) (5 * π / 2) t) ∈ sheet i
    rw [hline]
    exact hsheet _ (by nlinarith [t.2.1]) (by nlinarith [t.2.2])
  · show expPair (line (3 * π) (5 * π / 2) t) ∈ square
    rw [hline]
    exact hsq _ (Or.inr ⟨by nlinarith [t.2.2], by nlinarith [t.2.1]⟩)
  · have hl' : IsLift l (line π (3 * π)) := fun t => by
      rw [hl, hline]
      congr 2
      ring
    refine homotopic_of_lifts (((isLift_pathOfLift _ _ _ _).trans (isLift_pathOfLift _ _ _ _)).trans
      (isLift_pathOfLift _ _ _ _).symm) hl' fun t s _ => ?_
    obtain ⟨x, hx⟩ : ∃ x, ((line π (3 * π / 2)).trans (line (3 * π / 2) (5 * π / 2))).trans
        (line (3 * π) (5 * π / 2)).symm t = f x := by
      have hsymm : ∀ x y : ℝ, ∀ u : I, ∃ z, (line x y).symm u = f z := fun x y u => ⟨_, rfl⟩
      rw [Path.trans_apply]
      split_ifs
      · rw [Path.trans_apply]
        split_ifs <;> exact ⟨_, hline _ _ _⟩
      · exact hsymm _ _ _
    rw [hx, hline]
    exact hlin _ _ _

/-- **The fundamental group of the punctured torus is free on the two coordinate circles.** -/
theorem exists_mulEquiv_freeGroup :
    ∃ ψ : FundamentalGroup puncturedTorus basePoint ≃* FreeGroup (Fin 2),
      ψ (fromPath (Path.Homotopic.Quotient.mk loopFst)) = FreeGroup.of 0 ∧
      ψ (fromPath (Path.Homotopic.Quotient.mk loopSnd)) = FreeGroup.of 1 := by
  have hpi := pi_pos
  let v : puncturedTorus → Circle × Circle := Subtype.val
  have hv : Continuous v := continuous_subtype_val
  have hsub : ∀ i, ∀ p ∈ negSide i ∪ posSide i, p ≠ 1 := fun i p hp => by
    rw [← (sheet_facts i).2.2.2] at hp
    exact (sheet_facts i).2.2.1 p hp.1
  obtain ⟨ψ, -, -, -, -, -, -, hgen⟩ := exists_mulEquiv_cocycle_of_sheets_univ
    (T := puncturedTorus) (Y₀ := v ⁻¹' square) (O := fun i => v ⁻¹' sheet i)
    (Sm := fun i => v ⁻¹' negSide i) (Sp := fun i => v ⁻¹' posSide i)
    (((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)).preimage hv)
    (fun i => (sheet_facts i).1.1.preimage hv)
    (eq_univ_of_forall fun p => by
      rcases mem_square_or_sheet p.2 with h | ⟨i, h⟩
      exacts [Or.inl h, Or.inr (mem_iUnion.2 ⟨i, h⟩)])
    (isSimplyConnected_preimage (fun p hp => ne_one_of_fst hp.1) isSimplyConnected_square)
    (fun i => isSimplyConnected_preimage (sheet_facts i).2.2.1 (sheet_facts i).2.1.1)
    (fun i j hij => Disjoint.preimage _ (by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      all_goals exact Set.disjoint_left.2 fun p hp hq => lt_asymm (α := ℝ) hp hq))
    (fun i => (sheet_facts i).1.2.1.preimage hv)
    (fun i => (sheet_facts i).1.2.2.preimage hv)
    (fun i => by rw [← preimage_inter, (sheet_facts i).2.2.2, preimage_union])
    (fun i => Disjoint.preimage _ (by
      fin_cases i <;>
        exact Set.disjoint_left.2 fun p hp hq => lt_asymm (α := ℝ) hp.2 hq.2))
    (fun i => (isSimplyConnected_preimage (fun p hp => hsub i p (Or.inl hp))
      (sheet_facts i).2.1.2.1).isPathConnected)
    (fun i => (isSimplyConnected_preimage (fun p hp => hsub i p (Or.inr hp))
      (sheet_facts i).2.1.2.2).isPathConnected)
    (y₀ := basePoint)
    (show (expPair (π, π)).1 ≠ 1 ∧ (expPair (π, π)).2 ≠ 1 from
      ⟨exp_ne_one_of_mem hpi (by linarith), exp_ne_one_of_mem hpi (by linarith)⟩)
  have hmid : ∀ x : ℝ, 3 * π / 2 ≤ x → x ≤ 5 * π / 2 →
      (Circle.exp π : ℂ).re < (Circle.exp x : ℂ).re := by
    intro x h1 h2
    rw [re_exp, re_exp, cos_pi, ← cos_sub_two_pi]
    linarith [cos_nonneg_of_mem_Icc (x := x - 2 * π) ⟨by linarith, by linarith⟩]
  have hside : ∀ x : ℝ, (π ≤ x ∧ x ≤ 3 * π / 2) ∨ (5 * π / 2 ≤ x ∧ x ≤ 3 * π) →
      Circle.exp x ≠ 1 := by
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact exp_ne_one_of_mem (by linarith) (by linarith)
    · exact exp_ne_one 1 (by push_cast; linarith) (by push_cast; linarith)
  have hbp : Circle.exp π ≠ 1 := exp_ne_one_of_mem hpi (by linarith)
  have hm : (Circle.exp (3 * π / 2) : ℂ).im < 0 := by
    rw [im_exp, show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    norm_num
  have hp : 0 < (Circle.exp (5 * π / 2) : ℂ).im := by
    rw [im_exp, show 5 * π / 2 = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two]
    norm_num
  refine ⟨ψ, ?_, ?_⟩
  · obtain ⟨a, b, ζm, κ, ζp, h1, h2, h3, h4, h5, h6⟩ := crossing (i := 0) (l := loopFst)
      (f := fun x => (x, π)) (by fun_prop) (fun t => by
        show expPair (Path.segment (π, π) (3 * π, π) t) = _
        rw [segment_coord]
        congr 2 <;> ring) (fun x => ne_one_of_snd hbp) rfl
      (by simp [basePoint, exp_three_pi]) (fun x hx => ⟨hside x hx, hbp⟩)
      (fun x h h' => hmid x h h')
      ⟨hmid _ le_rfl (by linarith), hm⟩ ⟨hmid _ (by linarith) le_rfl, hp⟩
      (fun x y s => ne_one_of_snd (show Circle.exp ((1 - s) * π + s * π) ≠ 1 by
        rwa [← add_mul, sub_add_cancel, one_mul]))
    rw [← Path.Homotopic.Quotient.eq.2 h6]
    exact hgen 0 ζm κ ζp h1 h2 h3 h4 h5
  · obtain ⟨a, b, ζm, κ, ζp, h1, h2, h3, h4, h5, h6⟩ := crossing (i := 1) (l := loopSnd)
      (f := fun x => (π, x)) (by fun_prop) (fun t => by
        show expPair (Path.segment (π, π) (π, 3 * π) t) = _
        rw [segment_coord]
        congr 2 <;> ring) (fun x => ne_one_of_fst hbp) rfl
      (by simp [basePoint, exp_three_pi]) (fun x hx => ⟨hbp, hside x hx⟩)
      (fun x h h' => hmid x h h')
      ⟨hmid _ le_rfl (by linarith), hm⟩ ⟨hmid _ (by linarith) le_rfl, hp⟩
      (fun x y s => ne_one_of_fst (show Circle.exp ((1 - s) * π + s * π) ≠ 1 by
        rwa [← add_mul, sub_add_cancel, one_mul]))
    rw [← Path.Homotopic.Quotient.eq.2 h6]
    exact hgen 1 ζm κ ζp h1 h2 h3 h4 h5

end Surface.puncturedTorus
