import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Canon.Lemmas.KhovanovRozansky.Twist
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two chords and a twist that pushes one across the other

Two parallel chords of the ball, the upper one bent upwards, and an isotopy of space that turns
every horizontal circle inside a vertical cylinder by an angle depending on its radius and height.
At the end of the isotopy the projection of the bent chord crosses that of the straight one
twice; this is the example of a tangency move for the tests of movies.
-/

open Set Topology OneCobordism

namespace KhovanovRozansky.TangencyModel

open FlatStrip
open Twist (rot sq_rot rot_zero)

/-- The four ends of the chords: the plus points are the `(a, true)`, on the right. -/
noncomputable def ends : Bool × Bool ↪ ℝ × ℝ where
  toFun i := (if i.2 then 399 / 401 else -399 / 401, if i.1 then 40 / 401 else -40 / 401)
  inj' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    cases a <;> cases a' <;> cases b <;> cases b' <;> simp [Prod.ext_iff] at h ⊢ <;> linarith

/-- The orientations of the four ends. -/
def signs : Bool × Bool → ℤˣ := fun i => if i.2 then 1 else -1

/-- The orientations of the four ends are balanced. -/
theorem signs_balanced : IsBalanced signs := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The row of the minus point at which an arc starts. -/
def row (t : Tail (OrientedZeroManifold.std 0) (zeroManifold signs signs_balanced)) : Bool :=
  t.elim (fun x => isEmptyElim x.1) fun y => y.1.1

/-- A tail is the minus point in its row. -/
theorem eq_of_row {t : Tail (OrientedZeroManifold.std 0) (zeroManifold signs signs_balanced)} :
    t = .inr ⟨(row t, false), by cases row t <;> rfl⟩ := by
  rcases t with x | ⟨⟨a, b⟩, hb⟩
  · exact isEmptyElim x.1
  · cases b
    · rfl
    · cases a <;> exact absurd hb (by decide)

/-- Two arcs, each from the left end to the right end of its row. -/
def rowsObj : OneManifold (Bool × Bool) signs signs_balanced where
  arc :=
    { toFun := fun t => .inr ⟨(row t, true), by cases row t <;> rfl⟩
      invFun := fun h => h.elim (fun x => isEmptyElim x.1) fun y =>
        .inr ⟨(y.1.1, false), by cases y.1.1 <;> rfl⟩
      left_inv := fun t => by exact (eq_of_row (t := t)).symm
      right_inv := by
        rintro (x | ⟨⟨a, b⟩, hb⟩)
        · exact isEmptyElim x.1
        · cases b
          · cases a <;> exact absurd hb (by decide)
          · rfl }
  circles := 0

/-- The point with the abscissa `x` of the chord in the row `a`: the upper chord is bent up. -/
noncomputable def chordPoint (a : Bool) (x : ℝ) : (ℝ × ℝ) × ℝ :=
  ((x, if a then 40 / 401 else -40 / 401), if a then ((399 / 401) ^ 2 - x ^ 2) / 2 else 0)

/-- The abscissa of the point with parameter `u`. -/
noncomputable def abscissa (u : ℝ) : ℝ := -399 / 401 + u * (798 / 401)

/-- A chord is a continuously differentiable path. -/
theorem contDiff_chord (a : Bool) : ContDiff ℝ 1 fun u => chordPoint a (abscissa u) := by
  cases a <;> simp only [chordPoint, abscissa, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- A chord has a velocity that never vanishes. -/
theorem deriv_chord_ne (a : Bool) (u : ℝ) : deriv (fun u => chordPoint a (abscissa u)) u ≠ 0 := by
  intro h
  have h1 : HasDerivAt abscissa (798 / 401) u :=
    (((hasDerivAt_id u).mul_const (798 / 401 : ℝ)).const_add (-399 / 401)).congr_deriv (one_mul _)
  have h2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt u
      ((contDiff_chord a).differentiable one_ne_zero u).hasDerivAt
  rw [h, map_zero] at h2
  have h3 := h1.unique (show HasDerivAt abscissa 0 u from h2)
  norm_num at h3

/-- The two chords. -/
noncomputable def chords : BallTangle ends signs signs_balanced where
  onCircle i := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [ends]
  N := rowsObj
  emb := arcMap rowsObj (fun t u => chordPoint (row t) (abscissa u)) 0
  isEmbedding := isEmbedding_arcMap rowsObj rfl _ _
    (fun t => (contDiff_chord (row t)).continuous.comp continuous_subtype_val) (by
      intro t t' u u' h
      have h1 : abscissa u = abscissa u' := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h
      have h2 : (if row t then (40 / 401 : ℝ) else -40 / 401) =
          if row t' then 40 / 401 else -40 / 401 :=
        congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) h
      refine ⟨?_, Subtype.ext (by simp only [abscissa] at h1; linarith)⟩
      rw [eq_of_row (t := t), eq_of_row (t := t')]
      congr 2
      revert h2
      cases row t <;> cases row t' <;> intro h2 <;> first | rfl | norm_num at h2)
  boundary i := by
    rcases i with ⟨a, b⟩
    cases b
    · refine (congrArg _ (boundary_inr_of_not_isPlus rowsObj
        (y := ((a, false) : Bool × Bool)) rfl)).trans ?_
      rw [arcMap_inl]
      cases a <;> norm_num [chordPoint, ends, row, abscissa]
    · have ht : row (rowsObj.arc.symm (.inr ⟨(a, true), rfl⟩)) = a := rfl
      refine (congrArg _ (boundary_inr_of_isPlus rowsObj
        (y := ((a, true) : Bool × Bool)) rfl)).trans ?_
      rw [arcMap_inl, ht]
      cases a <;> norm_num [chordPoint, ends, abscissa]
  interior x hx := by
    obtain ⟨t, u, rfl, h0, h1⟩ := exists_of_notMem_range_boundary rowsObj rfl hx
    rw [arcMap_inl]
    have hq : 0 < (399 / 401) ^ 2 - abscissa u ^ 2 := by simp only [abscissa]; nlinarith
    cases row t <;> simp only [chordPoint, Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg (abscissa u)]
  regular := ⟨fun t => ⟨fun u => chordPoint (row t) (abscissa u), contDiff_chord _,
    deriv_chord_ne _, fun _ => rfl⟩, fun j => j.elim0⟩

/-- The square of the radius of the cylinder of the twist. -/
noncomputable def radiusSq : ℝ := 1 / 4 + (40 / 401) ^ 2

/-- The twist turns a point by an angle that grows with the square of its height. -/
theorem contDiff_rate : ContDiff ℝ 1 fun z : ℝ => 64 * z ^ 2 := by fun_prop

/-- The tangent of half the angle by which the point `v` is turned at the time `t`. -/
noncomputable abbrev halfTan (t : ℝ) (v : (ℝ × ℝ) × ℝ) : ℝ :=
  Twist.halfTan (fun z => 64 * z ^ 2) radiusSq t v

/-- The twist at the time `t`. -/
noncomputable abbrev twist (t : ℝ) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
  Twist.twist contDiff_rate radiusSq t

/-- The chords after the twist. -/
noncomputable def pushed : BallTangle ends signs signs_balanced :=
  Twist.twisted contDiff_rate chords (r := radiusSq) (by norm_num [radiusSq])

/-- The closed disc below the cylinder of the twist. -/
noncomputable def disc : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 ≤ radiusSq}

/-- The plane as the complex numbers, the disc becoming the unit disc. -/
noncomputable def discHomeomorph : ℝ × ℝ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.symm.trans
    (Homeomorph.mulLeft₀ ((Real.sqrt radiusSq)⁻¹ : ℂ) (by simp [radiusSq]; positivity))

/-- The norm in the new coordinates. -/
theorem norm_discHomeomorph (x : ℝ × ℝ) :
    ‖discHomeomorph x‖ ^ 2 = (x.1 ^ 2 + x.2 ^ 2) / radiusSq := by
  show ‖((Real.sqrt radiusSq)⁻¹ : ℂ) * (⟨x.1, x.2⟩ : ℂ)‖ ^ 2 = _
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num [radiusSq]), Complex.sq_norm, Complex.normSq_mk]
  ring

/-- The disc is the preimage of the unit disc. -/
theorem disc_eq_preimage : disc = discHomeomorph ⁻¹' Metric.closedBall 0 1 := by
  ext x
  have hr : (0 : ℝ) < radiusSq := by norm_num [radiusSq]
  have h := norm_discHomeomorph x
  rw [eq_div_iff hr.ne'] at h
  rw [mem_preimage, mem_closedBall_zero_iff, ← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  show x.1 ^ 2 + x.2 ^ 2 ≤ radiusSq ↔ _
  constructor <;> intro h' <;> nlinarith

/-- The interior of the disc. -/
theorem interior_disc : interior disc = {x | x.1 ^ 2 + x.2 ^ 2 < radiusSq} := by
  rw [disc_eq_preimage, ← discHomeomorph.preimage_interior, interior_closedBall _ one_ne_zero]
  ext x
  have hr : (0 : ℝ) < radiusSq := by norm_num [radiusSq]
  have h := norm_discHomeomorph x
  rw [eq_div_iff hr.ne'] at h
  rw [mem_preimage, mem_ball_zero_iff, ← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  show _ ↔ x.1 ^ 2 + x.2 ^ 2 < radiusSq
  constructor <;> intro h' <;> nlinarith

/-- The rim of the disc. -/
theorem mem_frontier_disc {x : ℝ × ℝ} : x ∈ frontier disc ↔ x.1 ^ 2 + x.2 ^ 2 = radiusSq := by
  have hc : IsClosed disc := isClosed_le (by fun_prop) continuous_const
  rw [hc.frontier_eq, interior_disc]
  show (x.1 ^ 2 + x.2 ^ 2 ≤ radiusSq ∧ ¬ x.1 ^ 2 + x.2 ^ 2 < radiusSq) ↔ _
  exact ⟨fun h => le_antisymm h.1 (not_lt.1 h.2), fun h => ⟨h.le, h.ge.not_gt⟩⟩

/-- Where the twisted upper chord meets the lower one: twice, at the negatives of the two roots
in `(0, 1 / 2)` of this polynomial minus `40 / 401`. -/
noncomputable def height (u : ℝ) : ℝ := 16 * u * (((399 / 401) ^ 2 - u ^ 2) * (1 / 4 - u ^ 2)) ^ 2

/-- The polynomial takes the value `40 / 401` exactly twice in `(0, 1 / 2)`. -/
theorem exists_two_roots : ∃ u₁ u₂ : ℝ, u₁ < u₂ ∧
    ∀ u ∈ Ioo (0 : ℝ) (1 / 2), height u = 40 / 401 ↔ u = u₁ ∨ u = u₂ := by
  have hc : Continuous height := by unfold height; fun_prop
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 5) hc.continuousOn
    (show (40 / 401 : ℝ) ∈ Ioo (height 0) (height (1 / 5)) by norm_num [height])
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
    hc.continuousOn
    (show (40 / 401 : ℝ) ∈ Ioo (height (1 / 2)) (height (1 / 5)) by norm_num [height])
  have hd : ∀ u, HasDerivAt height (16 * (((399 / 401) ^ 2 - u ^ 2) * (1 / 4 - u ^ 2)) *
      ((399 / 401) ^ 2 / 4 - (5 * (399 / 401) ^ 2 + 5 / 4) * u ^ 2 + 9 * u ^ 4)) u := by
    intro u
    have h1 := ((hasDerivAt_pow 2 u).const_sub ((399 / 401 : ℝ) ^ 2)).mul
      ((hasDerivAt_pow 2 u).const_sub (1 / 4 : ℝ))
    refine (((hasDerivAt_id u).const_mul 16).mul (h1.pow 2)).congr_deriv ?_
    simp
    ring
  -- between two roots the second factor of the derivative vanishes, and it does so once
  have hz : ∀ x y : ℝ, 0 < x → x < y → y < 1 / 2 → height x = height y →
      ∃ c ∈ Ioo x y,
        (399 / 401 : ℝ) ^ 2 / 4 - (5 * (399 / 401) ^ 2 + 5 / 4) * c ^ 2 + 9 * c ^ 4 = 0 := by
    intro x y hx hxy hy he
    obtain ⟨c, hc', h0⟩ := exists_hasDerivAt_eq_zero hxy hc.continuousOn he fun u _ => hd u
    refine ⟨c, hc', (mul_eq_zero.1 h0).resolve_left ?_⟩
    have : c < 1 / 2 := hc'.2.trans hy
    have : 0 < c := hx.trans hc'.1
    have : c ^ 2 < 1 / 4 := by nlinarith
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by nlinarith) (by linarith))
  have h3 : ∀ x y z : ℝ, 0 < x → x < y → y < z → z < 1 / 2 → height x = height y →
      height y = height z → False := by
    intro x y z hx hxy hyz hz' h1 h2
    obtain ⟨c, hc1, e1⟩ := hz x y hx hxy (hyz.trans hz') h1
    obtain ⟨e, he1, e2⟩ := hz y z (hx.trans hxy) hyz hz' h2
    have hce : c < e := hc1.2.trans he1.1
    have hc0 : 0 < c := hx.trans hc1.1
    have he : e < 1 / 2 := he1.2.trans hz'
    have he2 : e ^ 2 < 1 / 4 := by nlinarith
    have hc2 : c ^ 2 < e ^ 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hc2) (show (0 : ℝ) <
      5 * (399 / 401) ^ 2 + 5 / 4 - 9 * (c ^ 2 + e ^ 2) by nlinarith)]
  refine ⟨a, b, ha.2.trans hb.1, fun u hu => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hne
    obtain ⟨h1, h2⟩ := not_or.1 hne
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact h3 u a b hu.1 h1 (ha.2.trans hb.1) hb.2 (h.trans ha'.symm) (ha'.trans hb'.symm)
    rcases lt_or_gt_of_ne h2 with h2 | h2
    · exact h3 a u b ha.1 h1 h2 hb.2 (ha'.trans h.symm) (h.trans hb'.symm)
    · exact h3 a b u ha.1 (ha.2.trans hb.1) h2 hu.2 (ha'.trans hb'.symm) (hb'.trans h.symm)
  · rintro (rfl | rfl)
    exacts [ha', hb']

/-- The distance from the axis squared of a point of the chords. -/
theorem sq_chordPoint (a : Bool) (x : ℝ) :
    (chordPoint a x).1.1 ^ 2 + (chordPoint a x).1.2 ^ 2 = x ^ 2 + (40 / 401) ^ 2 := by
  cases a <;> simp only [chordPoint, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Over the disc the twist turns the upper chord, at the abscissa `x`, by the tangent of half the
angle `height x / x`; it does not move the lower chord. -/
theorem halfTan_chordPoint {x : ℝ} (hx : x ^ 2 ≤ 1 / 4) :
    x * halfTan 1 (chordPoint true x) = height x ∧ halfTan 1 (chordPoint false x) = 0 := by
  refine ⟨?_, by simp [Twist.halfTan, chordPoint]⟩
  have e : radiusSq - ((chordPoint true x).1.1 ^ 2 + (chordPoint true x).1.2 ^ 2) =
      1 / 4 - x ^ 2 := by rw [sq_chordPoint, radiusSq]; ring
  rw [halfTan, Twist.halfTan, e, max_eq_left (by linarith)]
  simp only [chordPoint, height, ↓reduceIte]
  ring

/-- A point of the twisted upper chord lies over one of the lower chord exactly where the
polynomial takes the value `40 / 401`, and then both have the same abscissa. -/
theorem fst_twist_eq_iff {x y : ℝ} (hx : x ^ 2 ≤ 1 / 4) :
    (twist 1 (chordPoint true x)).1 = (twist 1 (chordPoint false y)).1 ↔
      y = x ∧ height (-x) = 40 / 401 := by
  set k := halfTan 1 (chordPoint true x) with hk
  have hkx : x * k = height x := (halfTan_chordPoint hx).1
  have hodd : height (-x) = -height x := by simp only [height]; ring
  have hl : halfTan 1 (chordPoint false y) = 0 := by simp [Twist.halfTan, chordPoint]
  have hpos : (0 : ℝ) < 1 + k ^ 2 := by positivity
  show (rot k (chordPoint true x)).1 = (rot (halfTan 1 _) (chordPoint false y)).1 ↔ _
  rw [hl, rot_zero, hodd]
  simp only [rot, chordPoint, ↓reduceIte, Bool.false_eq_true, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_eq_iff hpos.ne'] at h1 h2
    have e : x * k + 40 / 401 = 0 := by nlinarith
    refine ⟨?_, by linarith⟩
    apply mul_right_cancel₀ hpos.ne'
    linear_combination -h1 - 2 * k * e
  · rintro ⟨hyx, h⟩
    subst y
    have e : x * k + 40 / 401 = 0 := by linarith
    rw [div_eq_iff hpos.ne', div_eq_iff hpos.ne']
    exact ⟨by linear_combination -2 * k * e, by linear_combination 2 * e⟩

/-- Two points of one twisted chord with the same projection are equal. -/
theorem injective_fst_twist (a : Bool) {x y : ℝ}
    (h : (twist 1 (chordPoint a x)).1 = (twist 1 (chordPoint a y)).1) : x = y := by
  have hr : x ^ 2 = y ^ 2 := by
    have h1 := sq_rot (halfTan 1 (chordPoint a x)) (chordPoint a x)
    have h2 := sq_rot (halfTan 1 (chordPoint a y)) (chordPoint a y)
    rw [sq_chordPoint] at h1 h2
    have h' : (rot (halfTan 1 (chordPoint a x)) (chordPoint a x)).1 =
        (rot (halfTan 1 (chordPoint a y)) (chordPoint a y)).1 := h
    rw [h', h2] at h1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hr with h' | h'
  · exact h'
  subst h'
  have hk : halfTan 1 (chordPoint a (-y)) = halfTan 1 (chordPoint a y) := by
    cases a <;> simp [Twist.halfTan, chordPoint]
  have e : twist 1 (chordPoint a (-y)) = twist 1 (chordPoint a y) := by
    refine Prod.ext h ?_
    show (chordPoint a (-y)).2 = (chordPoint a y).2
    cases a <;> simp [chordPoint]
  simpa [chordPoint] using congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) ((twist 1).injective e)

/-- The pushed chords have exactly two double points over the disc. -/
theorem ncard_doublePoints :
    ({x | ∃ y y', y ≠ y' ∧ (twist 1 (chords.emb y)).1 = x ∧ (twist 1 (chords.emb y')).1 = x} ∩
      disc).ncard = 2 := by
  obtain ⟨u₁, u₂, hlt, hroot⟩ := exists_two_roots
  have hrow : ∀ t t' : Tail (OrientedZeroManifold.std 0) (zeroManifold signs signs_balanced),
      row t = row t' → t = t' := by
    intro t t' h
    rw [eq_of_row (t := t), eq_of_row (t := t')]
    simp only [h]
  have hset : {x | ∃ y y', y ≠ y' ∧ (twist 1 (chords.emb y)).1 = x ∧
      (twist 1 (chords.emb y')).1 = x} ∩ disc = {(-u₁, -40 / 401), (-u₂, -40 / 401)} := by
    have hlow : ∀ x, (twist 1 (chordPoint false x)).1 = (x, -40 / 401) := by
      intro x
      show (rot (halfTan 1 (chordPoint false x)) _).1 = _
      rw [show halfTan 1 (chordPoint false x) = 0 by simp [Twist.halfTan, chordPoint], rot_zero]
      simp [chordPoint]
    ext x
    constructor
    · rintro ⟨⟨y, y', hne, hy, hy'⟩, hx⟩
      rcases y with ⟨t, w⟩ | ⟨j, -⟩
      swap
      · exact j.elim0
      rcases y' with ⟨t', w'⟩ | ⟨j, -⟩
      swap
      · exact j.elim0
      have key : ∀ a b, (twist 1 (chordPoint true a)).1 = x →
          (twist 1 (chordPoint false b)).1 = x → x = (-u₁, -40 / 401) ∨ x = (-u₂, -40 / 401) := by
        intro a b ha hb
        have hxa := sq_rot (halfTan 1 (chordPoint true a)) (chordPoint true a)
        rw [sq_chordPoint, show (rot (halfTan 1 (chordPoint true a)) (chordPoint true a)).1 = x
          from ha] at hxa
        have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ radiusSq := hx
        rw [hxa, radiusSq] at hx'
        obtain ⟨rfl, hh⟩ := (fst_twist_eq_iff (x := a) (by linarith)).1 (ha.trans hb.symm)
        rw [hlow] at hb
        have h0 : 0 < -b := by
          by_contra hn
          simp only [height] at hh
          nlinarith [sq_nonneg (((399 / 401 : ℝ) ^ 2 - (-b) ^ 2) * (1 / 4 - (-b) ^ 2))]
        have h1 : -b < 1 / 2 := by
          refine lt_of_le_of_ne (by nlinarith) fun h => ?_
          rw [h] at hh
          norm_num [height] at hh
        rcases (hroot _ ⟨h0, h1⟩).1 hh with h | h <;> rw [← h, ← hb, neg_neg]
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hy1 : (twist 1 (chordPoint (row t) (abscissa w))).1 = x := hy
      have hy2 : (twist 1 (chordPoint (row t') (abscissa w'))).1 = x := hy'
      cases ht : row t <;> cases ht' : row t' <;> rw [ht] at hy1 <;> rw [ht'] at hy2
      case false.true => exact key _ _ hy2 hy1
      case true.false => exact key _ _ hy1 hy2
      all_goals
        exfalso
        refine hne ?_
        obtain rfl : t = t' := hrow t t' (ht.trans ht'.symm)
        obtain rfl : w = w' := Subtype.ext (by
          have h := injective_fst_twist _ (hy1.trans hy2.symm)
          simp only [abscissa] at h
          linarith)
        rfl
    · intro hx
      have hu : ∀ u, u = u₁ ∨ u = u₂ → u ∈ Ioo (0 : ℝ) (1 / 2) →
          ((-u, -40 / 401) : ℝ × ℝ) ∈ {x | ∃ y y', y ≠ y' ∧ (twist 1 (chords.emb y)).1 = x ∧
      (twist 1 (chords.emb y')).1 = x} ∩ disc := by
        intro u hu hmem
        have hh := (hroot u hmem).2 hu
        obtain ⟨h0, h1⟩ := hmem
        have hm : ∀ a, ∃ w : unitInterval, abscissa w = -u ∧ ∃ y : rowsObj.space,
            twist 1 (chords.emb y) = twist 1 (chordPoint a (-u)) := by
          intro a
          refine ⟨⟨(-u + 399 / 401) * (401 / 798), by nlinarith, by nlinarith⟩,
            by simp only [abscissa]; ring, .inl ⟨.inr ⟨(a, false), by cases a <;> rfl⟩,
            ⟨(-u + 399 / 401) * (401 / 798), by nlinarith, by nlinarith⟩⟩, ?_⟩
          show twist 1 (chordPoint a (abscissa _)) = _
          simp only [abscissa]
          ring_nf
        obtain ⟨-, -, y, hy⟩ := hm true
        obtain ⟨-, -, y', hy'⟩ := hm false
        have e : (twist 1 (chordPoint true (-u))).1 = (twist 1 (chordPoint false (-u))).1 :=
          (fst_twist_eq_iff (by nlinarith)).2 ⟨rfl, by rw [neg_neg]; exact hh⟩
        refine ⟨⟨y, y', fun hyy => ?_, by rw [hy, e, hlow], by rw [hy', hlow]⟩, ?_⟩
        · rw [hyy, hy'] at hy
          have := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) ((twist 1).injective hy)
          norm_num [chordPoint] at this
        · show (-u) ^ 2 + (-40 / 401) ^ 2 ≤ radiusSq
          rw [radiusSq]
          nlinarith
      obtain ⟨a, ha⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 5)
        (f := height) (by unfold height; fun_prop)
        (show (40 / 401 : ℝ) ∈ Ioo (height 0) (height (1 / 5)) by norm_num [height])
      obtain ⟨b, hb⟩ := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
        (f := height) (by unfold height; fun_prop)
        (show (40 / 401 : ℝ) ∈ Ioo (height (1 / 2)) (height (1 / 5)) by norm_num [height])
      have ha' : a = u₁ ∨ a = u₂ := (hroot a ⟨ha.1.1, by linarith [ha.1.2]⟩).1 ha.2
      have hb' : b = u₁ ∨ b = u₂ := (hroot b ⟨by linarith [hb.1.1], hb.1.2⟩).1 hb.2
      have hab : a < b := ha.1.2.trans hb.1.1
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        try (exfalso; linarith)
      rcases hx with rfl | rfl
      · exact hu _ (Or.inl rfl) ⟨ha.1.1, by linarith [ha.1.2]⟩
      · exact hu _ (Or.inr rfl) ⟨by linarith [hb.1.1], hb.1.2⟩
  rw [hset, ncard_pair fun e => hlt.ne (neg_inj.1 (congrArg Prod.fst e))]

end KhovanovRozansky.TangencyModel
