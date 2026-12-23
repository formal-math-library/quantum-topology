/-
Two closed foams that homeomorphisms, but no diffeomorphisms, carry to each other.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere

/-!
# A disc with two kinds of caps

A flat disc at the time `1/2` is completed to a closed foam by two caps over its boundary circle,
one before and one after that time. The caps are the two halves of a round sphere in one foam and
two paraboloids in the other. In both foams the boundary circle of the disc is a seam.

* `InstantonWeb.ThetaFoams.hasSheets_roundSet`, `InstantonWeb.ThetaFoams.hasSheets_capSet`: both
  sets have the local models of a foam.
* `InstantonWeb.ThetaFoams.exists_continuous_isotopy`: a continuous family of homeomorphisms
  carries the second to the first.
* `InstantonWeb.ThetaFoams.image_ne`: no diffeomorphism does. A differentiable curve in the second
  set can pass a point of the seam only in the direction of the seam.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace InstantonWeb

namespace ThetaFoams

open FoamSphere

/-- The slab `[0, 1] × ℝ³`. -/
abbrev slab : Set (ℝ × Space) := Icc 0 1 ×ˢ univ

/-- Near the event `p` the set `X` is a smooth surface or consists of three half-planes with a
common boundary line. -/
abbrev HasSheets (X : Set (ℝ × Space)) (p : ℝ × Space) : Prop :=
  HasLocalModel X p plane ∨ ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
    (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ HasLocalModel X p {q | q.2 ∈ rays d}

/-- A local model is kept when the set is changed away from the event. -/
theorem hasLocalModel_congr {X Y V S : Set (ℝ × Space)} {p : ℝ × Space} (h : HasLocalModel X p S)
    (hV : IsOpen V) (hp : p ∈ V) (hXY : ∀ q ∈ V, q ∈ X ↔ q ∈ Y) : HasLocalModel Y p S := by
  obtain ⟨φ, h1, h0, hs, ht, hm⟩ := h
  exact ⟨φ.restrOpen V hV, ⟨h1, hp⟩, h0, hs.mono inter_subset_left, ht.mono inter_subset_left,
    fun q hq => (hXY q hq.2).symm.trans (hm q hq.1)⟩

/-- The flat disc of radius `1/4` at the time `1/2`. -/
def discSet : Set (ℝ × Space) :=
  {q | q.2 2 = 0 ∧ q.1 = 1 / 2 ∧ q.2 0 ^ 2 + q.2 1 ^ 2 ≤ 1 / 16}

/-- The disc with the round sphere over its boundary. -/
def roundSet : Set (ℝ × Space) := sphereSet ∪ discSet

/-- The disc with two paraboloids over its boundary. -/
def capSet : Set (ℝ × Space) :=
  {q | q.2 2 = 0 ∧ q.2 0 ^ 2 + q.2 1 ^ 2 + |q.1 - 1 / 2| / 4 = 1 / 16} ∪ discSet

/-- Coordinates near a point of the boundary circle of the disc: the first runs along the circle,
the second is positive on the disc and, for `e = 1`, zero on the round sphere, the third is the
time after `1/2`. -/
def seamCoord (e u v : ℝ) (q : ℝ × Space) : ℝ × Space :=
  (u * q.2 1 - v * q.2 0,
    vec (1 / 16 - q.2 0 ^ 2 - q.2 1 ^ 2 - e * (q.1 - 1 / 2) ^ 2) (q.1 - 1 / 2) (q.2 2))

/-- The point with given coordinates near a point of the boundary circle of the disc. -/
def seamPoint (e u v : ℝ) (y : ℝ × Space) : ℝ × Space :=
  (y.2 1 + 1 / 2,
    vec (u * √(1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2) - v * y.1)
      (v * √(1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2) + u * y.1) (y.2 2))

theorem contDiff_seamCoord (e u v : ℝ) : ContDiff ℝ ∞ (seamCoord e u v) := by
  refine contDiffOn_univ.1 (contDiffOn_event ?_ ?_ ?_ (contDiffOn_coord 2 _))
  · exact (contDiffOn_const.mul (contDiffOn_coord 1 _)).sub
      (contDiffOn_const.mul (contDiffOn_coord 0 _))
  · exact ((contDiffOn_const.sub ((contDiffOn_coord 0 _).pow 2)).sub
      ((contDiffOn_coord 1 _).pow 2)).sub
        (contDiffOn_const.mul ((contDiffOn_fst.sub contDiffOn_const).pow 2))
  · exact contDiffOn_fst.sub contDiffOn_const

theorem contDiff_seamRadius (e : ℝ) :
    ContDiff ℝ ∞ fun y : ℝ × Space => 1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2 :=
  contDiffOn_univ.1 (((contDiffOn_const.sub (contDiffOn_coord 0 _)).sub
    (contDiffOn_const.mul ((contDiffOn_coord 1 _).pow 2))).sub (contDiffOn_fst.pow 2))

theorem contDiffOn_seamPoint (e u v : ℝ) : ContDiffOn ℝ ∞ (seamPoint e u v)
    {y | 0 < 1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2} := by
  have h : ContDiffOn ℝ ∞ (fun y : ℝ × Space => √(1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2))
      {y | 0 < 1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2} :=
    (contDiff_seamRadius e).contDiffOn.sqrt fun y hy => ne_of_gt hy
  exact contDiffOn_event ((contDiffOn_coord 1 _).add contDiffOn_const)
    ((contDiffOn_const.mul h).sub (contDiffOn_const.mul contDiffOn_fst))
    ((contDiffOn_const.mul h).add (contDiffOn_const.mul contDiffOn_fst)) (contDiffOn_coord 2 _)

/-- The coordinates near a point of the boundary circle of the disc, as a chart. -/
def seamChart (e : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    OpenPartialHomeomorph (ℝ × Space) (ℝ × Space) where
  toFun := seamCoord e u v
  invFun := seamPoint e u v
  source := {q | 0 < u * q.2 0 + v * q.2 1}
  target := {y | 0 < 1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2}
  map_source' q (hq : 0 < u * q.2 0 + v * q.2 1) := by
    simp only [seamCoord, mem_ofPred_eq, vec_zero, vec_one]
    linear_combination (exp := 1) pow_pos hq 2 + (q.2 0 ^ 2 + q.2 1 ^ 2) * huv
  map_target' y (hy : 0 < 1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2) := by
    simp only [seamPoint, mem_ofPred_eq, vec_zero, vec_one]
    linear_combination Real.sqrt_pos.2 hy - √(1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2) * huv
  left_inv' q (hq : 0 < u * q.2 0 + v * q.2 1) := by
    have h : √(1 / 16 - (1 / 16 - q.2 0 ^ 2 - q.2 1 ^ 2 - e * (q.1 - 1 / 2) ^ 2) -
        e * (q.1 - 1 / 2) ^ 2 - (u * q.2 1 - v * q.2 0) ^ 2) = u * q.2 0 + v * q.2 1 := by
      rw [← Real.sqrt_sq hq.le]
      congr 1
      linear_combination -(q.2 0 ^ 2 + q.2 1 ^ 2) * huv
    refine event_ext (by simp [seamCoord, seamPoint]) ?_ ?_ (by simp [seamCoord, seamPoint]) <;>
      simp only [seamCoord, seamPoint, vec_zero, vec_one, h]
    · linear_combination q.2 0 * huv
    · linear_combination q.2 1 * huv
  right_inv' y (hy : 0 < 1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2) := by
    have h := Real.sq_sqrt hy.le
    refine event_ext ?_ ?_ (by simp [seamCoord, seamPoint]) (by simp [seamCoord, seamPoint]) <;>
      simp only [seamCoord, seamPoint, vec_zero, vec_one]
    · linear_combination y.1 * huv
    · rw [add_sub_cancel_right]
      linear_combination -h - (√(1 / 16 - y.2 0 - e * y.2 1 ^ 2 - y.1 ^ 2) ^ 2 + y.1 ^ 2) * huv
  open_source := isOpen_lt continuous_const (contDiffOn_univ.1 ((contDiffOn_const.mul
    (contDiffOn_coord 0 _)).add (contDiffOn_const.mul (contDiffOn_coord 1 _)))).continuous
  open_target := isOpen_lt continuous_const (contDiff_seamRadius e).continuous
  continuousOn_toFun := (contDiff_seamCoord e u v).continuous.continuousOn
  continuousOn_invFun := (contDiffOn_seamPoint e u v).continuousOn

/-- Two plane vectors which are not multiples of each other, or point to opposite sides, have
different directions. -/
theorem not_sameRay_vec {a b a' b' : ℝ} (h : a * b' ≠ b * a' ∨ a * a' + b * b' < 0) :
    vec a b 0 ≠ 0 ∧ ¬ SameRay ℝ (vec a b 0) (vec a' b' 0) := by
  have h0 : vec a b 0 ≠ 0 := fun e => by
    have e0 : a = 0 := congrArg (fun x : Space => x 0) e
    have e1 : b = 0 := congrArg (fun x : Space => x 1) e
    simp [e0, e1] at h
  have h0' : vec a' b' 0 ≠ 0 := fun e => by
    have e0 : a' = 0 := congrArg (fun x : Space => x 0) e
    have e1 : b' = 0 := congrArg (fun x : Space => x 1) e
    simp [e0, e1] at h
  refine ⟨h0, fun hs => ?_⟩
  obtain ⟨r, r', hr, hr', e⟩ := hs.exists_pos h0 h0'
  have e0 : r * a = r' * a' := congrArg (fun x : Space => x 0) e
  have e1 : r * b = r' * b' := congrArg (fun x : Space => x 1) e
  rcases h with h | h
  · refine h (mul_left_cancel₀ (mul_pos hr hr').ne' ?_)
    linear_combination r' * b' * e0 - r' * a' * e1
  · have : r * (a * a' + b * b') = r' * (a' ^ 2 + b' ^ 2) := by
      linear_combination a' * e0 + b' * e1
    nlinarith [mul_neg_of_pos_of_neg hr h,
      mul_nonneg hr'.le (add_nonneg (sq_nonneg a') (sq_nonneg b'))]

/-- At a point of the boundary circle of the disc, a set which in the coordinates above consists of
three half-planes with the directions `(a i, b i)` has the model of a seam. -/
theorem hasSheets_seam {X : Set (ℝ × Space)} {p : ℝ × Space} (hp : p.2 2 = 0) (ht : p.1 = 1 / 2)
    (hr : p.2 0 ^ 2 + p.2 1 ^ 2 = 1 / 16) (e : ℝ) {a b : Fin 3 → ℝ}
    (hne : ∀ i j, i ≠ j → a i * b j ≠ b i * a j ∨ a i * a j + b i * b j < 0)
    (hX : ∀ q : ℝ × Space, q ∈ X ↔ q.2 2 = 0 ∧ ∃ i, ∃ t : ℝ, 0 ≤ t ∧
      1 / 16 - q.2 0 ^ 2 - q.2 1 ^ 2 - e * (q.1 - 1 / 2) ^ 2 = t * a i ∧ q.1 - 1 / 2 = t * b i) :
    HasSheets X p := by
  have huv : (4 * p.2 0) ^ 2 + (4 * p.2 1) ^ 2 = 1 := by linear_combination 16 * hr
  refine Or.inr ⟨fun i => vec (a i) (b i) 0, fun i => ?_, fun i j hij =>
    (not_sameRay_vec (hne i j hij)).2, seamChart e huv, ?_, ?_,
    (contDiff_seamCoord e _ _).contDiffOn, contDiffOn_seamPoint e _ _, fun q _ => (hX q).trans ?_⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    exact (not_sameRay_vec (hne i j hj.symm)).1
  · change 0 < 4 * p.2 0 * p.2 0 + 4 * p.2 1 * p.2 1
    linarith
  · refine event_ext ?_ ?_ (sub_eq_zero.2 ht) hp
    · change 4 * p.2 0 * p.2 1 - 4 * p.2 1 * p.2 0 = 0
      ring
    · change 1 / 16 - p.2 0 ^ 2 - p.2 1 ^ 2 - e * (p.1 - 1 / 2) ^ 2 = 0
      rw [ht]
      linarith
  · constructor
    · rintro ⟨h2, i, t, h, h0, h1⟩
      refine ⟨i, t, h, ?_⟩
      ext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2.trans (mul_zero t).symm
    · rintro ⟨i, t, h, e⟩
      exact ⟨(congrArg (fun x : Space => x 2) e).trans (mul_zero t), i, t, h,
        congrArg (fun x : Space => x 0) e, congrArg (fun x : Space => x 1) e⟩

/-- The graph of a smooth function, which gives the time over a plane of space, is a smooth
surface. -/
theorem hasLocalModel_graph {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × Space}
    (hp : p.2 2 = 0) (ht : p.1 = g (p.2 0, p.2 1)) :
    HasLocalModel {q : ℝ × Space | q.2 2 = 0 ∧ q.1 = g (q.2 0, q.2 1)} p plane := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × Space =>
      (q.2 0 - p.2 0, vec (q.2 1 - p.2 1) (q.1 - g (q.2 0, q.2 1)) (q.2 2)) :=
    contDiffOn_univ.1 (contDiffOn_event ((contDiffOn_coord 0 _).sub contDiffOn_const)
      ((contDiffOn_coord 1 _).sub contDiffOn_const) (contDiffOn_fst.sub
        (hg.comp_contDiffOn ((contDiffOn_coord 0 _).prodMk (contDiffOn_coord 1 _))))
      (contDiffOn_coord 2 _))
  have h2 : ContDiff ℝ ∞ fun y : ℝ × Space =>
      (y.2 1 + g (y.1 + p.2 0, y.2 0 + p.2 1), vec (y.1 + p.2 0) (y.2 0 + p.2 1) (y.2 2)) :=
    contDiffOn_univ.1 (contDiffOn_event ((contDiffOn_coord 1 _).add (hg.comp_contDiffOn
      ((contDiffOn_fst.add contDiffOn_const).prodMk ((contDiffOn_coord 0 _).add contDiffOn_const))))
      (contDiffOn_fst.add contDiffOn_const) ((contDiffOn_coord 0 _).add contDiffOn_const)
      (contDiffOn_coord 2 _))
  let e : (ℝ × Space) ≃ₜ (ℝ × Space) :=
    { toFun := _
      invFun := _
      left_inv := fun q => event_ext (by simp) (by simp) (by simp) (by simp)
      right_inv := fun y => event_ext (by simp) (by simp) (by simp) (by simp)
      continuous_toFun := h1.continuous
      continuous_invFun := h2.continuous }
  refine ⟨e.toOpenPartialHomeomorph, mem_univ p, event_ext (sub_self _) (sub_self _)
    (sub_eq_zero.2 ht) hp, h1.contDiffOn, h2.contDiffOn, fun q _ => ?_⟩
  exact and_comm.trans (and_congr_left fun _ => sub_eq_zero.symm)

/-- Inside its boundary circle the disc is a smooth surface. -/
theorem hasLocalModel_disc {X V : Set (ℝ × Space)} {p : ℝ × Space} (hp : p.2 2 = 0)
    (ht : p.1 = 1 / 2) (hV : IsOpen V) (hpV : p ∈ V)
    (h : ∀ q ∈ V, q ∈ X ↔ q.2 2 = 0 ∧ q.1 = 1 / 2) : HasLocalModel X p plane :=
  hasLocalModel_congr (hasLocalModel_graph (g := fun _ => 1 / 2) contDiff_const hp ht) hV hpV
    fun q hq => (h q hq).symm

/-- Through each point of the disc with the round sphere goes a smooth surface in this set. -/
theorem exists_hasLocalModel_roundSet {p : ℝ × Space} (hp : p ∈ roundSet) :
    p ∈ sphereSet ∨ p ∉ sphereSet ∧ HasLocalModel roundSet p plane := by
  by_cases h : p ∈ sphereSet
  · exact Or.inl h
  obtain ⟨h0, ht, hr⟩ := hp.resolve_left h
  refine Or.inr ⟨h, hasLocalModel_disc
    (V := {q | (q.1 - 1 / 2) ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2 < 1 / 16}) h0 ht ?_ ?_ ?_⟩
  · exact isOpen_lt (contDiffOn_univ.1 ((((contDiffOn_fst.sub contDiffOn_const).pow 2).add
      ((contDiffOn_coord 0 _).pow 2)).add ((contDiffOn_coord 1 _).pow 2))).continuous
      continuous_const
  · refine lt_of_le_of_ne ?_ fun e => h ⟨h0, e⟩
    rw [ht]
    linarith
  · intro q (hq : (q.1 - 1 / 2) ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2 < 1 / 16)
    refine ⟨fun h => h.elim (fun h => absurd h.2 hq.ne) fun h => ⟨h.1, h.2.1⟩, fun h =>
      Or.inr ⟨h.1, h.2, ?_⟩⟩
    linarith [sq_nonneg (q.1 - 1 / 2)]

/-- The disc with the round sphere has the local models of a foam. -/
theorem hasSheets_roundSet {p : ℝ × Space} (hp : p ∈ roundSet) : HasSheets roundSet p := by
  rcases exists_hasLocalModel_roundSet hp with h | h
  swap
  · exact Or.inl h.2
  by_cases ht : p.1 = 1 / 2
  · have hr : p.2 0 ^ 2 + p.2 1 ^ 2 = 1 / 16 := by
      have := h.2
      rw [ht] at this
      linarith
    refine hasSheets_seam h.1 ht hr 1 (a := ![1, 0, 0]) (b := ![0, 1, -1]) ?_ fun q => ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · constructor
      · rintro (⟨h2, h⟩ | ⟨h2, h, h'⟩)
        · refine ⟨h2, ?_⟩
          rcases le_total 0 (q.1 - 1 / 2) with h' | h'
          · exact ⟨1, q.1 - 1 / 2, h', by simp; linarith, by simp⟩
          · exact ⟨2, -(q.1 - 1 / 2), by linarith, by simp; linarith, by simp⟩
        · exact ⟨h2, 0, 1 / 16 - q.2 0 ^ 2 - q.2 1 ^ 2, by linarith, by simp [h], by simp [h]⟩
      · rintro ⟨h2, i, t, ht, h, h'⟩
        fin_cases i <;> simp at h h'
        · exact Or.inr ⟨h2, by linarith, by nlinarith [sq_nonneg (q.1 - 1 / 2)]⟩
        · exact Or.inl ⟨h2, by linarith⟩
        · exact Or.inl ⟨h2, by linarith⟩
  · exact Or.inl (hasLocalModel_congr (hasLocalModel_sphereSet h)
      (V := {q | q.1 ≠ 1 / 2}) (isOpen_ne_fun continuous_fst continuous_const) ht fun q hq =>
      ⟨Or.inl, fun h => h.resolve_right fun h => hq h.2.1⟩)

/-- The disc with two paraboloids has the local models of a foam. -/
theorem hasSheets_capSet {p : ℝ × Space} (hp : p ∈ capSet) : HasSheets capSet p := by
  have h0 : p.2 2 = 0 := hp.elim (fun h => h.1) fun h => h.1
  by_cases ht : p.1 = 1 / 2
  · have hr : p.2 0 ^ 2 + p.2 1 ^ 2 ≤ 1 / 16 := hp.elim
      (fun h => by have := h.2; rw [ht] at this; simp at this; linarith) fun h => h.2.2
    rcases hr.eq_or_lt with hr | hr
    · refine hasSheets_seam h0 ht hr 0 (a := ![1, 1, 1]) (b := ![0, 4, -4]) ?_ fun q => ?_
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
      · constructor
        · rintro (⟨h2, h⟩ | ⟨h2, h, h'⟩)
          · refine ⟨h2, ?_⟩
            rcases le_total 0 (q.1 - 1 / 2) with h' | h'
            · rw [abs_of_nonneg h'] at h
              exact ⟨1, (q.1 - 1 / 2) / 4, by linarith, by simp; linarith, by simp⟩
            · rw [abs_of_nonpos h'] at h
              exact ⟨2, -(q.1 - 1 / 2) / 4, by linarith, by simp; linarith, by simp⟩
          · exact ⟨h2, 0, 1 / 16 - q.2 0 ^ 2 - q.2 1 ^ 2, by linarith, by simp, by simp [h]⟩
        · rintro ⟨h2, i, t, ht, h, h'⟩
          fin_cases i <;> simp at h h'
          · exact Or.inr ⟨h2, by linarith, by linarith⟩
          · exact Or.inl ⟨h2, by rw [abs_of_nonneg] <;> linarith⟩
          · exact Or.inl ⟨h2, by rw [abs_of_nonpos] <;> linarith⟩
    · refine Or.inl (hasLocalModel_disc
        (V := {q | q.2 0 ^ 2 + q.2 1 ^ 2 + |q.1 - 1 / 2| / 4 < 1 / 16}) h0 ht ?_ ?_ ?_)
      · refine isOpen_lt (((contDiffOn_univ.1 (((contDiffOn_coord 0 _).pow 2).add
          ((contDiffOn_coord 1 _).pow 2))).continuous).add ?_) continuous_const
        exact (continuous_fst.sub continuous_const).abs.div_const 4
      · change p.2 0 ^ 2 + p.2 1 ^ 2 + |p.1 - 1 / 2| / 4 < 1 / 16
        rw [ht]
        simpa using hr
      · intro q (hq : q.2 0 ^ 2 + q.2 1 ^ 2 + |q.1 - 1 / 2| / 4 < 1 / 16)
        refine ⟨fun h => h.elim (fun h => absurd h.2 hq.ne) fun h => ⟨h.1, h.2.1⟩, fun h =>
          Or.inr ⟨h.1, h.2, ?_⟩⟩
        linarith [abs_nonneg (q.1 - 1 / 2)]
  · obtain ⟨ε, hε, hpε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * (p.1 - 1 / 2) := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have key : ∀ q ∈ {q : ℝ × Space | 0 < ε * (q.1 - 1 / 2)},
        (q.2 2 = 0 ∧ q.1 = 1 / 2 + 4 * ε * (1 / 16 - q.2 0 ^ 2 - q.2 1 ^ 2)) ↔ q ∈ capSet := by
      intro q (hq : 0 < ε * (q.1 - 1 / 2))
      have ha : |q.1 - 1 / 2| = ε * (q.1 - 1 / 2) := by
        rcases hε with rfl | rfl
        · rw [one_mul] at hq ⊢
          exact abs_of_pos hq
        · rw [neg_one_mul] at hq ⊢
          exact abs_of_neg (by linarith)
      constructor
      · rintro ⟨h2, h⟩
        refine Or.inl ⟨h2, ?_⟩
        rw [ha, h]
        linear_combination (1 / 16 - q.2 0 ^ 2 - q.2 1 ^ 2) * hε2
      · rintro (⟨h2, h⟩ | h)
        · refine ⟨h2, ?_⟩
          rw [ha] at h
          linear_combination 4 * ε * h - (q.1 - 1 / 2) * hε2
        · rw [h.2.1, sub_self, mul_zero] at hq
          exact absurd hq (lt_irrefl 0)
    refine Or.inl (hasLocalModel_congr (hasLocalModel_graph
      (g := fun x => 1 / 2 + 4 * ε * (1 / 16 - x.1 ^ 2 - x.2 ^ 2)) ?_ h0 ((key p hpε).2 hp).2)
      (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.sub continuous_const)))
      hpε key)
    fun_prop

theorem continuous_coord (i : Fin 3) : Continuous fun q : ℝ × Space => q.2 i :=
  (contDiffOn_univ.1 (contDiffOn_coord i univ)).continuous

/-- The disc is closed. -/
theorem isClosed_discSet : IsClosed discSet :=
  (isClosed_eq (continuous_coord 2) continuous_const).inter
    ((isClosed_eq continuous_fst continuous_const).inter (isClosed_le
      (((continuous_coord 0).pow 2).add ((continuous_coord 1).pow 2)) continuous_const))

/-- A closed set inside a cylinder over the disc is compact. -/
theorem isCompact_of_isClosed {X : Set (ℝ × Space)} (hX : IsClosed X)
    (h : ∀ q ∈ X, q.2 2 = 0 ∧ q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ q.2 0 ^ 2 + q.2 1 ^ 2 ≤ 1 / 16) :
    IsCompact X := by
  refine Metric.isCompact_of_isClosed_isBounded hX
    ((Metric.isBounded_closedBall (x := (0 : ℝ × Space)) (r := 1)).subset fun q hq => ?_)
  obtain ⟨h2, ⟨ha, hb⟩, hr⟩ := h q hq
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le (abs_le.2 ⟨by linarith, by linarith⟩) ?_
  have h3 : ‖q.2‖ ^ 2 = q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [h2] at h3
  nlinarith [norm_nonneg q.2]

theorem mem_cylinder_of_roundSet {q : ℝ × Space} (hq : q ∈ roundSet) :
    q.2 2 = 0 ∧ q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ q.2 0 ^ 2 + q.2 1 ^ 2 ≤ 1 / 16 := by
  rcases hq with h | ⟨h2, h, hr⟩
  · exact ⟨h.1, time_mem_Icc h, by linarith [h.2, sq_nonneg (q.1 - 1 / 2)]⟩
  · exact ⟨h2, by rw [h]; constructor <;> norm_num, hr⟩

theorem mem_cylinder_of_capSet {q : ℝ × Space} (hq : q ∈ capSet) :
    q.2 2 = 0 ∧ q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ q.2 0 ^ 2 + q.2 1 ^ 2 ≤ 1 / 16 := by
  rcases hq with ⟨h2, h⟩ | ⟨h2, h, hr⟩
  · have ha : |q.1 - 1 / 2| ≤ 1 / 4 := by linarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
    rw [abs_le] at ha
    exact ⟨h2, ⟨by linarith, by linarith⟩, by linarith [abs_nonneg (q.1 - 1 / 2)]⟩
  · exact ⟨h2, by rw [h]; constructor <;> norm_num, hr⟩

theorem isCompact_roundSet : IsCompact roundSet :=
  isCompact_of_isClosed (isCompact_sphereSet.isClosed.union isClosed_discSet)
    fun _ => mem_cylinder_of_roundSet

theorem isCompact_capSet : IsCompact capSet :=
  isCompact_of_isClosed (((isClosed_eq (continuous_coord 2) continuous_const).inter (isClosed_eq
    ((((continuous_coord 0).pow 2).add ((continuous_coord 1).pow 2)).add
      ((continuous_fst.sub continuous_const).abs.div_const 4)) continuous_const)).union
    isClosed_discSet) fun _ => mem_cylinder_of_capSet

/-! ### The isotopy by homeomorphisms -/

/-- The factor, at a moment, by which the homeomorphisms stretch the plane of the disc. -/
def stretch (s t : ℝ) : ℝ := (1 + min (4 * |t - 1 / 2|) (2 - 4 * |t - 1 / 2|)) ^ (s / 2)

/-- The homeomorphisms that stretch the plane of the disc, away from the disc itself. -/
def stretchMap (p : ℝ × (ℝ × Space)) : ℝ × Space :=
  (p.2.1, vec (stretch p.1 p.2.1 * p.2.2 0) (stretch p.1 p.2.1 * p.2.2 1) (p.2.2 2))

theorem one_le_stretchBase {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ 1 + min (4 * |t - 1 / 2|) (2 - 4 * |t - 1 / 2|) := by
  have h : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  linarith [le_min (by positivity : 0 ≤ 4 * |t - 1 / 2|) (by linarith : 0 ≤ 2 - 4 * |t - 1 / 2|)]

/-- Opposite parameters give inverse factors. -/
theorem stretch_mul_neg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    stretch (-s) t * stretch s t = 1 := by
  rw [stretch, stretch, ← Real.rpow_add (by linarith [one_le_stretchBase ht])]
  ring_nf
  exact Real.rpow_zero _

/-- While the caps last, the square of the last factor is linear in the time. -/
theorem stretch_one_sq {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    stretch 1 t ^ 2 = 1 + 4 * |t - 1 / 2| := by
  have h : |t - 1 / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [stretch, min_eq_left (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem stretchMap_neg {q : ℝ × Space} (hq : q ∈ slab) (s : ℝ) :
    stretchMap (-s, stretchMap (s, q)) = q := by
  have h := stretch_mul_neg hq.1 s
  refine event_ext rfl ?_ ?_ rfl
  · change stretch (-s) q.1 * (stretch s q.1 * q.2 0) = q.2 0
    rw [← mul_assoc, h, one_mul]
  · change stretch (-s) q.1 * (stretch s q.1 * q.2 1) = q.2 1
    rw [← mul_assoc, h, one_mul]

theorem stretchMap_of_eq_one {s : ℝ} {q : ℝ × Space} (h : stretch s q.1 = 1) :
    stretchMap (s, q) = q :=
  event_ext rfl (by simp [stretchMap, h]) (by simp [stretchMap, h]) rfl

theorem continuousOn_stretchMap : ContinuousOn stretchMap (univ ×ˢ slab) := by
  have ht : Continuous fun p : ℝ × (ℝ × Space) => |p.2.1 - 1 / 2| := by fun_prop
  have hc : ContinuousOn (fun p : ℝ × (ℝ × Space) => stretch p.1 p.2.1) (univ ×ˢ slab) :=
    ContinuousOn.rpow (continuousOn_const.add ((continuous_const.mul ht).min
      (continuous_const.sub (continuous_const.mul ht))).continuousOn)
      (continuous_fst.div_const 2).continuousOn fun p hp => Or.inl
        (by linarith [one_le_stretchBase hp.2.1])
  have hi (i : Fin 3) : ContinuousOn (fun p : ℝ × (ℝ × Space) => p.2.2 i) (univ ×ˢ slab) :=
    ((continuous_coord i).comp continuous_snd).continuousOn
  refine (continuous_fst.comp continuous_snd).continuousOn.prodMk
    ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_))
  fin_cases i
  · exact hc.mul (hi 0)
  · exact hc.mul (hi 1)
  · exact hi 2

/-- A continuous family of homeomorphisms of the slab, fixed at both ends, begins at the identity
and carries the disc with paraboloids to the disc with the round sphere. -/
theorem exists_continuous_isotopy :
    ∃ h k : ℝ × (ℝ × Space) → ℝ × Space, ContinuousOn h (univ ×ˢ slab) ∧
      ContinuousOn k (univ ×ˢ slab) ∧
      (∀ s, MapsTo (fun q => h (s, q)) slab slab ∧
        MapsTo (fun q => k (s, q)) slab slab ∧
        ∀ q ∈ slab, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q ∧
          (q.1 = 0 ∨ q.1 = 1 → h (s, q) = q)) ∧
      (∀ q ∈ slab, h (0, q) = q) ∧ (fun q => h (1, q)) '' capSet = roundSet := by
  refine ⟨stretchMap, fun p => stretchMap (-p.1, p.2), continuousOn_stretchMap,
    continuousOn_stretchMap.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
      fun p hp => ⟨mem_univ _, hp.2⟩, fun s => ⟨fun q hq => ⟨hq.1, mem_univ _⟩,
      fun q hq => ⟨hq.1, mem_univ _⟩, fun q hq => ⟨stretchMap_neg hq s, ?_, fun h => ?_⟩⟩,
    fun q hq => ?_, ?_⟩
  · simpa using stretchMap_neg hq (-s)
  · refine stretchMap_of_eq_one ?_
    have e : |q.1 - 1 / 2| = 1 / 2 := by rcases h with h | h <;> rw [h] <;> norm_num [abs_of_neg]
    rw [stretch, e]
    norm_num
  · exact stretchMap_of_eq_one (by simp [stretch])
  · have hm (q : ℝ × Space) (hq : q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
        stretchMap (1, q) ∈ roundSet ↔ q ∈ capSet := by
      have h1 := stretch_one_sq hq
      have h2 := sq_abs (q.1 - 1 / 2)
      have h3 := abs_nonneg (q.1 - 1 / 2)
      refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ =>
        and_congr_right fun h => ?_)
      · change (q.1 - 1 / 2) ^ 2 + (stretch 1 q.1 * q.2 0) ^ 2 + (stretch 1 q.1 * q.2 1) ^ 2 =
          1 / 16 ↔ _
        have h4 : (q.1 - 1 / 2) ^ 2 + (stretch 1 q.1 * q.2 0) ^ 2 + (stretch 1 q.1 * q.2 1) ^ 2 -
            1 / 16 = (1 + 4 * |q.1 - 1 / 2|) *
              (q.2 0 ^ 2 + q.2 1 ^ 2 + |q.1 - 1 / 2| / 4 - 1 / 16) := by
          linear_combination (q.2 0 ^ 2 + q.2 1 ^ 2) * h1 - h2
        rw [← sub_eq_zero, h4, mul_eq_zero, or_iff_right (by linarith), sub_eq_zero]
      · change (stretch 1 q.1 * q.2 0) ^ 2 + (stretch 1 q.1 * q.2 1) ^ 2 ≤ 1 / 16 ↔ _
        have h5 : q.1 = 1 / 2 := h
        rw [mul_pow, mul_pow, h1, h5]
        simp
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hm q (mem_cylinder_of_capSet hq).2.1).2 hq
    · intro hy
      have ht := (mem_cylinder_of_roundSet hy).2.1
      have e : stretchMap (1, stretchMap (-1, y)) = y := by
        simpa using stretchMap_neg (q := y)
          ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩ (-1)
      exact ⟨stretchMap (-1, y), (hm (stretchMap (-1, y)) ht).1 (by rwa [e]), e⟩

/-! ### No diffeomorphism -/

/-- A differentiable curve in the disc with paraboloids that passes the point `(1/4, 0, 0)` of the
seam goes in the direction of the seam. -/
theorem velocity_eq {c : ℝ → ℝ × Space} {v : ℝ × Space} (hc : HasDerivAt c v 0)
    (h0 : c 0 = (1 / 2, vec (1 / 4) 0 0)) (hX : ∀ᶠ τ in 𝓝 0, c τ ∈ capSet) :
    v.1 = 0 ∧ v.2 0 = 0 ∧ v.2 2 = 0 := by
  have hx (i : Fin 3) : HasDerivAt (fun τ => (c τ).2 i) (v.2 i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc.snd
  have hr := ((hx 0).pow 2).add ((hx 1).pow 2)
  have h1 : v.2 0 = 0 := by
    have hmax : IsLocalMax (fun τ => (c τ).2 0 ^ 2 + (c τ).2 1 ^ 2) 0 := by
      filter_upwards [hX] with τ hτ
      have := (mem_cylinder_of_capSet hτ).2.2
      rw [h0]
      norm_num
      linarith
    simpa [h0] using hmax.hasDerivAt_eq_zero hr
  refine ⟨?_, h1, ?_⟩
  · have hmin : IsLocalMin (fun τ => 4 * (1 / 16 - ((c τ).2 0 ^ 2 + (c τ).2 1 ^ 2)) -
        ((c τ).1 - 1 / 2)) 0 := by
      filter_upwards [hX] with τ hτ
      rw [h0]
      norm_num
      rcases hτ with h | h
      · linarith [h.2, le_abs_self ((c τ).1 - 1 / 2)]
      · linarith [h.2.1, h.2.2]
    have := hmin.hasDerivAt_eq_zero (((hr.const_sub (1 / 16)).const_mul 4).sub
      (hc.fst.sub_const (1 / 2)))
    simpa [h0, h1] using this
  · refine (hx 2).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hX] with τ hτ using (mem_cylinder_of_capSet hτ).1

/-- No diffeomorphism of the slab carries the disc with paraboloids to the disc with the round
sphere: the latter contains a smooth surface through each of its points, which would give curves in
the former that pass a point of the seam in two independent directions. -/
theorem image_ne {h k : ℝ × Space → ℝ × Space} (hh : ContDiffOn ℝ ∞ h slab)
    (hk : ContDiffOn ℝ ∞ k slab) (hkh : ∀ q ∈ slab, k (h q) = q)
    (hhk : ∀ q ∈ slab, h (k q) = q) : h '' capSet ≠ roundSet := by
  intro e
  have hslab {q : ℝ × Space} (hq : q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)) : slab ∈ 𝓝 q :=
    prod_mem_nhds (Icc_mem_nhds (by linarith [hq.1]) (by linarith [hq.2])) Filter.univ_mem
  obtain ⟨p, hp, hpe⟩ : ∃ p ∈ capSet, p = (1 / 2, vec (1 / 4) 0 0) :=
    ⟨_, Or.inr ⟨rfl, rfl, by norm_num⟩, rfl⟩
  have hq : h p ∈ roundSet := e ▸ mem_image_of_mem h hp
  have hpn := hslab (mem_cylinder_of_capSet hp).2.1
  have hqn := hslab (mem_cylinder_of_roundSet hq).2.1
  have hkm (y : ℝ × Space) (hy : y ∈ roundSet) : k y ∈ capSet := by
    rw [← e] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [hkh x (mem_of_mem_nhds (hslab (mem_cylinder_of_capSet hx).2.1))]
  obtain ⟨Y, hY, φ, hs, h0, hφ, hψ, hm⟩ : ∃ Y ⊆ roundSet, HasLocalModel Y (h p) plane := by
    rcases exists_hasLocalModel_roundSet hq with h1 | h1
    · exact ⟨sphereSet, subset_union_left, hasLocalModel_sphereSet h1⟩
    · exact ⟨_, subset_rfl, h1.2⟩
  have t0 : (0 : ℝ × Space) ∈ φ.target := h0 ▸ φ.map_source hs
  have e0 : φ.symm 0 = h p := by rw [← h0, φ.left_inv hs]
  have dψ := ((hψ.contDiffAt (φ.open_target.mem_nhds t0)).differentiableAt (by simp)).hasFDerivAt
  have dφ := ((hφ.contDiffAt (φ.open_source.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  have dk := ((hk.contDiffAt hqn).differentiableAt (by simp)).hasFDerivAt
  have dh := ((hh.contDiffAt hpn).differentiableAt (by simp)).hasFDerivAt
  have hkp : k (h p) = p := hkh p (mem_of_mem_nhds hpn)
  have hψc : Filter.Tendsto φ.symm (𝓝 0) (𝓝 (h p)) := e0 ▸ dψ.continuousAt
  have hB : HasFDerivAt (fun y => k (φ.symm y))
      ((fderiv ℝ k (h p)).comp (fderiv ℝ φ.symm 0)) 0 := HasFDerivAt.comp 0 (by rwa [e0]) dψ
  set B := (fderiv ℝ k (h p)).comp (fderiv ℝ φ.symm 0)
  have hB0 : k (φ.symm 0) = p := by rw [e0, hkp]
  have hinj : Function.Injective B := by
    have h1 : HasFDerivAt (fun y => φ (h (k (φ.symm y))))
        ((fderiv ℝ φ (h p)).comp ((fderiv ℝ h p).comp B)) 0 :=
      HasFDerivAt.comp 0 (by rwa [hB0]) (HasFDerivAt.comp 0 (by rwa [hB0]) hB)
    have h2 : HasFDerivAt (fun y => φ (h (k (φ.symm y)))) (.id ℝ (ℝ × Space)) 0 := by
      refine (hasFDerivAt_id 0).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds t0, hψc hqn] with y hy hy'
      rw [hhk _ hy', φ.right_inv hy, id]
    intro v w hvw
    have h3 := congrArg (fun L : ℝ × Space →L[ℝ] ℝ × Space => L (v - w)) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, map_sub, hvw, sub_self] at h3
    exact sub_eq_zero.1 h3.symm
  have hcurve (v : ℝ × Space) (hv : v ∈ plane) :
      (B v).1 = 0 ∧ (B v).2 0 = 0 ∧ (B v).2 2 = 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => τ • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h3 : HasDerivAt (fun τ : ℝ => k (φ.symm (τ • v))) (B v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun y => k (φ.symm y)) (f := fun τ : ℝ => τ • v) (0 : ℝ)
        (by rwa [zero_smul]) h1
    refine velocity_eq h3 (by rw [zero_smul, hB0, hpe]) ?_
    have h2 : Filter.Tendsto (fun τ : ℝ => τ • v) (𝓝 0) (𝓝 0) := by
      simpa using h1.continuousAt.tendsto
    filter_upwards [h2 (φ.open_target.mem_nhds t0)] with τ hτ
    refine hkm _ (hY ((hm _ (φ.map_target hτ)).2 ?_))
    rw [φ.right_inv hτ]
    exact ⟨by simp [hv.1], by simp [hv.2]⟩
  obtain ⟨a0, a1, a2⟩ := hcurve (1, 0) ⟨rfl, rfl⟩
  obtain ⟨b0, b1, b2⟩ := hcurve (0, vec 1 0 0) ⟨rfl, rfl⟩
  have h1 : (B (0, vec 1 0 0)).2 1 • ((1, 0) : ℝ × Space) =
      (B (1, 0)).2 1 • ((0, vec 1 0 0) : ℝ × Space) := by
    apply hinj
    rw [map_smul, map_smul]
    exact event_ext (by simp [a0, b0]) (by simp [a1, b1]) (by simp [mul_comm]) (by simp [a2, b2])
  have h2 : (B (1, 0)).2 1 = 0 := by
    simpa using (congrArg (fun q : ℝ × Space => q.2 0) h1).symm
  have h3 : ((1, 0) : ℝ × Space) = 0 := by
    apply hinj
    rw [map_zero]
    exact event_ext a0 a1 h2 a2
  exact one_ne_zero (congrArg Prod.fst h3)

end ThetaFoams

end InstantonWeb
