/-
The places of two paths on a line, which tell the braidings of two strands.
-/
import Mathlib

/-!
# The places of paths on a line

Each letter has a point `inn` at which a strand comes out of it, and a point `out` at which a strand
enters it; these are different integers, greater than `0` and `1`.  A strand that has done the
letters of a list `g`, the last one first, rests at the real number `place inn out 0 g`, close to the
point at which it came out of the last letter; one that will do the letters of `f` goes to
`place out inn 1 f`, close to the point at which it enters the next letter.  The order of these
numbers tells how two strands are braided.

* `FurtherProofs.QuiverAzumaya.place`: the place of a path.
* `FurtherProofs.QuiverAzumaya.pathSign`: the order of the places of two paths.
* `FurtherProofs.QuiverAzumaya.leftExp`, `rightExp`: the numbers of braidings between the past and
  the future of two strands, when the first one or the second one moves first.
* `FurtherProofs.QuiverAzumaya.endCrossings`: the number of ends of two paths at which these two
  numbers differ.
-/

namespace FurtherProofs.QuiverAzumaya

section Line

/-- `1` if `x < y`, and `-1` if not. -/
noncomputable def orderSign (x y : ℝ) : ℤ := if x < y then 1 else -1

theorem orderSign_of_lt {x y : ℝ} (h : x < y) : orderSign x y = 1 := if_pos h

theorem orderSign_of_gt {x y : ℝ} (h : y < x) : orderSign x y = -1 := if_neg h.not_gt

theorem orderSign_swap {x y : ℝ} (h : x ≠ y) : orderSign y x = -orderSign x y := by
  unfold orderSign
  grind

theorem orderSign_odd (x y : ℝ) : Odd (orderSign x y) := by
  unfold orderSign
  split_ifs <;> decide

/-- Numbers next to two integers are in the order of these. -/
theorem orderSign_of_near {x y : ℝ} {m n : ℤ} (hx : |x - m| ≤ 1 / 3) (hy : |y - n| ≤ 1 / 3)
    (h : m ≠ n) : orderSign x y = orderSign m n := by
  rw [abs_le] at hx hy
  refine if_congr ?_ rfl rfl
  rcases h.lt_or_gt with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    constructor <;> intro <;> linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    constructor <;> intro <;> linarith

theorem two_thirds_le_of_near {x : ℝ} {m n : ℤ} (hx : |x - m| ≤ 1 / 3) (h : m ≠ n) :
    2 / 3 ≤ |x - n| := by
  have h₁ : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  have h₂ := abs_sub_le (m : ℝ) x n
  rw [abs_sub_comm (m : ℝ) x] at h₂
  linarith

theorem third_le_of_near {x y : ℝ} {m n : ℤ} (hx : |x - m| ≤ 1 / 3) (hy : |y - n| ≤ 1 / 3)
    (h : m ≠ n) : 1 / 3 ≤ |x - y| := by
  linarith [two_thirds_le_of_near hx h, abs_sub_le x y n]

/-- The map `x ↦ i - 1 / (9 (x - o))` keeps the cyclic order. -/
theorem orderSign_sub_div {x y o : ℝ} (i : ℝ) (hx : x ≠ o) (hy : y ≠ o) :
    orderSign (i - 1 / 9 / (x - o)) (i - 1 / 9 / (y - o)) =
      orderSign x y + orderSign y o - orderSign x o := by
  have e : i - 1 / 9 / (y - o) - (i - 1 / 9 / (x - o)) =
      1 / 9 * ((y - x) / ((x - o) * (y - o))) := by
    have := sub_ne_zero.2 hx
    have := sub_ne_zero.2 hy
    field_simp
    ring
  have h : i - 1 / 9 / (x - o) < i - 1 / 9 / (y - o) ↔ 0 < (y - x) / ((x - o) * (y - o)) := by
    rw [← sub_pos, e, mul_pos_iff_of_pos_left (by norm_num)]
  simp only [orderSign, h, div_pos_iff, mul_pos_iff, mul_neg_iff, sub_pos, sub_neg]
  grind

end Line

section Place

variable {L : Type*} (i o : L → ℤ) (t : ℤ)

/-- The place of a path on a line: `t` for the empty path, and close to `i a` if `a` is the first
letter of the list. -/
noncomputable def place : List L → ℝ
  | [] => t
  | a :: g => i a - 1 / 9 / (place g - o a)

/-- The integer next to the place of a path. -/
def tip : List L → ℤ
  | [] => t
  | a :: _ => i a

open Classical in
/-- The order of the places of two different paths, and `s` for equal ones. -/
noncomputable def pathSign (s : ℤ) (g g' : List L) : ℤ :=
  if g = g' then s else orderSign (place i o t g) (place i o t g')

/-- The integers `i a`, `o a` and `t` are different. -/
structure ArePlaced : Prop where
  injective : Function.Injective i
  ne_out (a b : L) : i a ≠ o b
  start_ne (a : L) : t ≠ i a
  start_ne_out (a : L) : t ≠ o a

variable {i o t} (h : ArePlaced i o t)
include h

theorem ArePlaced.tip_ne (g : List L) (a : L) : tip i t g ≠ o a := by
  cases g
  exacts [h.start_ne_out a, h.ne_out _ a]

theorem ArePlaced.abs_place_sub_tip (g : List L) : |place i o t g - tip i t g| ≤ 1 / 3 := by
  induction g with
  | nil => simp [place, tip]
  | cons a g ih =>
    have h := two_thirds_le_of_near ih (h.tip_ne g a)
    simp only [place, tip]
    rw [sub_sub_cancel_left, abs_neg, abs_div, div_le_iff₀ (by linarith),
      abs_of_pos (by norm_num)]
    linarith

theorem ArePlaced.two_thirds_le (g : List L) (a : L) : 2 / 3 ≤ |place i o t g - o a| :=
  two_thirds_le_of_near (h.abs_place_sub_tip g) (h.tip_ne g a)

theorem ArePlaced.place_ne (g : List L) (a : L) : place i o t g ≠ o a := by
  intro e
  have := h.two_thirds_le g a
  rw [e, sub_self, abs_zero] at this
  norm_num at this

theorem ArePlaced.place_injective : Function.Injective (place i o t) := by
  have near (g g' : List L) (e : place i o t g = place i o t g') : tip i t g = tip i t g' := by
    by_contra hne
    have h₁ := third_le_of_near (h.abs_place_sub_tip g) (h.abs_place_sub_tip g') hne
    rw [e, sub_self, abs_zero] at h₁
    norm_num at h₁
  intro g g' e
  induction g generalizing g' with
  | nil =>
    cases g' with
    | nil => rfl
    | cons b g' => exact absurd (near _ _ e) (h.start_ne b)
  | cons a g ih =>
    cases g' with
    | nil => exact absurd (near _ _ e).symm (h.start_ne a)
    | cons b g' =>
      obtain rfl := h.injective (near _ _ e)
      simp only [place, sub_right_inj] at e
      rw [div_eq_div_iff (sub_ne_zero.2 (h.place_ne g a)) (sub_ne_zero.2 (h.place_ne g' a))] at e
      exact congrArg _ (ih (by linarith))

theorem ArePlaced.pathSign_cons_cons_of_ne (s : ℤ) {a b : L} (hab : a ≠ b) (g g' : List L) :
    pathSign i o t s (a :: g) (b :: g') = orderSign (i a) (i b) := by
  rw [pathSign, if_neg (by simp [hab])]
  exact orderSign_of_near (h.abs_place_sub_tip _) (h.abs_place_sub_tip _) (h.injective.ne hab)

theorem ArePlaced.pathSign_cons_cons (s : ℤ) (a : L) (g g' : List L) :
    pathSign i o t s (a :: g) (a :: g') = pathSign i o t s g g' +
      orderSign (place i o t g') (o a) - orderSign (place i o t g) (o a) := by
  by_cases e : g = g'
  · subst e
    simp [pathSign]
  · rw [pathSign, pathSign, if_neg (by simp [e]), if_neg e]
    exact orderSign_sub_div _ (h.place_ne _ _) (h.place_ne _ _)

theorem ArePlaced.pathSign_swap (s : ℤ) (g g' : List L) :
    pathSign i o t (-s) g' g = -pathSign i o t s g g' := by
  by_cases e : g = g'
  · simp [pathSign, e]
  · rw [pathSign, pathSign, if_neg e, if_neg (Ne.symm e)]
    exact orderSign_swap (h.place_injective.ne e)

theorem ArePlaced.pathSign_nil (s : ℤ) (a : L) (g : List L) :
    pathSign i o t s [] (a :: g) = orderSign t (i a) := by
  rw [pathSign, if_neg (by simp)]
  exact orderSign_of_near (h.abs_place_sub_tip _) (h.abs_place_sub_tip _) (h.start_ne a)

theorem ArePlaced.pathSign_cons_nil (s : ℤ) (a : L) (g : List L) :
    pathSign i o t s (a :: g) [] = orderSign (i a) t := by
  rw [pathSign, if_neg (by simp)]
  exact orderSign_of_near (h.abs_place_sub_tip _) (h.abs_place_sub_tip _) (h.start_ne a).symm

end Place

section Points

variable {L : Type*} (inn out : L → ℤ) (s s' : ℤ)

/-- The points of the letters are different, and greater than `0` and `1`. -/
structure ArePoints : Prop where
  inn_injective : Function.Injective inn
  out_injective : Function.Injective out
  inn_ne_out (a b : L) : inn a ≠ out b
  one_lt_inn (a : L) : 1 < inn a
  one_lt_out (a : L) : 1 < out a

/-- The number of braidings between the past `g`, `g'` and the future `f`, `f'` of two strands when
the first strand moves first. -/
noncomputable def leftExp (g f g' : List L) : ℤ :=
  pathSign inn out 0 s g g' + orderSign (place inn out 0 g') (place out inn 1 f)

/-- The number of braidings between the past `g`, `g'` and the future `f`, `f'` of two strands when
the second strand moves first. -/
noncomputable def rightExp (g f f' : List L) : ℤ :=
  orderSign (place inn out 0 g) (place out inn 1 f') - pathSign out inn 1 s' f f'

/-- The number of ends at which two paths cross. -/
noncomputable def endCrossings (p p' : List L) : ℕ :=
  (if leftExp inn out s [] p [] = rightExp inn out s' [] p p' then 0 else 1) +
    if leftExp inn out s p.reverse [] p'.reverse = rightExp inn out s' p.reverse [] [] then 0 else 1

variable {inn out s s'}

theorem orderSign_zero_one : orderSign (place inn out 0 []) (place out inn 1 []) = 1 := by
  simp [place, orderSign]

variable (h : ArePoints inn out)
include h

theorem ArePoints.before : ArePlaced inn out 0 :=
  ⟨h.inn_injective, h.inn_ne_out, fun a => (zero_lt_one.trans (h.one_lt_inn a)).ne,
    fun a => (zero_lt_one.trans (h.one_lt_out a)).ne⟩

theorem ArePoints.after : ArePlaced out inn 1 :=
  ⟨h.out_injective, fun a b => (h.inn_ne_out b a).symm, fun a => (h.one_lt_out a).ne,
    fun a => (h.one_lt_inn a).ne⟩

theorem ArePoints.tip_ne_tip (g f : List L) : tip inn 0 g ≠ tip out 1 f := by
  cases f with
  | nil =>
    cases g with
    | nil => exact zero_ne_one
    | cons a g => exact (h.one_lt_inn a).ne'
  | cons b f => exact h.before.tip_ne g b

theorem ArePoints.third_le (g f : List L) :
    1 / 3 ≤ |place inn out 0 g - place out inn 1 f| :=
  third_le_of_near (h.before.abs_place_sub_tip g) (h.after.abs_place_sub_tip f) (h.tip_ne_tip g f)

theorem ArePoints.place_ne_place (g f : List L) : place inn out 0 g ≠ place out inn 1 f := by
  intro e
  have := h.third_le g f
  rw [e, sub_self, abs_zero] at this
  norm_num at this

theorem ArePoints.orderSign_place (g f : List L) :
    orderSign (place inn out 0 g) (place out inn 1 f) = orderSign (tip inn 0 g) (tip out 1 f) :=
  orderSign_of_near (h.before.abs_place_sub_tip g) (h.after.abs_place_sub_tip f) (h.tip_ne_tip g f)

theorem ArePoints.orderSign_out (g : List L) (a : L) :
    orderSign (place inn out 0 g) (out a) = orderSign (tip inn 0 g) (out a) :=
  orderSign_of_near (h.before.abs_place_sub_tip g) (by simp) (h.before.tip_ne g a)

theorem ArePoints.orderSign_inn (a : L) (f : List L) :
    orderSign (inn a) (place out inn 1 f) = orderSign (inn a) (tip out 1 f) :=
  orderSign_of_near (by simp) (h.after.abs_place_sub_tip f) (h.after.tip_ne f a).symm

theorem ArePoints.orderSign_zero_out (a : L) : orderSign (place inn out 0 []) (out a) = 1 :=
  orderSign_of_lt (Int.cast_lt.2 (zero_lt_one.trans (h.one_lt_out a)))

theorem ArePoints.orderSign_inn_one (a : L) : orderSign (inn a) (place out inn 1 []) = -1 :=
  orderSign_of_gt (Int.cast_lt.2 (h.one_lt_inn a))

theorem ArePoints.orderSign_zero_place (f : List L) :
    orderSign (place inn out 0 []) (place out inn 1 f) = 1 := by
  cases f with
  | nil => exact orderSign_zero_one
  | cons b f => exact (h.orderSign_place _ _).trans ((h.orderSign_out [] b).symm.trans
      (h.orderSign_zero_out b))

theorem ArePoints.before_nil_cons (a : L) (g : List L) :
    pathSign inn out 0 s [] (a :: g) = 1 :=
  (h.before.pathSign_nil s a g).trans
    (orderSign_of_lt (Int.cast_lt.2 (zero_lt_one.trans (h.one_lt_inn a))))

theorem ArePoints.before_cons_nil (a : L) (g : List L) :
    pathSign inn out 0 s (a :: g) [] = -1 :=
  (h.before.pathSign_cons_nil s a g).trans
    (orderSign_of_gt (Int.cast_lt.2 (zero_lt_one.trans (h.one_lt_inn a))))

theorem ArePoints.after_nil_cons (a : L) (f : List L) :
    pathSign out inn 1 s [] (a :: f) = 1 :=
  (h.after.pathSign_nil s a f).trans (orderSign_of_lt (Int.cast_lt.2 (h.one_lt_out a)))

theorem ArePoints.after_cons_nil (a : L) (f : List L) :
    pathSign out inn 1 s (a :: f) [] = -1 :=
  (h.after.pathSign_cons_nil s a f).trans (orderSign_of_gt (Int.cast_lt.2 (h.one_lt_out a)))

/-- The two numbers of braidings are equal, or next to the order of the first strand. -/
theorem ArePoints.leftExp_eq_or (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (g f g' f' : List L) : leftExp inn out s g f g' = rightExp inn out s' g f f' ∨
      (leftExp inn out s g f g' = orderSign (place inn out 0 g) (place out inn 1 f) + 1 ∧
        rightExp inn out s' g f f' = orderSign (place inn out 0 g) (place out inn 1 f) - 1) ∨
      (leftExp inn out s g f g' = orderSign (place inn out 0 g) (place out inn 1 f) - 1 ∧
        rightExp inn out s' g f f' = orderSign (place inn out 0 g) (place out inn 1 f) + 1) := by
  have h₁ := h.place_ne_place g f
  have h₂ := h.place_ne_place g f'
  have h₃ := h.place_ne_place g' f
  have h₄ := h.place_ne_place g' f'
  have e₁ : g = g' → place inn out 0 g = place inn out 0 g' := congrArg _
  have e₂ : f = f' → place out inn 1 f = place out inn 1 f' := congrArg _
  unfold leftExp rightExp pathSign orderSign
  clear h
  grind

/-- The difference of the two numbers does not change along a common letter. -/
theorem ArePoints.leftExp_sub_rightExp_cons (a : L) (g g' f f' : List L) :
    leftExp inn out s g (a :: f) g' - rightExp inn out s' g (a :: f) (a :: f') =
      leftExp inn out s (a :: g) f (a :: g') - rightExp inn out s' (a :: g) f f' := by
  have h₁ (f : List L) : orderSign (place out inn 1 f) (inn a) =
      -orderSign (inn a) (place out inn 1 f) := orderSign_swap (h.after.place_ne f a).symm
  rw [leftExp, leftExp, rightExp, rightExp, h.before.pathSign_cons_cons,
    h.after.pathSign_cons_cons, h₁, h₁]
  simp only [h.orderSign_place, h.orderSign_out, h.orderSign_inn, tip]
  ring

theorem ArePoints.start_eq (g f f' : List L) :
    leftExp inn out s g f g - rightExp inn out s' g f f' =
      leftExp inn out s [] (g.reverse ++ f) [] -
        rightExp inn out s' [] (g.reverse ++ f) (g.reverse ++ f') := by
  induction g generalizing f f' with
  | nil => rfl
  | cons a g ih =>
    rw [← h.leftExp_sub_rightExp_cons, ih]
    simp

theorem ArePoints.finish_eq (g g' f : List L) :
    leftExp inn out s g f g' - rightExp inn out s' g f f =
      leftExp inn out s (f.reverse ++ g) [] (f.reverse ++ g') -
        rightExp inn out s' (f.reverse ++ g) [] [] := by
  induction f generalizing g g' with
  | nil => rfl
  | cons a f ih =>
    rw [h.leftExp_sub_rightExp_cons, ih]
    simp

theorem ArePoints.leftExp_nil_eq_iff (p p' : List L) :
    leftExp inn out s [] p [] = rightExp inn out s' [] p p' ↔ pathSign out inn 1 s' p p' = -s := by
  rw [leftExp, rightExp, h.orderSign_zero_place, h.orderSign_zero_place, pathSign, if_pos rfl]
  omega

/-- Paths that cross at the start do not when the strands are exchanged there. -/
theorem ArePoints.endCrossings_start (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    {p p' : List L} (hp : leftExp inn out s [] p [] ≠ rightExp inn out s' [] p p') :
    endCrossings inn out (-s) s' p p' < endCrossings inn out s s' p p' := by
  unfold endCrossings
  rw [if_neg hp]
  rw [ne_eq, h.leftExp_nil_eq_iff] at hp
  simp only [h.leftExp_nil_eq_iff]
  unfold leftExp rightExp pathSign orderSign at *
  have e : p.reverse = p'.reverse ↔ p = p' := List.reverse_inj
  grind

/-- Paths that cross at the end do not when the strands are exchanged there. -/
theorem ArePoints.endCrossings_finish (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    {p p' : List L}
    (hp : leftExp inn out s p.reverse [] p'.reverse ≠ rightExp inn out s' p.reverse [] []) :
    endCrossings inn out (-s) s' p' p < endCrossings inn out s s' p p' := by
  unfold endCrossings
  rw [if_neg hp]
  simp only [h.leftExp_nil_eq_iff]
  unfold leftExp rightExp pathSign orderSign at *
  have e : p.reverse = p'.reverse ↔ p = p' := List.reverse_inj
  have h₁ : place inn out 0 p.reverse ≠ place out inn 1 [] := h.place_ne_place _ _
  have h₂ : place inn out 0 p'.reverse ≠ place out inn 1 [] := h.place_ne_place _ _
  have h₃ : p ≠ p' → place inn out 0 p.reverse ≠ place inn out 0 p'.reverse := fun hp =>
    h.before.place_injective.ne (mt e.1 hp)
  have h₄ : p ≠ p' → place out inn 1 p ≠ place out inn 1 p' := h.after.place_injective.ne
  grind

end Points

end FurtherProofs.QuiverAzumaya
