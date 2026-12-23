import Canon.Lemmas.JonesCounting.GaussThree
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.Finite

/-!
# The Gauss sum of a quadratic form over the integers modulo three, in polynomial time

The elimination `JonesCounting.gaussThree` of `Canon.Lemmas.JonesCounting.GaussThree` gives, for
a symmetric table of numbers below `3`, the sign bit and the exponent of the power of `1 + 2 ω`
that is the Gauss sum of the table. Here it is shown to be a function of the typed layer
`Complexity.PolyTime`: each of its steps is made of maps, pairings and folds of lists of
integers modulo `3` (written one letter each), and a step makes the state larger by at most
`2`, the matrix getting smaller and the exponent, in unary, longer by at most two units.

* `JonesCounting.polyTime_gaussStep`, `JonesCounting.size_gaussStep_le`: one step.
* `JonesCounting.polyTime_gaussThree`: the elimination.
-/

namespace JonesCounting

open Complexity PCode

/-- An integer modulo `3` is one letter. -/
local instance instPCodeZModThree : PCode (ZMod 3) :=
  PCode.ofFintype (ZMod 3)

/-- The size of an integer modulo `3`. -/
private theorem size_zmod_three (a : ZMod 3) : size a = 1 :=
  rfl

section Sizes

variable {α β γ : Type} [PCode α]

/-- A list without its first member is not larger than the list. -/
private theorem size_tail_le (l : List α) : size l.tail ≤ size l := by
  rw [← List.drop_one]
  exact size_drop_le l 1

/-- The image of a list under a function that does not make the members larger is not larger
than the list. -/
private theorem size_map_le [PCode β] {f : α → β} (h : ∀ a, size (f a) ≤ size a) (l : List α) :
    size (l.map f) ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons, size_cons, size_cons]
    have := h a
    omega

/-- Two lists combined member by member, by a function whose values are not larger than the
members of the first list, give a list that is not larger than the first. -/
private theorem size_zipWith_le [PCode γ] {g : α → β → γ} (h : ∀ a b, size (g a b) ≤ size a)
    (l₁ : List α) (l₂ : List β) : size (List.zipWith g l₁ l₂) ≤ size l₁ := by
  induction l₁ generalizing l₂ with
  | nil => exact le_rfl
  | cons a l₁ ih =>
    cases l₂ with
    | nil => rw [List.zipWith_nil_right, size_nil]; exact Nat.zero_le _
    | cons b l₂ =>
      rw [List.zipWith_cons_cons, size_cons, size_cons]
      have := h a b
      have := ih l₂
      omega

end Sizes

variable {γ : Type} [PCode γ]

/-- The dot product of two lists computed in polynomial time. -/
@[fun_prop]
theorem polyTime_listDot {u v : γ → List (ZMod 3)} (hu : PolyTime u) (hv : PolyTime v) :
    PolyTime fun c => listDot (u c) (v c) := by
  have hmul : PolyTime fun p : γ × ZMod 3 × ZMod 3 => p.2.1 * p.2.2 :=
    (PolyTime.of_finite fun q : ZMod 3 × ZMod 3 => q.1 * q.2).comp PolyTime.snd'
  have hadd : PolyTime fun p : γ × ZMod 3 × ZMod 3 => p.2.1 + p.2.2 :=
    (PolyTime.of_finite fun q : ZMod 3 × ZMod 3 => q.1 + q.2).comp PolyTime.snd'
  have hzip : PolyTime fun c => List.zipWith (fun a b => a * b) (u c) (v c) :=
    PolyTime.zipWith (g := fun (_ : γ) (a b : ZMod 3) => a * b) hmul hu hv
  have h := PolyTime.foldl_of_size_le_add (f := fun (_ : γ) (b a : ZMod 3) => b + a)
    (init := fun _ => (0 : ZMod 3)) hadd (polyTime_const _) hzip 0 fun c b a _ => by
      rw [Polynomial.eval_zero]
      exact le_rfl
  refine h.congr fun c => ?_
  rw [listDot, List.sum_eq_foldl]

/-- The value of the quadratic form of a list of rows at a list, both computed in polynomial
time. -/
theorem polyTime_listQuad {L : γ → List (List (ZMod 3))} {v : γ → List (ZMod 3)}
    (hL : PolyTime L) (hv : PolyTime v) : PolyTime fun c => listQuad (L c) (v c) := by
  unfold listQuad
  fun_prop

/-- Whether an integer modulo `3` computed in polynomial time is `0`. -/
theorem polyTime_decide_eq_zero {a : γ → ZMod 3} (ha : PolyTime a) :
    PolyTime fun c => decide (a c = 0) :=
  (PolyTime.of_finite fun x : ZMod 3 => decide (x = 0)).comp ha

/-- Whether an integer modulo `3` computed in polynomial time is not `0`. -/
theorem polyTime_decide_ne_zero {a : γ → ZMod 3} (ha : PolyTime a) :
    PolyTime fun c => decide (a c ≠ 0) :=
  (PolyTime.of_finite fun x : ZMod 3 => decide (x ≠ 0)).comp ha

/-- `keepLast` of a list computed in polynomial time. -/
@[fun_prop]
theorem polyTime_keepLast {r : γ → List (ZMod 3)} (hr : PolyTime r) :
    PolyTime fun c => keepLast (r c) := by
  have hall : PolyTime fun p : γ × List (ZMod 3) × ZMod 3 =>
      decide (p.2.1.all (fun b => decide (b = 0)) = true) :=
    (PolyTime.all (p := fun _ b => decide (b = 0)) (polyTime_decide_eq_zero PolyTime.snd')
      PolyTime.snd'.fst).congr fun p => Bool.decide_eq_true.symm
  have hf : PolyTime fun p : γ × List (ZMod 3) × ZMod 3 =>
      (if p.2.1.all (fun b => decide (b = 0)) then p.2.2 else 0) :: p.2.1 :=
    (PolyTime.ite hall PolyTime.snd'.snd (polyTime_const 0)).cons PolyTime.snd'.fst
  have h := PolyTime.foldl_of_size_le_add
    (f := fun (_ : γ) (acc : List (ZMod 3)) (a : ZMod 3) =>
      (if acc.all (fun b => decide (b = 0)) then a else 0) :: acc)
    (init := fun _ => ([] : List (ZMod 3))) hf (polyTime_const _) hr.reverse 2
    fun c b a _ => by
      rw [size_cons, size_zmod_three, Polynomial.eval_ofNat]
      omega
  refine h.congr fun c => ?_
  rw [List.foldl_reverse, keepLast]

/-- The pivot vector of a list of rows computed in polynomial time. -/
theorem polyTime_pivotVector {L : γ → List (List (ZMod 3))} (hL : PolyTime L) :
    PolyTime fun c => pivotVector (L c) := by
  have hw : PolyTime fun c => keepLast ((L c).head?.getD []).tail := by fun_prop
  have hzero : PolyTime fun c => (keepLast ((L c).head?.getD []).tail).map fun _ => (0 : ZMod 3) :=
    PolyTime.map (g := fun _ _ => (0 : ZMod 3)) (polyTime_const 0) hw
  have hdouble : PolyTime fun c =>
      (keepLast ((L c).head?.getD []).tail).map fun a => (2 : ZMod 3) * a :=
    PolyTime.map (g := fun _ a => (2 : ZMod 3) * a)
      ((PolyTime.of_finite fun a : ZMod 3 => (2 : ZMod 3) * a).comp PolyTime.snd') hw
  have hone : PolyTime fun _ : γ => (1 : ZMod 3) := polyTime_const 1
  unfold pivotVector
  exact PolyTime.ite (polyTime_decide_ne_zero (polyTime_listQuad hL (hone.cons hzero)))
    (hone.cons hzero)
    (PolyTime.ite (polyTime_decide_ne_zero (polyTime_listQuad hL (hone.cons hw)))
      (hone.cons hw) (hone.cons hdouble))

/-- The rows of `N - c u uᵀ` computed in polynomial time. -/
theorem polyTime_rankOneSub {a : γ → ZMod 3} {u : γ → List (ZMod 3)}
    {N : γ → List (List (ZMod 3))} (ha : PolyTime a) (hu : PolyTime u) (hN : PolyTime N) :
    PolyTime fun c => rankOneSub (a c) (u c) (N c) := by
  -- an entry, from the parameter `((c, row, x), n, b)`
  have hentry : PolyTime fun p : (γ × List (ZMod 3) × ZMod 3) × ZMod 3 × ZMod 3 =>
      p.2.1 - a p.1.1 * p.1.2.2 * p.2.2 :=
    PolyTime.comp
      (f := fun q : (ZMod 3 × ZMod 3) × ZMod 3 × ZMod 3 => q.2.1 - q.1.1 * q.1.2 * q.2.2)
      (g := fun p : (γ × List (ZMod 3) × ZMod 3) × ZMod 3 × ZMod 3 => ((a p.1.1, p.1.2.2), p.2))
      (PolyTime.of_finite _) (by fun_prop)
  have hrow : PolyTime fun p : γ × List (ZMod 3) × ZMod 3 =>
      List.zipWith (fun n b => n - a p.1 * p.2.2 * b) p.2.1 (u p.1) :=
    PolyTime.zipWith (g := fun (p : γ × List (ZMod 3) × ZMod 3) n b => n - a p.1 * p.2.2 * b)
      hentry PolyTime.snd'.fst (hu.comp PolyTime.fst')
  exact PolyTime.zipWith
    (g := fun c row x => List.zipWith (fun n b => n - a c * x * b) row (u c)) hrow hN hu

/-- The rows left by the elimination along a list, computed in polynomial time. -/
theorem polyTime_elimList {L : γ → List (List (ZMod 3))} {v : γ → List (ZMod 3)}
    (hL : PolyTime L) (hv : PolyTime v) : PolyTime fun c => elimList (L c) (v c) := by
  have hinv : PolyTime fun c => (listQuad (L c) (v c))⁻¹ :=
    (PolyTime.of_finite fun x : ZMod 3 => x⁻¹).comp (polyTime_listQuad hL hv)
  have hu : PolyTime fun c => ((L c).map fun row => listDot row (v c)).tail := by fun_prop
  have hN : PolyTime fun c => (L c).tail.map List.tail := by fun_prop
  exact polyTime_rankOneSub hinv hu hN

/-- One step of the elimination is computed in polynomial time. -/
theorem polyTime_gaussStep : PolyTime gaussStep := by
  have hL : PolyTime fun S : List (List (ZMod 3)) × Bool × List Unit => S.1 := PolyTime.fst'
  have hs : PolyTime fun S : List (List (ZMod 3)) × Bool × List Unit => S.2.1 :=
    PolyTime.snd'.fst
  have hc : PolyTime fun S : List (List (ZMod 3)) × Bool × List Unit => S.2.2 :=
    PolyTime.snd'.snd
  have hall : PolyTime fun S : List (List (ZMod 3)) × Bool × List Unit =>
      decide ((S.1.head?.getD []).all (fun b => decide (b = 0)) = true) :=
    (PolyTime.all (p := fun _ b => decide (b = 0)) (polyTime_decide_eq_zero PolyTime.snd')
      (hL.head?.getD (polyTime_const []))).congr fun _ => Bool.decide_eq_true.symm
  have hdrop : PolyTime fun S : List (List (ZMod 3)) × Bool × List Unit =>
      (S.1.tail.map List.tail, !S.2.1, () :: () :: S.2.2) := by
    fun_prop
  have hpiv : PolyTime fun S : List (List (ZMod 3)) × Bool × List Unit => pivotVector S.1 :=
    polyTime_pivotVector hL
  have hflip : PolyTime fun S : List (List (ZMod 3)) × Bool × List Unit =>
      xor S.2.1 (decide (listQuad S.1 (pivotVector S.1) = 2)) :=
    (PolyTime.of_finite fun q : Bool × ZMod 3 => xor q.1 (decide (q.2 = 2))).comp
      (hs.prodMk (polyTime_listQuad hL hpiv))
  exact PolyTime.ite hall hdrop
    ((polyTime_elimList hL hpiv).prodMk (hflip.prodMk ((polyTime_const ()).cons hc)))

/-- The rows left by the elimination along a list are not larger than the rows before. -/
theorem size_elimList_le (L : List (List (ZMod 3))) (v : List (ZMod 3)) :
    size (elimList L v) ≤ size L := by
  have h1 : size (elimList L v) ≤ size (L.tail.map List.tail) := by
    unfold elimList rankOneSub
    exact size_zipWith_le (fun (row : List (ZMod 3)) (_ : ZMod 3) =>
      size_zipWith_le (α := ZMod 3) (β := ZMod 3) (γ := ZMod 3)
        (fun _ _ => ((size_zmod_three _).trans (size_zmod_three _).symm).le) row _) _ _
  exact h1.trans ((size_map_le size_tail_le _).trans (size_tail_le L))

/-- One step of the elimination makes the state larger by at most `2`. -/
theorem size_gaussStep_le (S : List (List (ZMod 3)) × Bool × List Unit) :
    size (gaussStep S) ≤ size S + 2 := by
  have h0 : size () = 0 := rfl
  have hbool : ∀ b b' : Bool, size b = size b' := fun _ _ => rfl
  unfold gaussStep
  split_ifs
  · have h1 := (size_map_le size_tail_le S.1.tail).trans (size_tail_le S.1)
    have h2 := hbool (!S.2.1) S.2.1
    rw [size_prod, size_prod, size_prod S, size_prod S.2]
    dsimp only
    rw [size_cons, size_cons, h0]
    omega
  · have h1 := size_elimList_le S.1 (pivotVector S.1)
    have h2 := hbool (xor S.2.1 (decide (listQuad S.1 (pivotVector S.1) = 2))) S.2.1
    rw [size_prod, size_prod, size_prod S, size_prod S.2]
    dsimp only
    rw [size_cons, h0]
    omega

/-- **The Gauss sum of a quadratic form over the integers modulo three is computed in
polynomial time**: the sign bit and the exponent in unary that the elimination gives on a
table. -/
theorem polyTime_gaussThree : PolyTime gaussThree := by
  have hentry : PolyTime fun p : (List (List (Fin 3)) × List (Fin 3)) × Fin 3 =>
      ((p.2 : ℕ) : ZMod 3) :=
    (PolyTime.of_finite fun a : Fin 3 => ((a : ℕ) : ZMod 3)).comp PolyTime.snd'
  have hrow : PolyTime fun p : List (List (Fin 3)) × List (Fin 3) =>
      p.2.map fun a : Fin 3 => ((a : ℕ) : ZMod 3) :=
    PolyTime.map (g := fun _ (a : Fin 3) => ((a : ℕ) : ZMod 3)) hentry PolyTime.snd'
  have hrows : PolyTime fun T : List (List (Fin 3)) =>
      T.map fun row => row.map fun a : Fin 3 => ((a : ℕ) : ZMod 3) :=
    PolyTime.map (g := fun _ (row : List (Fin 3)) => row.map fun a : Fin 3 => ((a : ℕ) : ZMod 3))
      hrow polyTime_id
  have hstep : PolyTime fun p : List (List (Fin 3)) ×
      (List (List (ZMod 3)) × Bool × List Unit) × List (Fin 3) => gaussStep p.2.1 :=
    polyTime_gaussStep.comp PolyTime.snd'.fst
  have h := PolyTime.foldl_of_size_le_add
    (f := fun (_ : List (List (Fin 3))) S (_ : List (Fin 3)) => gaussStep S)
    (init := fun T => (T.map fun row => row.map fun a : Fin 3 => ((a : ℕ) : ZMod 3), false, []))
    (l := fun T => T) hstep
    (hrows.prodMk ((polyTime_const false).prodMk (polyTime_const [])))
    polyTime_id 2 fun c b a _ => by
      rw [Polynomial.eval_ofNat]
      exact size_gaussStep_le b
  exact h.snd

end JonesCounting
