/-
The state sum of a vertex model on a sliced tangle diagram with labelled end points.
-/
import Canon.Published2.VertexModel
import Canon.Diagram.Sliced
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# State sums of vertex models

* `Published2.VertexModel.ofWeights`: a vertex model is given by four families of weights.
* `Published2.VertexModel.pieceWeight`: the weight of an elementary piece with labelled ends.
* `Published2.VertexModel.rowWeight`: the product of the weights of the pieces of a row.
* `Published2.VertexModel.stateSum`: the sum over the labellings of a diagram.
* `Published2.VertexModel.operator_apply`: the state sums are the entries of the operator.
* `Published2.VertexModel.stateSum_append`: the state sum of a product of diagrams.
* `Published2.VertexModel.stateSum_zipWith`: the state sum of two diagrams side by side.
-/

namespace Published2.VertexModel

universe u v

open Diagram

variable {S : Type u} {k : Type v} [DecidableEq S] [CommSemiring k]

/-- The vertex model with given weights of the maxima, the minima and the two crossings.  The labels
of the ends are listed from left to right, first those of the top ends. -/
def ofWeights (max min : S → S → k) (crossPos crossNeg : S → S → S → S → k) : VertexModel S k where
  weight
    | .id => fun (x y : Fin 1 → S) => if x 0 = y 0 then 1 else 0
    | .crossPos => fun (x y : Fin 2 → S) => crossPos (x 0) (x 1) (y 0) (y 1)
    | .crossNeg => fun (x y : Fin 2 → S) => crossNeg (x 0) (x 1) (y 0) (y 1)
    | .max => fun _ (y : Fin 2 → S) => max (y 0) (y 1)
    | .min => fun (x : Fin 2 → S) _ => min (x 0) (x 1)
  weight_id _ _ := rfl

section ofWeights

variable (max min : S → S → k) (crossPos crossNeg : S → S → S → S → k) (a b c d : S)

/-- The given weights of the maxima. -/
@[simp]
theorem ofWeights_max :
    (ofWeights max min crossPos crossNeg).weight .max ![] ![a, b] = max a b := rfl

/-- The given weights of the minima. -/
@[simp]
theorem ofWeights_min :
    (ofWeights max min crossPos crossNeg).weight .min ![a, b] ![] = min a b := rfl

/-- The given weights of the crossings at which the strand from the bottom left passes over. -/
@[simp]
theorem ofWeights_crossPos :
    (ofWeights max min crossPos crossNeg).weight .crossPos ![a, b] ![c, d] = crossPos a b c d := rfl

/-- The given weights of the crossings at which the strand from the bottom right passes over. -/
@[simp]
theorem ofWeights_crossNeg :
    (ofWeights max min crossPos crossNeg).weight .crossNeg ![a, b] ![c, d] = crossNeg a b c d := rfl

end ofWeights

/-- The weight of an elementary piece with the labels `x` on its top ends and `y` on its bottom
ends, both listed from left to right.  Lists whose lengths are not the numbers of ends have
weight `0`. -/
def pieceWeight (M : VertexModel S k) (e : Elementary) (x y : List S) : k :=
  if h : x.length = e.ends true ∧ y.length = e.ends false then
    M.weight e (fun i => x.get (i.cast h.1.symm)) fun i => y.get (i.cast h.2.symm)
  else 0

/-- The weight of a row of elementary pieces with the labels `x` on its top ends and `y` on its
bottom ends, both listed from left to right: the product of the weights of its pieces. -/
def rowWeight (M : VertexModel S k) : List Elementary → List S → List S → k
  | [], x, y => if x = [] ∧ y = [] then 1 else 0
  | e :: s, x, y =>
    M.pieceWeight e (x.take (e.ends true)) (y.take (e.ends false)) *
      M.rowWeight s (x.drop (e.ends true)) (y.drop (e.ends false))

/-- The state sum of a sliced tangle diagram with the labels `x` on its top ends and `y` on its
bottom ends: the sum, over all ways to label the points of the diagram on the lines between the
rows, of the products of the weights of the rows. -/
def stateSum [Fintype S] (M : VertexModel S k) : List (List Elementary) → List S → List S → k
  | [], x, y => if x = y then 1 else 0
  | s :: w, x, y =>
    ∑ z : Fin (simpleEnds s false) → S,
      M.rowWeight s x (List.ofFn z) * M.stateSum w (List.ofFn z) y

variable (M : VertexModel S k)

/-- The weight of a piece is zero unless there is one label for each of its ends. -/
theorem pieceWeight_eq_zero {e : Elementary} {x y : List S}
    (h : ¬(x.length = e.ends true ∧ y.length = e.ends false)) : M.pieceWeight e x y = 0 :=
  dif_neg h

/-- The weight of a row is zero unless there is one label for each of its ends. -/
theorem rowWeight_eq_zero {s : List Elementary} {x y : List S}
    (h : ¬(x.length = simpleEnds s true ∧ y.length = simpleEnds s false)) :
    M.rowWeight s x y = 0 := by
  induction s generalizing x y with
  | nil =>
    refine if_neg fun h' => h ?_
    rw [h'.1, h'.2]
    exact ⟨rfl, rfl⟩
  | cons e s ih =>
    rw [rowWeight]
    by_cases h₁ : (x.take (e.ends true)).length = e.ends true ∧
        (y.take (e.ends false)).length = e.ends false
    · rw [ih fun h₂ => h ?_, mul_zero]
      rw [List.length_take, List.length_take] at h₁
      rw [List.length_drop, List.length_drop] at h₂
      have e₁ : simpleEnds (e :: s) true = e.ends true + simpleEnds s true := by simp [simpleEnds]
      have e₂ : simpleEnds (e :: s) false = e.ends false + simpleEnds s false := by
        simp [simpleEnds]
      omega
    · rw [M.pieceWeight_eq_zero h₁, zero_mul]

/-- The weight of two rows side by side is the product of their weights. -/
theorem rowWeight_append {s s' : List Elementary} {x x' y y' : List S}
    (hx : x.length = simpleEnds s true) (hy : y.length = simpleEnds s false) :
    M.rowWeight (s ++ s') (x ++ x') (y ++ y') = M.rowWeight s x y * M.rowWeight s' x' y' := by
  induction s generalizing x y with
  | nil =>
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
    obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hy
    simp [rowWeight]
  | cons e s ih =>
    have e₁ : simpleEnds (e :: s) true = e.ends true + simpleEnds s true := by simp [simpleEnds]
    have e₂ : simpleEnds (e :: s) false = e.ends false + simpleEnds s false := by
      simp [simpleEnds]
    rw [e₁] at hx
    rw [e₂] at hy
    rw [List.cons_append, rowWeight, rowWeight, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih, mul_assoc]
    · rw [List.length_drop]
      omega
    · rw [List.length_drop]
      omega

/-- The weight of a piece whose ends have the labels `x` and `y`. -/
theorem pieceWeight_ofFn (e : Elementary) (x : Fin (e.ends true) → S) (y : Fin (e.ends false) → S) :
    M.pieceWeight e (List.ofFn x) (List.ofFn y) = M.weight e x y := by
  rw [pieceWeight, dif_pos ⟨List.length_ofFn, List.length_ofFn⟩]
  congr 1 <;> exact funext fun i => by simp

/-- The weight of a vertical strand. -/
theorem pieceWeight_id (x y : List S) :
    M.pieceWeight .id x y = if x = y ∧ x.length = 1 then 1 else 0 := by
  rcases x with _ | ⟨a, _ | ⟨b, x⟩⟩
  · simp [pieceWeight, Elementary.ends]
  · rcases y with _ | ⟨c, _ | ⟨d, y⟩⟩
    · simp [pieceWeight, Elementary.ends]
    · exact ((M.pieceWeight_ofFn .id (fun _ => a) fun _ => c).trans (M.weight_id a c)).trans
        (if_congr (by simp) rfl rfl)
    · simp [pieceWeight, Elementary.ends]
  · simp [pieceWeight, Elementary.ends]

/-- The weight of a vertical strand with labelled ends. -/
theorem pieceWeight_id_singleton (a c : S) : M.pieceWeight .id [a] [c] = if a = c then 1 else 0 :=
  (M.pieceWeight_ofFn .id (fun _ => a) fun _ => c).trans (M.weight_id a c)

/-- The weight of a maximum. -/
theorem pieceWeight_max (c d : S) : M.pieceWeight .max [] [c, d] = M.weight .max ![] ![c, d] :=
  M.pieceWeight_ofFn .max ![] ![c, d]

/-- The weight of a minimum. -/
theorem pieceWeight_min (a b : S) : M.pieceWeight .min [a, b] [] = M.weight .min ![a, b] ![] :=
  M.pieceWeight_ofFn .min ![a, b] ![]

/-- The weight of a crossing at which the strand from the bottom left passes over. -/
theorem pieceWeight_crossPos (a b c d : S) :
    M.pieceWeight .crossPos [a, b] [c, d] = M.weight .crossPos ![a, b] ![c, d] :=
  M.pieceWeight_ofFn .crossPos ![a, b] ![c, d]

/-- The weight of a crossing at which the strand from the bottom right passes over. -/
theorem pieceWeight_crossNeg (a b c d : S) :
    M.pieceWeight .crossNeg [a, b] [c, d] = M.weight .crossNeg ![a, b] ![c, d] :=
  M.pieceWeight_ofFn .crossNeg ![a, b] ![c, d]

/-- The weights of a row are the entries of its operator. -/
theorem simpleOperator_apply (s : List Elementary) (x : Fin (simpleEnds s true) → S)
    (y : Fin (simpleEnds s false) → S) :
    M.simpleOperator s x y = M.rowWeight s (List.ofFn x) (List.ofFn y) := by
  induction s with
  | nil => exact (if_pos ⟨rfl, rfl⟩).symm
  | cons e s ih =>
    have h (b : Bool) (z : Fin (simpleEnds (e :: s) b) → S) :
        List.ofFn z = List.ofFn (fun i => z (Fin.castAdd (simpleEnds s b) i)) ++
          List.ofFn fun i => z (Fin.natAdd (e.ends b) i) := List.ofFn_add (f := z)
    rw [rowWeight, h true, h false, List.take_left' List.length_ofFn,
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      List.drop_left' List.length_ofFn, pieceWeight_ofFn]
    exact congrArg _ (ih _ _)

variable [Fintype S]

/-- The state sums are the entries of the operator of a sliced diagram. -/
theorem operator_apply (w : List (List Elementary)) {b t : ℕ} (h : IsSliced w b t)
    (x : Fin t → S) (y : Fin b → S) :
    M.operator w b t h x y = M.stateSum w (List.ofFn x) (List.ofFn y) := by
  induction w generalizing t with
  | nil =>
    obtain rfl : b = t := h
    exact (Matrix.one_apply (n := Fin b → S)).trans
      (if_congr List.ofFn_injective.eq_iff.symm rfl rfl)
  | cons s w ih =>
    obtain ⟨rfl, h⟩ := h
    exact Finset.sum_congr rfl fun z _ => congrArg₂ _ (M.simpleOperator_apply s x z) (ih h z)

/-- The number of end points at the top of a sliced diagram is determined by the word and by the
number of end points at the bottom. -/
theorem isSliced_unique {w : List (List Elementary)} {b t t' : ℕ} (h : IsSliced w b t)
    (h' : IsSliced w b t') : t = t' := by
  cases w with
  | nil => exact (Eq.symm h).trans h'
  | cons s w => exact h.1.symm.trans h'.1

/-- The state sum is zero unless the word is a sliced diagram with one label for each of its end
points. -/
theorem stateSum_eq_zero {w : List (List Elementary)} {x y : List S}
    (h : ¬IsSliced w y.length x.length) : M.stateSum w x y = 0 := by
  induction w generalizing x with
  | nil =>
    refine if_neg fun h' => h ?_
    rw [h']
    exact rfl
  | cons s w ih =>
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hx : x.length = simpleEnds s true
    · rw [ih fun h' => h ⟨hx.symm, ?_⟩, mul_zero]
      rwa [List.length_ofFn] at h'
    · rw [M.rowWeight_eq_zero fun h' => hx h'.1, zero_mul]

/-- The state sum of a product of two diagrams, the first on top of the second: the labels of the
`n` points where they meet are summed over. -/
theorem stateSum_append (w : List (List Elementary)) {w' : List (List Elementary)} {n : ℕ}
    {x y : List S} (h : IsSliced w' y.length n) :
    M.stateSum (w ++ w') x y =
      ∑ z : Fin n → S, M.stateSum w x (List.ofFn z) * M.stateSum w' (List.ofFn z) y := by
  induction w generalizing x with
  | nil =>
    simp only [List.nil_append, stateSum, ite_mul, one_mul, zero_mul]
    by_cases hx : ∃ z : Fin n → S, List.ofFn z = x
    · obtain ⟨z, rfl⟩ := hx
      simp [List.ofFn_injective.eq_iff]
    · rw [Finset.sum_eq_zero fun z _ => if_neg fun h' => hx ⟨z, h'.symm⟩,
        M.stateSum_eq_zero fun h' => hx ?_]
      obtain rfl : x.length = n := isSliced_unique h' h
      exact ⟨x.get, List.ofFn_get x⟩
  | cons s w ih =>
    simp only [List.cons_append, stateSum, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

omit [DecidableEq S] in
/-- A sum over the words of length `m + n` is a sum over the pairs of words of lengths `m` and
`n`. -/
theorem sum_ofFn_eq {p m n : ℕ} (h : p = m + n) (F : List S → k) :
    ∑ z : Fin p → S, F (List.ofFn z) =
      ∑ z : Fin m → S, ∑ z' : Fin n → S, F (List.ofFn z ++ List.ofFn z') := by
  subst h
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.appendEquiv m n)]
  exact Finset.sum_congr rfl fun z _ => congrArg F (List.ofFn_fin_append z.1 z.2)

/-- The state sum of two diagrams with equally many rows placed side by side is the product of
their state sums. -/
theorem stateSum_zipWith {w w' : List (List Elementary)} (hw : w.length = w'.length)
    {x x' y y' : List S} (h : IsSliced w y.length x.length) :
    M.stateSum (List.zipWith (· ++ ·) w w') (x ++ x') (y ++ y') =
      M.stateSum w x y * M.stateSum w' x' y' := by
  induction w generalizing w' x x' with
  | nil =>
    obtain rfl : w' = [] := List.eq_nil_of_length_eq_zero hw.symm
    have h' : x.length = y.length := Eq.symm h
    have e : x ++ x' = y ++ y' ↔ x = y ∧ x' = y' :=
      ⟨fun h => List.append_inj h h', fun h => by rw [h.1, h.2]⟩
    simp only [List.zipWith_nil_left, stateSum, e, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  | cons s w ih =>
    obtain _ | ⟨s', w'⟩ := w'
    · exact absurd hw (Nat.succ_ne_zero _)
    have e : simpleEnds (s ++ s') false = simpleEnds s false + simpleEnds s' false := by
      simp [simpleEnds]
    rw [List.zipWith_cons_cons, stateSum, stateSum, stateSum,
      sum_ofFn_eq e fun z => M.rowWeight (s ++ s') (x ++ x') z *
        M.stateSum (List.zipWith (· ++ ·) w w') z (y ++ y'), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [M.rowWeight_append h.1.symm (List.length_ofFn), ih (Nat.succ.inj hw)]
    · rw [mul_mul_mul_comm]
    · rw [List.length_ofFn]
      exact h.2

end Published2.VertexModel
