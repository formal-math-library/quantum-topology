/-
The tensors of labelled planar tangles and the operations on tangles.
-/
import Canon.Published.PlanarAlgebra.AnnularTensor
import Canon.Published.PlanarAlgebra.TangleTensor
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The tensors of labelled planar tangles and the operations on tangles

The tensor of a tangle that is one box is the tensor of its label, a string on the right of a
tangle contributes the identity matrix, and surrounding by an annular tangle acts linearly on
tensors.
-/

universe u v w

namespace Published.PlanarAlgebra

open PlanarAlgebraB

variable {L : ℕ → Type u} {K : Type v} {I : Type w} [CommRing K] [Fintype I] [DecidableEq I]
  (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The entries of the tensor of a list of slices are its state sums. -/
theorem tangleTensor_ofWord {s : Bool} {a b : ℕ} (w : List (Slice L)) (hw : Valid s a w b)
    (x : Fin a → I) (y : Fin b → I) :
    tangleTensor A (TangleB.ofWord w hw) x y = stateSum A w (List.ofFn x) (List.ofFn y) :=
  rfl

/-- The presenting map takes a tangle to its tensor. -/
theorem tensorHom_of {k : ℕ} (T : TangleB L false k k) :
    tensorHom A k (MonoidAlgebra.of K _ T) = tangleTensor A T := by
  rw [tensorHom, MonoidAlgebra.lift_of]
  rfl

/-- The tensor of a box is the tensor of its label. -/
theorem tangleTensor_box {k : ℕ} (l : L k) : tangleTensor A (TangleB.box l) = A k l := by
  ext x y
  exact stateSum_box A l x y

/-- The presenting maps are surjective when every tensor is the tensor of a label. -/
theorem tensorHom_surjective (hA : ∀ k, Function.Surjective (A k)) (k : ℕ) :
    Function.Surjective (tensorHom A k) := fun x => by
  obtain ⟨l, rfl⟩ := hA k x
  exact ⟨MonoidAlgebra.of K _ (TangleB.box l), by rw [tensorHom_of, tangleTensor_box]⟩

/-- A string on the right of a tangle contributes the identity matrix. -/
theorem tangleTensor_addStrand {s : Bool} {a b : ℕ} (T : TangleB L s a b) (x : Fin (a + 1) → I)
    (y : Fin (b + 1) → I) :
    tangleTensor A T.addStrand x y = if x (Fin.last a) = y (Fin.last b) then
      tangleTensor A T (Fin.init x) (Fin.init y) else 0 := by
  obtain ⟨w, hw⟩ := T
  have e {n : ℕ} (z : Fin (n + 1) → I) :
      List.ofFn z = List.ofFn (Fin.init z) ++ [z (Fin.last n)] := by
    rw [← ofFn_snoc, Fin.snoc_init_self]
  refine Eq.trans ?_ (stateSum_append_singleton A hw (r := List.ofFn (Fin.init x)) (by simp)
    (List.ofFn (Fin.init y)) (x (Fin.last a)) (y (Fin.last b)))
  rw [← e, ← e]
  rfl

/-- A string on the left of a tangle contributes the identity matrix. -/
theorem tangleTensor_addStrandLeft {s : Bool} {a b : ℕ} (T : TangleB L s a b) (x : Fin (a + 1) → I)
    (y : Fin (b + 1) → I) :
    tangleTensor A T.addStrandLeft x y =
      if x 0 = y 0 then tangleTensor A T (Fin.tail x) (Fin.tail y) else 0 := by
  obtain ⟨w, hw⟩ := T
  refine Eq.trans ?_ (stateSum_cons A hw (r := List.ofFn (Fin.tail x)) (by simp)
    (List.ofFn (Fin.tail y)) (x 0) (y 0))
  have e {n : ℕ} (z : Fin (n + 1) → I) : z 0 :: List.ofFn (Fin.tail z) = List.ofFn z := by
    rw [List.ofFn_succ]
    rfl
  rw [e, e]
  rfl

/-- Closing the last string around the right sums over a common last index. -/
theorem tangleTensor_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1))
    (x : Fin a → I) (y : Fin b → I) :
    tangleTensor A T.closeRight x y =
      ∑ i : I, tangleTensor A T (Fin.snoc x i : Fin (a + 1) → I)
        (Fin.snoc y i : Fin (b + 1) → I) := by
  obtain ⟨w, hw⟩ := T
  refine (stateSum_closeRight A hw (r := List.ofFn x) (by simp) (List.ofFn y)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [← ofFn_snoc, ← ofFn_snoc]
  rfl

/-- Closing the first string around the left sums over a common first index. -/
theorem tangleTensor_closeLeft {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1))
    (x : Fin a → I) (y : Fin b → I) :
    tangleTensor A T.closeLeft x y =
      ∑ i : I, tangleTensor A T (Fin.cons i x : Fin (a + 1) → I)
        (Fin.cons i y : Fin (b + 1) → I) := by
  obtain ⟨w, hw⟩ := T
  refine (stateSum_closeLeft A hw (r := List.ofFn x) (by simp) (List.ofFn y)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [← List.ofFn_cons, ← List.ofFn_cons]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The tensor at the hole is the tensor that is put there. -/
theorem holeTensor_none {k : ℕ} (X : Matrix (Fin k → I) (Fin k → I) K) :
    holeTensor A X k none = X :=
  Matrix.ext fun _ _ => dif_pos rfl

/-- The operator of a slice with the tensor of a tangle at the hole is the operator of the slices
with the tangle put into the hole. -/
theorem sliceOp_fill {j : ℕ} {t : List (Slice L)} (ht : Valid false j t j) {g : Slice (Holed L)}
    (hg : ∀ n ∈ g.hole, n = j) (f : List I → K) {r : List I} (hr : g.pos + g.top ≤ r.length) :
    sliceOp (holeTensor A (tangleTensor A (TangleB.ofWord t ht))) g f r =
      wordOp A (g.fill t) f r := by
  rcases g with ⟨i, (_ | _) | ⟨k, _ | l⟩⟩
  · rfl
  · rfl
  · obtain ⟨p, x, q, hp, rfl⟩ : ∃ (p : List I) (x : Fin k → I) (q : List I), p.length = i ∧
        r = p ++ List.ofFn x ++ q := exists_eq_append hr
    obtain rfl : k = j := hg k (List.mem_singleton_self k)
    subst hp
    have h₁ := wordOp_shift A ht f p q (r := List.ofFn x) List.length_ofFn
    rw [wordOp_apply A ht _ List.length_ofFn, ← List.append_assoc] at h₁
    have h₂ := sliceOp_box (holeTensor A (tangleTensor A (TangleB.ofWord t ht))) f p q
      (none : Holed L k) x
    rw [holeTensor_none] at h₂
    refine h₂.trans (Eq.trans ?_ h₁.symm)
    exact Finset.sum_congr rfl fun y _ => by rw [List.append_assoc]; rfl
  · rfl

/-- The operator of a list of slices with the tensor of a tangle at the holes is the operator of the
list with the tangle put into the holes. -/
theorem wordOp_fill {j : ℕ} {t : List (Slice L)} (ht : Valid false j t j) {s : Bool} {a b : ℕ}
    {w : List (Slice (Holed L))} (hw : Valid s a w b) (hj : ∀ n ∈ holes w, n = j) (f : List I → K)
    {r : List I} (hr : r.length = a) :
    wordOp (holeTensor A (tangleTensor A (TangleB.ofWord t ht))) w f r =
      wordOp A (fill t w) f r := by
  induction w generalizing a r with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [holes_cons] at hj
    rw [fill_cons, wordOp_append, wordOp_cons, ← sliceOp_fill A ht
      (fun n hn => hj n (List.mem_append_left _ hn)) _ (hr ▸ hg.pos_add_top_le)]
    obtain ⟨p, x, q, hp, rfl⟩ := exists_eq_append (hr ▸ hg.pos_add_top_le)
    rw [sliceOp_append _ g _ hp, sliceOp_append _ g _ hp]
    exact Finset.sum_congr rfl fun y _ => by
      rw [ih hw (fun n hn => hj n (List.mem_append_right _ hn)) (length_of_fits y hr)]

/-- The linear map of an annular tangle takes the tensor of a tangle to the tensor of the tangle
surrounded by the annular tangle. -/
theorem annularTensor_tangleTensor {j k : ℕ} (T : AnnularTangle L j k) (S : TangleB L false j j) :
    annularTensor A T (tangleTensor A S) = tangleTensor A (T.act S) := by
  obtain ⟨w, hw, hj⟩ := T
  obtain ⟨t, ht⟩ := S
  ext x y
  refine (stateSum_eq_wordOp _ w _ _).trans (Eq.trans ?_ (stateSum_eq_wordOp A (fill t w) _ _).symm)
  exact wordOp_fill A ht hw (fun n hn => List.mem_singleton.1 (hj ▸ hn)) _ List.length_ofFn

/-- The kernels of the presenting maps are stable under annular tangles. -/
theorem tensorHom_mapDomain_act {j k : ℕ} (T : AnnularTangle L j k)
    {x : MonoidAlgebra K (TangleB L false j j)} (hx : tensorHom A j x = 0) :
    tensorHom A k (MonoidAlgebra.mapDomain T.act x) = 0 := by
  have h : (tensorHom A k).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap K K T.act =
      annularTensor A T ∘ₗ (tensorHom A j).toLinearMap := by
    refine MonoidAlgebra.lhom_ext' fun S => LinearMap.ext_ring ?_
    have h₁ := (tensorHom_of A (T.act S)).trans ((annularTensor_tangleTensor A T S).symm.trans
      (congrArg (annularTensor A T) (tensorHom_of A S).symm))
    simpa [MonoidAlgebra.of_apply] using h₁
  exact (LinearMap.congr_fun h x).trans (by simp [hx])

end Published.PlanarAlgebra
