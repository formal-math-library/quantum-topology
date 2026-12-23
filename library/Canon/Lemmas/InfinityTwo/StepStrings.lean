/-
Strings of elements of a monoid given by a function on the edges of a simplicial set.
-/
import Canon.Lemmas.HigherCat.LaxArrowOrdered

/-!
# Strings of the values of a function on edges

A function `f` from the edges of a simplicial set to a commutative monoid gives each simplex the
string of its values at the steps of the simplex. The composites of this string are compared with
the values of `f` at the other edges of the simplex.

## Main definitions and results

* `AdditionalLemmas.stepString`: the string of the values at the steps of a simplex.
* `AdditionalLemmas.stepString_rel`: a relation between products of values and values at composites
  follows from its cases of two factors and of none.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat SimplexCategory

namespace AdditionalLemmas

variable {M : Type u} [CommMonoid M] {K : SSet.{u}} (f : K _⦋1⦌ → M)

/-- The string of the values of a function at the steps of a simplex. -/
def stepString {n : ℕ} (a : K _⦋n⦌) : MonoidChain M n :=
  MonoidChain.ofTuple fun j : Fin n => f (K.map (mkOfSucc j).op a)

variable {n : ℕ} (a : K _⦋n⦌)

/-- Between two consecutive vertices the string of a simplex has the value of the function there. -/
theorem stepString_eq_of_succ {i j : Fin (n + 1)} (h : i ≤ j) (h' : (j : ℕ) = i + 1) :
    (stepString f a).1 i j = f (K.map (mkOfLe i j h).op a) := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin n, l.castSucc = i := ⟨⟨i, by lia⟩, rfl⟩
  obtain rfl : l.succ = j := Fin.ext h'.symm
  exact (MonoidChain.ofTuple_step _ l).trans
    (congrArg (fun α : ⦋1⦌ ⟶ ⦋n⦌ => f (K.map α.op a)) (Hom.ext_one_left _ _))

/-- The edge of a simplex from a vertex to itself is degenerate. -/
theorem map_mkOfLe_self (l : Fin (n + 1)) (h : l ≤ l) : K.map (mkOfLe l l h).op a =
    K.σ 0 (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ l).op a) := by
  rw [SimplicialObject.σ, ← K.map_comp_apply, ← op_comp]
  exact congrArg (fun α : ⦋1⦌ ⟶ ⦋n⦌ => K.map α.op a) (Hom.ext_one_left _ _)

/-- If the function is `1` at the degenerate edges, then the string of a simplex has the value of
the function between two vertices that are consecutive or equal. -/
theorem stepString_eq_of_le_succ (hid : ∀ c : K _⦋0⦌, f (K.σ 0 c) = 1) {i j : Fin (n + 1)}
    (h : i ≤ j) (h' : (j : ℕ) ≤ i + 1) :
    (stepString f a).1 i j = f (K.map (mkOfLe i j h).op a) := by
  obtain rfl | h₁ := h.eq_or_lt
  · rw [map_mkOfLe_self, MonoidChain.apply_self, hid]
  · exact stepString_eq_of_succ f a h (le_antisymm h' h₁)

/-- A relation between products of values and values at composites follows from its cases of two
factors and of none. -/
theorem stepString_rel {r : M → M → Prop} (hmul : ∀ a b c, r a b → r (a * c) (b * c))
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (hcomp : ∀ σ : K _⦋2⦌, r (f (K.δ 2 σ) * f (K.δ 0 σ)) (f (K.δ 1 σ)))
    (hid : ∀ c : K _⦋0⦌, r 1 (f (K.σ 0 c))) {i j : Fin (n + 1)} (h : i ≤ j) :
    r ((stepString f a).1 i j) (f (K.map (mkOfLe i j h).op a)) := by
  have hmap {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 2)) (β : ⦋m + 1⦌ ⟶ ⦋n⦌)
      (hβ : SimplexCategory.δ i ≫ β = α) : K.δ i (K.map β.op a) = K.map α.op a := by
    subst hβ
    exact (K.map_comp_apply β.op (SimplexCategory.δ i).op a).symm
  have hdiag (l : Fin (n + 1)) : r ((stepString f a).1 l l)
      (f (K.map (mkOfLe l l le_rfl).op a)) := by
    rw [map_mkOfLe_self, MonoidChain.apply_self]
    exact hid _
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm h (Fin.zero_le i)
    exact hdiag 0
  | succ l ih =>
    obtain rfl | h' := h.eq_or_lt
    · exact hdiag _
    · have h' : i ≤ l.castSucc := Fin.le_castSucc_iff.2 h'
      rw [← MonoidChain.apply_mul_apply _ h' (Fin.castSucc_le_succ l),
        stepString_eq_of_succ f a (Fin.castSucc_le_succ l) rfl]
      refine htrans _ _ _ (hmul _ _ _ (ih h')) ?_
      have := hcomp (K.map (mkOfLeComp i l.castSucc l.succ h' (Fin.castSucc_le_succ l)).op a)
      rwa [hmap (mkOfLe i l.castSucc h') 2 _ (Hom.ext_one_left _ _),
        hmap (mkOfLe l.castSucc l.succ (Fin.castSucc_le_succ l)) 0 _ (Hom.ext_one_left _ _),
        hmap (mkOfLe i l.succ h) 1 _ (Hom.ext_one_left _ _)] at this

/-- The steps of the string of a restricted simplex are the values at the images of the steps. -/
theorem stepString_map_step {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin m) :
    (stepString f (K.map θ.op a)).1 j.castSucc j.succ = f (K.map (mkOfLe (θ.toOrderHom j.castSucc)
      (θ.toOrderHom j.succ) (θ.toOrderHom.monotone (Fin.castSucc_le_succ j))).op a) := by
  rw [stepString_eq_of_succ f _ (Fin.castSucc_le_succ j) rfl, ← K.map_comp_apply, ← op_comp]
  exact congrArg (fun α : ⦋1⦌ ⟶ ⦋n⦌ => f (K.map α.op a)) (Hom.ext_one_left _ _)

end AdditionalLemmas
