import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OrderedBar

/-!
# The ordered bar construction is complete in its bar directions

Let `P` be a partially ordered commutative monoid in which a sum vanishes only when its terms
do, such as the natural numbers with addition. As a monoidal category it has no invertible
object besides its unit. So the ordered bar construction of `P` satisfies the completeness
condition in each of its bar directions, for all values of the other indices: an edge with an
inverse is degenerate.

## Main results

* `HigherCat.barSet_map_δ_two_eq_zero`: in the bar construction, a `2`-simplex whose middle
  face is zero has a zero last face.
* `HigherCat.orderedBar_slice_castSucc_isCompleteSegalSpace`: the slices of the ordered bar
  construction in its bar directions are complete Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {k : ℕ} (P : Type u) [AddCommMonoid P]

/-- The map to `⦋0⦌` sends a zero labelling to a zero labelling: a degenerate simplex of the bar
construction in direction `i` is zero. -/
theorem barSet_map_σ_eq_zero (i : Fin k) (m : Fin k → SimplexCategory)
    (v : (barSet k P).obj (op ((sliceFunctor i m).obj ⦋0⦌))) :
    (barSet k P).map ((sliceFunctor i m).map (SimplexCategory.σ (0 : Fin 1))).op v =
      barSet.zero P _ := by
  have hl : ((sliceFunctor i m).obj ⦋0⦌ i).len = 0 := by
    rw [sliceFunctor_len, if_pos rfl]
  rw [barSet.eq_zero_of_len_eq_zero hl v]
  rfl

variable {P}

/-- In the bar construction of a commutative monoid in which a sum vanishes only when its terms
do, a `2`-simplex in direction `i` whose middle face is zero has a zero last face. -/
theorem barSet_map_δ_two_eq_zero (hP : ∀ a b : P, a + b = 0 → a = 0) (i : Fin k)
    (m : Fin k → SimplexCategory) (w : (barSet k P).obj (op ((sliceFunctor i m).obj ⦋2⦌)))
    (h : (barSet k P).map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))).op w =
      barSet.zero P _) :
    (barSet k P).map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))).op w =
      barSet.zero P _ := by
  apply Subtype.ext
  funext p q
  show w.1 (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) p)
    (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q) = 0
  by_cases hpq : q i ≤ p i
  · exact w.2.1 _ _
      ⟨i, (((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) i).toOrderHom.monotone hpq⟩
  · have hl : ((sliceFunctor i m).obj ⦋1⦌ i).len = 1 := by
      rw [sliceFunctor_len, if_pos rfl]
    have hl2 : ((sliceFunctor i m).obj ⦋2⦌ i).len = 2 := by
      rw [sliceFunctor_len, if_pos rfl]
    have hlt : (p i : ℕ) < q i := not_le.1 hpq
    have hq2 : (q i : ℕ) < ((sliceFunctor i m).obj ⦋1⦌ i).len + 1 := (q i).2
    have hp0 : (p i : ℕ) = 0 := by omega
    have hq1 : (q i : ℕ) = 1 := by omega
    have h0 : w.1 (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p)
        (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q) = 0 :=
      congrArg (fun f : (barSet k P).obj (op ((sliceFunctor i m).obj ⦋1⦌)) => f.1 p q) h
    have v1 : ∀ (g : ⦋1⦌ ⟶ ⦋2⦌) (r : GridVertex ((sliceFunctor i m).obj ⦋1⦌))
        (hr : (r i : ℕ) < 1 + 1),
        (GridVertex.map ((sliceFunctor i m).map g) r i : ℕ) = (g.toOrderHom ⟨r i, hr⟩ : ℕ) :=
      fun g r hr => sliceFunctor_map_val_self i m g (r i) hr
    have v2 : ∀ (g : ⦋1⦌ ⟶ ⦋2⦌) (r : GridVertex ((sliceFunctor i m).obj ⦋1⦌)) (j : Fin k),
        j ≠ i → (GridVertex.map ((sliceFunctor i m).map g) r j : ℕ) = r j :=
      fun g r j hj => sliceFunctor_map_val_of_ne i m g hj (r j)
    have p2 : (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) p i : ℕ)
        = 0 := by
      rw [v1 _ p (by omega)]
      have : (⟨(p i : ℕ), by omega⟩ : Fin (1 + 1)) = 0 := Fin.ext hp0
      rw [this]
      rfl
    have p1 : (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p i : ℕ)
        = 0 := by
      rw [v1 _ p (by omega)]
      have : (⟨(p i : ℕ), by omega⟩ : Fin (1 + 1)) = 0 := Fin.ext hp0
      rw [this]
      rfl
    have q2 : (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q i : ℕ)
        = 1 := by
      rw [v1 _ q (by omega)]
      have : (⟨(q i : ℕ), by omega⟩ : Fin (1 + 1)) = 1 := Fin.ext hq1
      rw [this]
      rfl
    have q1 : (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q i : ℕ)
        = 2 := by
      rw [v1 _ q (by omega)]
      have : (⟨(q i : ℕ), by omega⟩ : Fin (1 + 1)) = 1 := Fin.ext hq1
      rw [this]
      rfl
    let y : Fin (((sliceFunctor i m).obj ⦋2⦌ i).len + 1) := ⟨1, by omega⟩
    have hsplit := w.2.2 i
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q) y
      (show (_ : ℕ) ≤ 1 by omega) (show 1 ≤ (_ : ℕ) by omega)
    have e1 : GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) p =
        GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p := by
      funext j
      apply Fin.ext
      by_cases hj : j = i
      · subst hj
        rw [p2, p1]
      · rw [v2 _ p j hj, v2 _ p j hj]
    have e2 : GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q =
        Function.update
          (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q) i y := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact Fin.ext q2
      · rw [Function.update_of_ne hj]
        apply Fin.ext
        rw [v2 _ q j hj, v2 _ q j hj]
    rw [e1, e2]
    exact hP _ _ (hsplit.symm.trans h0)

variable (P) [PartialOrder P] [IsOrderedAddMonoid P]

/-- The slices of the ordered bar construction in its bar directions are complete Segal spaces,
for all values of the other indices, when a sum in `P` vanishes only when its terms do: an
edge of such a slice is a chain of labellings of a grid with one cell in the direction of the
slice, and if it has an inverse all its labels are zero. -/
theorem orderedBar_slice_castSucc_isCompleteSegalSpace (hP : ∀ a b : P, a + b = 0 → a = 0)
    (i : Fin k) (x : Fin (k + 1) → SimplexCategory) :
    IsCompleteSegalSpace ((orderedBar k P).slice i.castSucc x) := by
  have e : sliceFunctor i.castSucc x ⋙ splitLast k =
      (sliceFunctor i ((initFunctor k).obj x)).prod'
        ((Functor.const SimplexCategory).obj (x (Fin.last k))) := by
    show (sliceFunctor i.castSucc x ⋙ initFunctor k).prod'
      (sliceFunctor i.castSucc x ⋙ Pi.eval _ (Fin.last k)) = _
    rw [sliceFunctor_castSucc_comp_initFunctor, sliceFunctor_castSucc_comp_eval]
  show IsCompleteSegalSpace
    (((sliceFunctor i.castSucc x ⋙ splitLast k).op ⋙ orderedBarSet k P) ⋙ discrete)
  rw [e]
  have hS := orderedBarSet_slice_isStrictSegal P i ((initFunctor k).obj x) (x (Fin.last k))
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).2
    ⟨hS, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨⟨g, ⟨c⟩⟩, -⟩ := (isInvertible_comp_discrete_iff_exists_compStruct _ f).1 hf
    refine ⟨(_ ⋙ orderedBarSet k P).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op f,
      Eq.trans ?_ c.d₂⟩
    refine functor_ext_of_preorder fun s => ?_
    have h1 := congrArg (fun z : ComposableArrows _ _ => z.obj s)
      ((SSet.Edge.id_edge _).symm.trans c.d₁.symm)
    have h2 := barSet_map_δ_two_eq_zero hP i _ (c.simplex.obj s)
      (h1.symm.trans (barSet_map_σ_eq_zero P i _ _))
    exact (barSet_map_σ_eq_zero P i _ _).trans h2.symm
  · rintro ⟨v, rfl⟩
    exact isInvertible_degenerate
      (X := (((sliceFunctor i ((initFunctor k).obj x)).prod'
        ((Functor.const SimplexCategory).obj (x (Fin.last k)))).op ⋙ orderedBarSet k P) ⋙
          discrete) v

end HigherCat
