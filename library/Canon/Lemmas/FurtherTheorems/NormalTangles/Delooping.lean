import Canon.HigherCat.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Deloopings of commutative monoids

The `k`-fold delooping of a commutative monoid is `k`-monoidal, it has adjoints because its
morphisms below dimension `k` are identities, and it is complete when sums of elements other than
`0` are not `0`.

## Main results

* `FurtherTheorems.NormalTangles.isKMonoidal_bar`
* `FurtherTheorems.NormalTangles.hasAdjoints_bar`
* `FurtherTheorems.NormalTangles.isCompleteNFoldSegal_bar`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace FurtherTheorems.NormalTangles

variable (k : ℕ) (A : Type u) [AddCommMonoid A]

/-- The `k`-fold delooping of a commutative monoid is `k`-monoidal. -/
theorem isKMonoidal_bar : IsKMonoidal k 0 (bar k A) :=
  ⟨⟨bar_isNFoldSegal A, bar_kanComplex A, fun i hi => absurd i.2 (by omega),
    fun j _ => SatisfiesSC.of_iso fun x => ⟨PUnit, ⟨bar_freeze_iso A j x⟩⟩⟩,
    fun _ _ i _ x => isWeakEquivalence_toUnit_bar A (freezeFunctor_len_self i _ x)⟩

/-- The `k`-fold delooping of a commutative monoid has adjoints: it has one `j`-morphism for each
`j < k`. -/
theorem hasAdjoints_bar : HasAdjoints (bar k A) := by
  intro j hj hjk f
  have hsub : Subsingleton (((((bar k A).cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌) := by
    have e : cellIndexFunctor j k ⋙ Pi.eval _ (⟨j, hjk⟩ : Fin k) = CategoryTheory.Prod.snd _ _ := by
      rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by simp), if_neg (by simp), if_pos (by simp)]
    have h : ((cellIndexFunctor j k).obj (⦋1⦌, ⦋0⦌) ⟨j, hjk⟩).len = 0 :=
      congrArg SimplexCategory.len (Functor.congr_obj e (⦋1⦌, ⦋0⦌))
    exact ⟨fun a b => (barSet.eq_zero_of_len_eq_zero h a).trans
      (barSet.eq_zero_of_len_eq_zero h b).symm⟩
  let x := ((((bar k A).cells j).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f
  have h : AdmitsAdjoints.IsAdjointPair ((bar k A).cells j)
      (degenerateSimplex _ 1 x) (degenerateSimplex _ 1 x) :=
    exists_simplex_edges_degenerateSimplex _ x (unitCounitCell_degenerateSimplex x) 1 2 2 3
  rw [Subsingleton.elim f (degenerateSimplex _ 1 x)]
  exact ⟨⟨_, h⟩, _, h⟩

variable {k A} in
/-- If sums of elements other than `0` are not `0`, the first edge of a triangle with a degenerate
long edge is degenerate. -/
theorem δ_two_apply_eq_zero (h : ∀ a b : A, a + b = 0 → a = 0) {i : Fin k}
    {m : Fin k → SimplexCategory} (t : ((sliceFunctor i m).op ⋙ barSet k A : SSet.{u}) _⦋2⦌)
    (ht : ∀ p q, t.1 (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q) = 0)
    (p q : GridVertex ((sliceFunctor i m).obj ⦋1⦌)) :
    t.1 (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) p)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q) = 0 := by
  by_cases hpq : q i ≤ p i
  · exact t.2.1 _ _ ⟨i, OrderHom.monotone _ hpq⟩
  have hl : ((sliceFunctor i m).obj ⦋1⦌ i).len = 1 := by rw [sliceFunctor_len, if_pos rfl]
  have hlt : (p i : ℕ) < q i := not_le.1 hpq
  have hp : (p i : ℕ) = 0 := by have := (q i).2; omega
  have hq : (q i : ℕ) = 1 := by have := (q i).2; omega
  have val : ∀ (d : Fin 3) (x : GridVertex ((sliceFunctor i m).obj ⦋1⦌)) (j : Fin 2),
      (x i : ℕ) = j → (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ d)) x i : ℕ) =
        ((SimplexCategory.δ (n := 1) d).toOrderHom j : Fin 3) := fun d x j hx => by
    refine (sliceFunctor_map_val_self i m (SimplexCategory.δ (n := 1) d) (x i)
      (hx ▸ j.2)).trans ?_
    exact congrArg (fun y => ((SimplexCategory.δ (n := 1) d).toOrderHom y : ℕ)) (Fin.ext hx)
  have hne : ∀ (d d' : Fin 3) (x : GridVertex ((sliceFunctor i m).obj ⦋1⦌)) (j : Fin k), j ≠ i →
      GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ d)) x j =
        GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ d')) x j := fun d d' x j hj =>
    Fin.ext ((sliceFunctor_map_val_of_ne i m (SimplexCategory.δ (n := 1) d) hj _).trans
      (sliceFunctor_map_val_of_ne i m (SimplexCategory.δ (n := 1) d') hj _).symm)
  have p1 := val 1 p 0 hp
  have p2 := val 2 p 0 hp
  have q1 := val 1 q 1 hq
  have q2 := val 2 q 1 hq
  have e0 : ((SimplexCategory.δ (n := 1) 1).toOrderHom 0 : Fin 3) = 0 := by decide
  have e1 : ((SimplexCategory.δ (n := 1) 2).toOrderHom 0 : Fin 3) = 0 := by decide
  have e2 : ((SimplexCategory.δ (n := 1) 1).toOrderHom 1 : Fin 3) = 2 := by decide
  have e3 : ((SimplexCategory.δ (n := 1) 2).toOrderHom 1 : Fin 3) = 1 := by decide
  rw [e0] at p1
  rw [e1] at p2
  rw [e2] at q1
  rw [e3] at q2
  have hP : GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p =
      GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) p := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · exact Fin.ext (p1.trans p2.symm)
    · exact hne 1 2 p j hj
  have hQ : Function.update
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q) i
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q i) =
      GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · exact Function.update_self _ _ _
    · exact (Function.update_of_ne hj _ _).trans (hne 1 2 q j hj)
  have key := t.2.2 i (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) p)
    (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3))) q)
    (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (2 : Fin 3))) q i)
    (Fin.le_def.2 (by rw [p1, q2]; decide)) (Fin.le_def.2 (by rw [q1, q2]; decide))
  rw [ht, hQ, hP] at key
  exact h _ _ key.symm

/-- The `k`-fold delooping of a commutative monoid is complete if sums of elements other than `0`
are not `0`. -/
theorem isCompleteNFoldSegal_bar (h : ∀ a b : A, a + b = 0 → a = 0) :
    IsCompleteNFoldSegal (bar k A) := by
  refine ⟨bar_isNFoldSegal A, bar_kanComplex A, fun i K => ?_⟩
  generalize zeroAfter i K = m
  let Y : SSet.{u} := (sliceFunctor i m).op ⋙ barSet k A
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible Y).2
    ⟨barSet_slice_isStrictSegal A i m, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨⟨g, ⟨c⟩⟩, -⟩ := (isInvertible_comp_discrete_iff_exists_compStruct Y e).1 he
    refine ⟨barSet.zero A _, Eq.trans ?_ c.d₂⟩
    refine Subtype.ext (funext fun p => funext fun q => ?_)
    exact (barSet_slice_σ_apply i m _ p q).trans (δ_two_apply_eq_zero h c.simplex (fun p q =>
      (congrArg (fun f => f.1 p q) c.d₁).trans (barSet_slice_σ_apply i m _ p q)) p q).symm
  · rintro ⟨v, rfl⟩
    exact isInvertible_degenerate (X := Y ⋙ discrete) v

end FurtherTheorems.NormalTangles
