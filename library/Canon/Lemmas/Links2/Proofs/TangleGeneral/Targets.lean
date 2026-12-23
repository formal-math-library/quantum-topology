import Canon.HigherCat.CategoryWithAdjoints
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.TangleGeneral.Assembly.Proofs.Targets

/-!
# Targets of tangles and higher categories with adjoints

The tangle hypothesis in codimension `k` has as targets Segal spaces that are complete from the
direction `k` on and have adjoints from the dimension `k` on.  For `k = 0` these are the
`(∞, n)`-categories with adjoints.  In general these are the targets that are also complete and have
adjoints below `k`, and a `k`-monoidal higher category is a target exactly when it has adjoints.

## Main statements

* `Published2.Links.TangleGeneral.isTangleTarget_zero_iff`: the targets in codimension zero.
* `Published2.Links.TangleGeneral.isCategoryWithAdjoints_iff`: higher categories with adjoints among
  the targets in any codimension.
* `Published2.Links.TangleGeneral.isTangleTarget_iff_hasAdjoints`: monoidal targets.
-/

open CategoryTheory Simplicial Opposite HigherCat TangleGeneral MonoidalCategory
open CartesianMonoidalCategory

namespace Published2.Links.TangleGeneral

variable {N : ℕ}

/-- The higher categories with adjoints are the targets for tangles of codimension `k` that are also
complete in the first `k` directions and have adjoints below the dimension `k`. -/
theorem isCategoryWithAdjoints_iff (k : ℕ) (C : NUpleSimplicialSpace.{0} N) :
    IsCategoryWithAdjoints C ↔ IsTangleTarget k C ∧ (∀ i : Fin N, (i : ℕ) < k → SatisfiesCSS C i) ∧
      ∀ j, j < k → j < N → AdmitsAdjoints j C := by
  constructor
  · rintro ⟨hC, hA⟩
    refine ⟨isTangleTarget_of_isCompleteNFoldSegal hC hA, fun i _ => hC.2.2 i, fun j _ hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | h
    exacts [AdmitsAdjoints.of_eq_zero_or_lt C (Or.inl rfl), hA j h hj]
  · rintro ⟨hC, hS, hA⟩
    refine ⟨⟨hC.isNFoldSegal, hC.kanComplex, fun i => ?_⟩, fun j _ hj => ?_⟩
    · exact (lt_or_ge (i : ℕ) k).elim (hS i) (hC.satisfiesCSS i)
    · exact (lt_or_ge j k).elim (fun h => hA j h hj) fun h => hC.admitsAdjoints j h hj

/-- **The targets for tangles of codimension zero are the higher categories with adjoints.** -/
theorem isTangleTarget_zero_iff (C : NUpleSimplicialSpace.{0} N) :
    IsTangleTarget 0 C ↔ IsCategoryWithAdjoints C := by
  simp [isCategoryWithAdjoints_iff 0]

/-- Below the number `k` of its monoidal products a `k`-monoidal Segal space has a contractible
space of morphisms, so all of them have adjoints. -/
theorem admitsAdjoints_of_isKMonoidal {X : NUpleSimplicialSpace.{0} N} {k m j : ℕ}
    (h : IsKMonoidal k m X) (hk : k ≤ N) (hj : j < k) : AdmitsAdjoints j X := by
  have hlevel : IsWeakEquivalence (toUnit (((X.cells j) _⦋1⦌) _⦋0⦌)) := by
    have hkN : k - 1 < N := by omega
    refine isWeakEquivalence_toUnit_of_index_retract X (fun a => ?_)
      (h.2 (k - 1) (by omega) ⟨k - 1, hkN⟩ rfl fun _ => ⦋0⦌)
    have hlt : (a : ℕ) < k - 1 → a < (⟨k - 1, hkN⟩ : Fin N) := id
    rw [freezeFunctor_obj_apply]
    show (if (a : ℕ) + 1 < j then (Functor.const (SimplexCategory × SimplexCategory)).obj ⦋1⦌
      else if (a : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
      else if (a : ℕ) = j then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌).obj (⦋1⦌, ⦋0⦌) = _ ∨ _ = _
    by_cases h1 : (a : ℕ) + 1 < j
    · rw [if_pos h1, if_pos (hlt (by omega))]
      exact Or.inl rfl
    by_cases h2 : (a : ℕ) + 1 = j
    · rw [if_neg h1, if_pos h2, if_pos (hlt (by omega))]
      exact Or.inl rfl
    · refine Or.inr ?_
      show (if (a : ℕ) + 1 < j then (Functor.const (SimplexCategory × SimplexCategory)).obj ⦋1⦌
        else if (a : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
        else if (a : ℕ) = j then CategoryTheory.Prod.snd _ _
        else (Functor.const _).obj ⦋0⦌).obj (⦋1⦌, ⦋0⦌) = _
      rw [if_neg h1, if_neg h2]
      split <;> rfl
  have : SSet.KanComplex (((X.cells j) _⦋1⦌) _⦋0⦌) := h.1.2.1 _
  intro f
  obtain ⟨u, hu, hs, ht⟩ := HoArrow.exists_isIso_of_isWeakEquivalence_toUnit hlevel f
    (degenerateSimplex (X.cells j) 1
      ((((X.cells j).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f))
  have key : AdmitsAdjoints.IsAdjointPair (X.cells j) f f :=
    ⟨_, unitCounitCell_degenerateSimplex _,
      ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex _ _ 1 2).symm⟩,
      ⟨u, hu, hs, ht.trans (edgeOf_degenerateSimplex _ _ 2 3).symm⟩⟩
  exact ⟨⟨f, key⟩, ⟨f, key⟩⟩

/-- **A `k`-monoidal higher category is a target for tangles of codimension `k` if and only if it
has adjoints.**  It is given by its delooping, in which the objects are the `k`-morphisms. -/
theorem isTangleTarget_iff_hasAdjoints {k n : ℕ} {X : NUpleSimplicialSpace.{0} (k + n)}
    (h : IsKMonoidal k 0 X) : IsTangleTarget k X ↔ HasAdjoints X := by
  refine ⟨fun hX j hj hjn => ?_, fun hX => ⟨h.1.1, h.1.2.1, fun i hi => ?_, fun j hj hjn => ?_⟩⟩
  · exact (lt_or_ge j k).elim (admitsAdjoints_of_isKMonoidal h (Nat.le_add_right k n))
      fun hkj => hX.admitsAdjoints j hkj hjn
  · exact h.1.2.2.1 i (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    exacts [AdmitsAdjoints.of_eq_zero_or_lt X (Or.inl rfl), hX j h0 hjn]

end Published2.Links.TangleGeneral
