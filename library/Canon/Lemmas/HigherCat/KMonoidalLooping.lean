import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.LoopingHybrid

/-!
# The Segal space that a k-monoidal one loops to

A k-monoidal m-hybrid Segal space `X` is given by its k-fold delooping.  The Segal space with the
monoidal structure is its k-fold looping (Calaque and Scheimbauer, Definitions 3.17 and 3.25).  It
is m-hybrid.  Below dimension `k` the cells of `X` form contractible spaces, so the levels of the
looping are the levels of `X` with `k` ones in front.

## Main results

* `HigherCat.IsKMonoidal.isHybrid_iteratedLooping`: the k-fold looping of a k-monoidal Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- **The underlying Segal space.**  If `X` is k-monoidal m-hybrid, its k-fold looping at any object
is an m-hybrid Segal space, and the map from the level `K` of the looping to the level
`X_{1, …, 1, K}` with `k` ones is a weak homotopy equivalence for every `K`. -/
theorem IsKMonoidal.isHybrid_iteratedLooping {n k m : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
    (h : IsKMonoidal k m X) (x : X.Obj) :
    IsHybrid m (iteratedLooping k X x) ∧
      ∀ K, IsWeakEquivalence (iteratedLooping.toCell k X x K) := by
  refine ⟨by simpa using h.1.iteratedLooping k x, fun K => isWeakEquivalence_toCell k X x
    (fun M => h.1.2.1 M.unop) (fun L i hi h₀ h₁ => ?_) K⟩
  have hp : IsWeakEquivalence (toUnit (X.obj (op ((freezeFunctor i L).obj (zeroIndex _))))) := by
    refine isWeakEquivalence_toUnit_of_index_retract X (fun a => ?_)
      (h.2 (k - 1) (by omega) ⟨k - 1, by omega⟩ rfl (zeroIndex _))
    simp only [freezeFunctor_obj_apply, Fin.lt_def]
    by_cases ha : (a : ℕ) < i
    · exact .inl (by rw [if_pos ha, if_pos (by omega), h₁ a ha])
    · exact .inr (by rw [if_neg ha]; split <;> rfl)
  have e : (freezeFunctor i L).obj L = L := by
    funext a
    rw [freezeFunctor_obj_apply]
    split_ifs with _ ha
    exacts [rfl, (ha ▸ h₀).symm, rfl]
  exact e ▸ (isWeakEquivalence_toUnit_iff (h.1.1.2 i L L)).1 hp

end HigherCat
