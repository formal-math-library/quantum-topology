import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.SuspensionSegal

/-!
# The suspension of a Kan complex is complete

The suspension of a Kan complex has two objects `0` and `1` and no arrow from `1` to `0`. So an
arrow that is invertible up to homotopy goes from an object to itself, hence is an identity, and
the suspension is complete: it is the `(∞, 1)`-category with two objects whose arrows from `0` to
`1` form the Kan complex.

## Main results

* `HigherCat.NUpleSimplicialSpace.isCompleteSegalSpace_suspension_curry_comp_evaluation`: the
  levels `(m, k)` of a suspension, for a fixed `k`, form a complete Segal space.
* `HigherCat.NUpleSimplicialSpace.isCompleteNFoldSegal_suspension`: the suspension of a Kan
  complex is a complete 1-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

/-- A constant map to `⦋1⦌` is the constant map at its value. -/
theorem IsConstantMap.const_eq {a : SimplexCategory} {c : a ⟶ ⦋1⦌} (h : IsConstantMap c) :
    SimplexCategory.const a ⦋1⦌ (c.toOrderHom 0) = c :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    le_antisymm (c.toOrderHom.monotone (Fin.zero_le i))
      (h.symm ▸ c.toOrderHom.monotone (Fin.le_last i))))

variable {n : ℕ} (Z : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ)

/-- An invertible arrow of a suspension goes from an object to itself: there is no arrow from the
object `1` to the object `0`. -/
theorem isConstantMap_of_isInvertible_suspension
    (e : (((suspension.obj Z).curry ⋙ (evaluation _ _).obj k) _⦋1⦌) _⦋0⦌)
    (he : IsInvertible ((suspension.obj Z).curry ⋙ (evaluation _ _).obj k) e) :
    IsConstantMap e.1.1.down := by
  obtain ⟨⟨g, -⟩, -⟩ := he
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective g
  obtain ⟨e', hs, ht, rfl⟩ := mapSpace.exists_eq_point
    ((suspension.obj Z).curry ⋙ (evaluation _ _).obj k) (hasConstantPaths_suspension_zero Z k) p
  have hs' : e'.1.1.down.toOrderHom (0 : Fin 2) = e.1.1.down.toOrderHom (1 : Fin 2) :=
    congrArg (fun x => x.1.1.down.toOrderHom 0) hs
  have ht' : e'.1.1.down.toOrderHom (1 : Fin 2) = e.1.1.down.toOrderHom (0 : Fin 2) :=
    congrArg (fun x => x.1.1.down.toOrderHom 0) ht
  exact le_antisymm (e.1.1.down.toOrderHom.monotone (Fin.zero_le _))
    (hs' ▸ ht' ▸ e'.1.1.down.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))

/-- The levels `(m, k)` of the suspension of `Z`, for a fixed multi-index `k`, form a complete
Segal space when the level `k` of `Z` is a Kan complex: the invertible arrows are the
identities. -/
theorem isCompleteSegalSpace_suspension_curry_comp_evaluation [SSet.KanComplex (Z.obj k)] :
    IsCompleteSegalSpace ((suspension.obj Z).curry ⋙ (evaluation _ _).obj k) := by
  refine ⟨isSegalSpace_suspension_curry_comp_evaluation Z k, ?_⟩
  have : ∀ j, IsIso ((toInvSpace ((suspension.obj Z).curry ⋙ (evaluation _ _).obj k)).app j) := by
    intro j
    refine (isIso_iff_bijective _).2 ⟨fun p q h => ?_, fun s => ?_⟩
    · have e := congrArg (fun x => x.1.1.1.down.toOrderHom 0) h
      exact SuspensionSimplex.ext_of_isConstantMap ((SimplexCategory.eq_const_of_zero _).trans
        ((congrArg (SimplexCategory.const ⦋0⦌ ⦋1⦌) e).trans
          (SimplexCategory.eq_const_of_zero _).symm)) rfl
    · have hs : IsConstantMap s.1.1.1.down :=
        isConstantMap_of_isInvertible_suspension Z k _ (s.2 0)
      refine ⟨(((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app j s.1,
        Subtype.ext (SuspensionSimplex.ext_of_isConstantMap ?_ rfl)⟩
      exact (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)).trans hs.const_eq
  have := NatIso.isIso_of_isIso_app
    (toInvSpace ((suspension.obj Z).curry ⋙ (evaluation _ _).obj k))
  exact isWeakEquivalence_of_isIso _

/-- The suspension of a Kan complex, the simplicial space with two objects `0` and `1` whose
arrows from `0` to `1` form the Kan complex, is a complete 1-fold Segal space. -/
theorem isCompleteNFoldSegal_suspension (Z : NUpleSimplicialSpace.{u} 0)
    [SSet.KanComplex (Z.obj (op (zeroIndex 0)))] : IsCompleteNFoldSegal (suspension.obj Z) := by
  have h := isCompleteSegalSpace_suspension_curry_comp_evaluation Z (op (zeroIndex 0))
  rw [curry_comp_evaluation (suspension.obj Z) (zeroIndex 0) ⦋0⦌] at h
  exact ((isCompleteNFoldSegal_ofSimplicial_iff _).2 h).of_iso (ofSimplicialSliceIso _ _)

end NUpleSimplicialSpace

end HigherCat
