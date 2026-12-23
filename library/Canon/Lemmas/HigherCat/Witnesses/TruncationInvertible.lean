import Canon.HigherCat.Truncation.Sanity

/-!
# Truncation keeps the invertible morphisms

The truncation of an `(n + 1)`-uple Segal space `X` presents the higher category obtained from `X`
by discarding the morphisms of the last direction which are not invertible exactly when `X` is
complete in that direction.

## Main result

* `HigherCat.NUpleSimplicialSpace.satisfiesCSS_last_iff_exists_comp_ι_eq`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- When all indices but the last are fixed, the map from the extended truncation is, up to an
isomorphism of its source, the degeneracy map from the zeroth to the first space. -/
theorem exists_iso_truncation_ι (X : NUpleSimplicialSpace.{u} (n + 1))
    (k : Fin (n + 1) → SimplexCategory) :
    ∃ e : (X.slice (Fin.last n) k) _⦋0⦌ ≅ ((extensionFunctor n).obj ((truncation n 1).obj X)).obj
        (op ((sliceFunctor (Fin.last n) k).obj ⦋1⦌)),
      e.hom ≫ ((truncation.ι n).app X).app (op ((sliceFunctor (Fin.last n) k).obj ⦋1⦌)) =
        (X.slice (Fin.last n) k).σ 0 := by
  have key : ∀ {a b : Fin (n + 1) → SimplexCategory} (s : a ⟶ b), IsIso ((initFunctor n).map s) →
      IsIso ((collapseLast n).app b) →
      ∃ e : X.obj (op b) ≅ ((extensionFunctor n).obj ((truncation n 1).obj X)).obj (op a),
        e.hom ≫ ((truncation.ι n).app X).app (op a) = X.map s.op := fun {a b} s _ h => by
    refine ⟨(X.mapIso (@asIso _ _ _ _ _ h).op).symm ≪≫
      X.mapIso ((appendZeroFunctor n 1).mapIso (asIso ((initFunctor n).map s))).op,
      (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)⟩
    refine (X.map_comp _ _).symm.trans (Eq.trans ?_ (X.map_comp _ _))
    exact congrArg (fun f => X.map f.op) ((collapseLast n).naturality s).symm
  refine key ((sliceFunctor (Fin.last n) k).map (SimplexCategory.σ (0 : Fin 1)))
    ((isIso_pi_iff _).2 fun j => ?_) (isIso_collapseLast_app _ (by simp [sliceFunctor]))
  have h : ∀ F : SimplexCategory ⥤ SimplexCategory, F = (Functor.const _).obj (k j.castSucc) →
      IsIso (F.map (SimplexCategory.σ (0 : Fin 1))) := by
    rintro _ rfl
    exact inferInstanceAs (IsIso (𝟙 _))
  exact h _ (if_neg (Fin.castSucc_lt_last j).ne)

/-- **The truncation discards the morphisms which are not invertible**: an `(n + 1)`-uple Segal
space is complete in the last direction exactly when, for all values of the other indices, the map
from its truncation is a weak equivalence onto the space of invertible arrows. -/
theorem satisfiesCSS_last_iff_exists_comp_ι_eq (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : IsNUpleSegal X) :
    SatisfiesCSS X (Fin.last n) ↔ ∀ k : Fin (n + 1) → SimplexCategory,
      ∃ φ : ((extensionFunctor n).obj ((truncation n 1).obj X)).obj
          (op ((sliceFunctor (Fin.last n) k).obj ⦋1⦌)) ⟶ (invSpace (X.slice (Fin.last n) k)),
        φ ≫ (invSpace (X.slice (Fin.last n) k)).ι =
          ((truncation.ι n).app X).app (op ((sliceFunctor (Fin.last n) k).obj ⦋1⦌)) ∧
        IsWeakEquivalence φ := by
  refine forall_congr' fun k => ?_
  have hk : zeroAfter (Fin.last n) k = k := funext fun j => if_neg (Fin.le_last j).not_gt
  rw [hk, isCompleteSegalSpace_iff_exists]
  obtain ⟨e, he⟩ := exists_iso_truncation_ι X k
  exact ⟨fun ⟨_, φ, hφ, hw⟩ => ⟨e.inv ≫ φ, (Category.assoc _ _ _).trans
      ((congrArg _ (hφ.trans he.symm)).trans (e.inv_hom_id_assoc _)),
      (isWeakEquivalence_of_isIso _).comp hw⟩,
    fun ⟨φ, hφ, hw⟩ => ⟨hX _ _, e.hom ≫ φ, (Category.assoc _ _ _).trans
      ((congrArg _ hφ).trans he), (isWeakEquivalence_of_isIso _).comp hw⟩⟩

end HigherCat.NUpleSimplicialSpace
