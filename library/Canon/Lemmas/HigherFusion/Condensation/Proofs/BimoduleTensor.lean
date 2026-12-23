import Canon.Lemmas.HigherFusion.Condensation.Proofs.BimoduleStrings
import Canon.Lemmas.HigherFusion.Condensation.Proofs.TensorProduct

/-!
# Composition of condensation bimodules

In the higher category `monadsAndBimodules C` of condensation monads and bimodules in `C` the
composite of two bimodules is their tensor product. A string of bimodules in `C` is a homotopy
coherent functor out of the walking string, that is, a strict one into the cobar construction of
`C`, which is equivalent to `C`. Every two composable bimodules are the short edges of such a
string, by `exists_string`.

## Main results

* `HigherFusion.Condensation.composite_isTensorProduct`: composition is the tensor product.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n m : ℕ} {C : InftyNCat.{u} (n + 1)}

/-- The object of the condensation monad at the place `i` of a string of bimodules in `C`. -/
noncomputable def stringObject
    (s : ((monadsAndBimodules C.space).obj (op (firstIndex n ⦋m⦌))) _⦋0⦌) (i : Fin (m + 1)) :
    (fibrantObj C).space.Obj :=
  objMap (toStrict s) (stringsObj _ ⟨i⟩)

/-- The bimodule on the edge `α` of a string of bimodules in `C`, as a strict functor. -/
noncomputable def stringBimodule
    (s : ((monadsAndBimodules C.space).obj (op (firstIndex n ⦋m⦌))) _⦋0⦌) (α : ⦋1⦌ ⟶ ⦋m⦌) :
    walkingBimodules.{u} n ⟶ (fibrantObj C).space :=
  toStrict (((monadsAndBimodules C.space).map (firstHom n α).op).app (op ⦋0⦌) s)

/-- The edges of a string are those of its strict functor. -/
theorem map_comp_toStrict (s : ((monadsAndBimodules C.space).obj (op (firstIndex n ⦋m⦌))) _⦋0⦌)
    (α : ⦋1⦌ ⟶ ⦋m⦌) :
    (walkingBimoduleStrings n).map (firstHom n α) ≫ toStrict s = stringBimodule s α :=
  (toStrict_precomp _ s).symm

/-- The bimodule on an edge of a string goes from the first object of the edge to the second. -/
theorem objMap_stringBimodule
    (s : ((monadsAndBimodules C.space).obj (op (firstIndex n ⦋m⦌))) _⦋0⦌) (α : ⦋1⦌ ⟶ ⦋m⦌)
    (v : Fin 2) {i : Fin (m + 1)} (hi : α.toOrderHom v = i) :
    objMap (stringBimodule s α) (stringsObj (firstIndex n ⦋1⦌) ⟨v⟩) = stringObject s i := by
  rw [← map_comp_toStrict]
  exact congrArg (objMap (toStrict s)) (objMap_stringsObj α v hi)

/-- The arrow that underlies the bimodule on an edge of a string. -/
noncomputable def stringArrow
    (s : ((monadsAndBimodules C.space).obj (op (firstIndex n ⦋m⦌))) _⦋0⦌) (α : ⦋1⦌ ⟶ ⦋m⦌)
    {i j : Fin (m + 1)} (hi : α.toOrderHom 0 = i) (hj : α.toOrderHom 1 = j) :
    ArrowClass (fibrantObj C).space (stringObject s i) (stringObject s j) :=
  arrowMap (stringBimodule s α) (objMap_stringBimodule s α 0 hi) (objMap_stringBimodule s α 1 hj)
    (bimoduleArrow n)

/-- **Composition of condensation bimodules is their tensor product.** Let `s` be a string of two
composable bimodules in a locally condensation complete category `C`; its long edge is their
composite.

There is exactly one condensation monad `ε` as in `IsTensorMonad`. It is a monad on the composite of
the arrows that underlie the two bimodules, and its condensates are the arrows equivalent to the one
that underlies the composite bimodule. In every locally condensation complete category under `C`
where the two bimodules come from condensations onto objects `Y_i` and arrows `ν` between these, the
composite bimodule is the one that the composite `ν₁₂ ν₀₁` gives. -/
theorem composite_isTensorProduct (C : InftyNCat.{u} (n + 1))
    (hC : IsLocallyCondensationComplete C.space)
    (s : ((monadsAndBimodules C.space).obj (op (firstIndex n ⦋2⦌))) _⦋0⦌) :
    (∃ ε : SSet.π₀ (coherentNat (walkingCondensationMonad.{u} n)
        ((fibrantObj C).space.homSpace (stringObject s 0) (stringObject s 2))),
      (∀ ε', IsTensorMonad (stringBimodule s (SimplexCategory.δ (2 : Fin 3)))
          (stringBimodule s (SimplexCategory.δ (0 : Fin 3))) (objMap_stringBimodule s _ 0 rfl)
          (objMap_stringBimodule s _ 1 rfl) ε' ↔ ε' = ε) ∧
        SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (walkingMonadObj n)) ε =
          arrowComp (fibrantObj C).property.1
            (stringArrow s (SimplexCategory.δ (2 : Fin 3)) (rfl : _ = (0 : Fin 3))
              (rfl : _ = (1 : Fin 3)))
            (stringArrow s (SimplexCategory.δ (0 : Fin 3)) (rfl : _ = (1 : Fin 3))
              (rfl : _ = (2 : Fin 3))) ∧
        ∀ t, IsCondensateOf ε t ↔
          t = stringArrow s (SimplexCategory.δ (1 : Fin 3)) (rfl : _ = (0 : Fin 3))
            (rfl : _ = (2 : Fin 3))) ∧
    ∀ (K : NUpleSimplicialSpace.{u} (n + 1)), IsCompleteNFoldSegal K →
      IsLocallyCondensationComplete K → ∀ (j : (fibrantObj C).space ⟶ K)
      (G : (walkingChains.{u} n).obj (firstIndex n ⦋2⦌) ⟶ K),
        (∀ i : Fin 3, i ≠ 1 →
          chainBimodule G (SimplexCategory.δ i) = stringBimodule s (SimplexCategory.δ i) ≫ j) →
        SSet.π₀.mk (coherentNat.ofNatTrans (chainBimodule G (SimplexCategory.δ (1 : Fin 3)))) =
          SSet.π₀.mk (coherentNat.ofNatTrans (stringBimodule s (SimplexCategory.δ 1) ≫ j)) :=
  ⟨exists_isTensorMonad (fibrantObj C).property
    ((isLocallyCondensationComplete_iff_of_levelwise (toFibrant C).hom C.property
      (fibrantObj C).property fun K => toFibrant_mem C K.unop).1 hC) (toStrict s)
    (map_comp_toStrict s _) (map_comp_toStrict s _) (map_comp_toStrict s _) _ _ _ _ _ _,
    fun _ hK lK j G e => π₀_mk_chainBimodule_eq hK lK j (toStrict s) (map_comp_toStrict s _)
      (map_comp_toStrict s _) (map_comp_toStrict s _) G (e 2 (by decide)) (e 0 (by decide))⟩

end HigherFusion.Condensation
