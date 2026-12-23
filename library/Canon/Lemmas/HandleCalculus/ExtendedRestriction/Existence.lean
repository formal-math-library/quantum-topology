/-
Every once-extended theory has a restriction, unique up to isomorphism.
-/
import Canon.Lemmas.Bordism.Oriented.EndSwap
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Induced.Theory

/-!
# Every once-extended theory has a restriction

A homomorphism out of the bordism bicategory carries the twist of two closed manifolds, which is
their interchange as endomorphisms of the unit, to the interchange of their values.  So a symmetric
functor `Φ` reads it as the symmetry of vector spaces, and the theory induced by the homomorphism
is symmetric.

## Main results

* `HandleCalculus.exists_unique_isRestrictionOf`: existence and uniqueness of the restriction.
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Functor.LaxMonoidal BordismB

universe w v u x

namespace HandleCalculus

variable {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}}

/-- **Every once-extended theory has a restriction**, and any two are isomorphic: a homomorphism
`E` out of the bordism bicategory, whose values on closed manifolds are read as vector spaces by a
symmetric functor `Φ`, restricts to one theory on closed manifolds and their bordisms. -/
theorem exists_unique_isRestrictionOf (E : SymmetricMonoidalHomomorphism (BordismBicat 2) C)
    (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k) [Φ.Monoidal]
    (hΦ : ∀ f g : EndMonoidal C.monoidal.tensorUnit.unit,
      μ Φ f g ≫
          Φ.map (C.monoidal.tensorUnit.endSwap C.monoidal.twoUnitors.unitorsIso f g).hom =
        (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f) :
    ∃ Z : TQFT 3 (ModuleCat.{x} k), IsRestrictionOf Z E Φ ∧
      ∀ Z' : TQFT 3 (ModuleCat.{x} k), IsRestrictionOf Z' E Φ → Nonempty (Z ≅ Z') := by
  obtain ⟨Z, hZ⟩ := exists_isRestrictionOf E Φ fun {f g} η hη => by
    have e : μ (OnceExtendedTFT.restriction E) f g ≫ (OnceExtendedTFT.restriction E).map η =
        (C.monoidal.tensorUnit.endSwap C.monoidal.twoUnitors.unitorsIso _ _).hom ≫
          μ (OnceExtendedTFT.restriction E) g f :=
      (congrArg (fun t => μ (OnceExtendedTFT.restriction E) f g ≫
        (OnceExtendedTFT.restriction E).map t)
          (hη.eq_endSwap (Oriented.CobBicat.emptyComparison 2))).trans
        (HigherFusion.UnitBraiding.map_endSwap E.toMonoidalHomomorphism
          C.monoidal.twoUnitors.unitorsIso f g)
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← Φ.map_comp]
    rw [e, Φ.map_comp, reassoc_of% hΦ]
    rfl
  exact ⟨Z, hZ, fun Z' h => nonempty_iso_of_isRestrictionOf hZ h⟩

end HandleCalculus
