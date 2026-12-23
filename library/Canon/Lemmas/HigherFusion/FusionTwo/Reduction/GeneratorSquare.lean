/-
A pseudofunctor conjugate to an equivalence on the endomorphisms of an object.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Conjugation by an equivalence on endomorphisms

When natural squares over an equivalence `ι : I ⟶ G R` compare a functor `F` with `G` on the
endomorphisms of `R`, the latter is linear, respectively an equivalence, if `F` is.

## Main results

* `HigherFusion.Reduction.mapFunctor_isEquivalence_of_square`,
  `HigherFusion.Reduction.mapFunctor_linear_of_square`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D] {R : M}
  {I : D} {F : EndMonoidal R ⥤ EndMonoidal I} {G : M ⥤ᵖ D} {ι : I ⟶ G.obj R}
  (hι : IsEquivalence ι) (σ : ∀ c : R ⟶ R, F.obj c ≫ ι ≅ ι ≫ G.map c)
  (hσ : ∀ {c d : R ⟶ R} (η : c ⟶ d), F.map η ▷ ι ≫ (σ d).hom = (σ c).hom ≫ ι ◁ G.map₂ η)

include hι σ hσ

/-- The value on endomorphisms of a pseudofunctor conjugate to an equivalence is one. -/
theorem mapFunctor_isEquivalence_of_square [F.IsEquivalence] :
    (G.mapFunctor R R).IsEquivalence := by
  obtain ⟨ι', ⟨u⟩, ⟨v⟩⟩ := hι
  let P := precompEquivalenceOfIso u v (G.obj R)
  let Q := postcompEquivalenceOfIso u v I
  let F' : (R ⟶ R) ⥤ (I ⟶ I) :=
    { obj := fun c => F.obj c
      map := fun η => F.map η
      map_id := fun c => F.map_id c
      map_comp := fun η θ => F.map_comp η θ }
  have : F'.IsEquivalence :=
    { faithful := ⟨fun h => F.map_injective h⟩
      full := ⟨fun η => F.map_surjective η⟩
      essSurj := ⟨fun Y => ⟨F.objPreimage Y, ⟨F.objObjPreimageIso Y⟩⟩⟩ }
  let e : F' ⋙ Q.functor ≅ G.mapFunctor R R ⋙ P.functor :=
    NatIso.ofComponents (fun c => σ c) fun η => hσ η
  have : (G.mapFunctor R R ⋙ P.functor).IsEquivalence := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_right _ P.functor

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- The value on endomorphisms of a pseudofunctor conjugate to a linear functor is linear. -/
theorem mapFunctor_linear_of_square
    (hadd : ∀ {c d : R ⟶ R} (η θ : c ⟶ d), F.map (η + θ) = F.map η + F.map θ)
    (hsmul : ∀ {c d : R ⟶ R} (t : k) (η : c ⟶ d), F.map (t • η) = t • F.map η) :
    (G.mapFunctor R R).Additive ∧ Functor.Linear k (G.mapFunctor R R) := by
  obtain ⟨ι', ⟨u⟩, ⟨v⟩⟩ := hι
  have cancel {c d : R ⟶ R} {x y : G.map c ⟶ G.map d}
      (h : (σ c).hom ≫ ι ◁ x = (σ c).hom ≫ ι ◁ y) : x = y :=
    eq_of_whiskerLeft v ((cancel_epi (σ c).hom).1 h)
  refine ⟨⟨fun {c d η θ} => cancel ?_⟩, ⟨fun {c d} η t => cancel ?_⟩⟩
  · change (σ c).hom ≫ ι ◁ G.map₂ (η + θ) = (σ c).hom ≫ ι ◁ (G.map₂ η + G.map₂ θ)
    rw [LocallyLinear.whiskerLeft_add k, Preadditive.comp_add, ← hσ, ← hσ, ← hσ, hadd,
      LocallyLinear.add_whiskerRight k, Preadditive.add_comp]
  · change (σ c).hom ≫ ι ◁ G.map₂ (t • η) = (σ c).hom ≫ ι ◁ (t • G.map₂ η)
    rw [LocallyLinear.whiskerLeft_smul, Linear.comp_smul, ← hσ, ← hσ, hsmul,
      LocallyLinear.smul_whiskerRight, Linear.smul_comp]

end HigherFusion.Reduction
