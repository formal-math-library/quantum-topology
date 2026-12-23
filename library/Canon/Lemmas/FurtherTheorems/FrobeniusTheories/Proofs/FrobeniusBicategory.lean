/-
The bicategory of separable symmetric Frobenius algebras and the Calabi–Yau objects of the Morita
bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauBicategory
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.ContextIso
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.ElementCompatible
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Proofs.FrobeniusObject

/-!
# Separable symmetric Frobenius algebras are Calabi–Yau objects

The separable symmetric Frobenius algebras, the compatible Morita contexts between them and the
isomorphisms of these form a bicategory that is equivalent to the bigroupoid of Calabi–Yau objects
of the Morita bicategory.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.toCalabiYau`: the homomorphism from the one bicategory to the
  other.

## Main statements

* `FurtherTheorems.FrobeniusTheories.isBiequivalence_toCalabiYau`
-/

universe u

open CategoryTheory Bicategory SymMonBicat Morita Morita.Alg2

noncomputable section

namespace FurtherTheorems.FrobeniusTheories

/-- An invertible 2-cell between the underlying 1-cells of two 1-cells of Calabi–Yau objects is an
invertible 2-cell between them. -/
def calabiYauIso {C : SymMonBicat} {P Q : C.CalabiYauObject} {f g : P ⟶ Q} (η : f.1 ≅ g.1) :
    f ≅ g where
  hom := η
  inv := η.symm
  hom_inv_id := Iso.ext η.hom_inv_id
  inv_hom_id := Iso.ext η.inv_hom_id

variable {k : Type u} [CommRing k]

/-- The 1-cell of Calabi–Yau objects of a Morita context that is compatible with their forms. -/
def cellOfContext {P Q : (symMonBicat k).CalabiYauObject} (c : Context (alg P) (alg Q))
    (h : c.IsCompatible (form P) (form Q)) : P ⟶ Q :=
  ⟨c.N, (isEquivalence_iff_exists_equivalence c.N).1 ⟨c.M, ⟨c.counit.symm⟩, ⟨c.unit.symm⟩⟩,
    isCompatible_of_form c h⟩

/-- A 1-morphism of `Frob` is compatible with the forms of the two Calabi–Yau objects. -/
theorem isCompatible_calabiYauObject {X Y : Frob k} (F : X ⟶ Y) :
    F.f.IsCompatible (form (calabiYauObject X)) (form (calabiYauObject Y)) := by
  rw [form_calabiYauObject, form_calabiYauObject]
  exact F.compatible.form

/-- The homomorphism from separable symmetric Frobenius algebras to Calabi–Yau objects of the Morita
bicategory. -/
def toCalabiYau : Frob k ⥤ᵖ (symMonBicat k).CalabiYauObject where
  obj := calabiYauObject
  map F := cellOfContext F.f (isCompatible_calabiYauObject F)
  map₂ a := secondIso a
  mapId X := calabiYauIso (Iso.refl (𝟙 X.A))
  mapComp F G := calabiYauIso (Iso.refl (F.f.N ≫ G.f.N))
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := Iso.ext (hom₂_ext₂ fun _ _ => rfl)
  map₂_whisker_right _ _ := Iso.ext (hom₂_ext₂ fun _ _ => rfl)
  map₂_associator _ _ _ := Iso.ext (hom₂_ext₃ fun _ _ _ => rfl)
  map₂_left_unitor _ := Iso.ext (hom₂_ext₂ fun _ _ => rfl)
  map₂_right_unitor _ := Iso.ext (hom₂_ext₂ fun _ _ => rfl)

/-- Calabi–Yau objects are equivalent if a Morita context between their algebras is compatible with
their forms. -/
theorem nonempty_equivalence {P Q : (symMonBicat k).CalabiYauObject} (c : Context (alg P) (alg Q))
    (h : c.IsCompatible (form P) (form Q)) : Nonempty (P ≌ Q) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := cellOfContext c h)
    (g := cellOfContext c.symm (h.symm (form_mul_comm P)))
    (calabiYauIso c.counit.symm) (calabiYauIso c.unit.symm)⟩

/-- The homomorphism to Calabi–Yau objects is an equivalence on the categories of 1-morphisms. -/
theorem isEquivalence_mapFunctor (X Y : Frob k) :
    ((toCalabiYau (k := k)).mapFunctor X Y).IsEquivalence where
  faithful := ⟨fun h => secondIso_injective h⟩
  full := ⟨fun η => exists_secondIso_eq η⟩
  essSurj := ⟨fun f => by
    obtain ⟨f, ⟨e, rfl⟩, hf⟩ := f
    have h := isCompatible_form (P := calabiYauObject X) (Q := calabiYauObject Y)
      (equivalenceContext (A := X.A) (B := Y.A) e) hf
    rw [form_calabiYauObject, form_calabiYauObject] at h
    exact ⟨homOfContext _ (isFrobeniusCompatible_of_isCompatible X.frobenius Y.frobenius h),
      ⟨calabiYauIso (Iso.refl e.hom)⟩⟩⟩

/-- Separable symmetric Frobenius algebras are the Calabi–Yau objects of the Morita bicategory. -/
theorem isBiequivalence_toCalabiYau : (toCalabiYau (k := k)).IsBiequivalence := by
  refine ⟨fun P => ?_, isEquivalence_mapFunctor⟩
  obtain ⟨e, he⟩ := exists_isSymmetricFrobeniusTriple P
  let X : Frob k := ⟨alg P, e, form P,
    isSeparableAlgebra_of_isFullyDualizableObject P.fullyDualizable, he⟩
  refine ⟨X, nonempty_equivalence (P := calabiYauObject X) (Context.refl (alg P)) ?_⟩
  rw [form_calabiYauObject]
  exact Context.isCompatible_refl (form_mul_comm P)

end FurtherTheorems.FrobeniusTheories
