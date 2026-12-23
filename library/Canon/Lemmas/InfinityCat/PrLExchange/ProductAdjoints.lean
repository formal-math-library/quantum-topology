/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.PiAdjunction
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Right adjoints by components

In a family of infinity-categories let two members be products of other ones, and let an edge of the
base have components.  Then its functor is the product of those of the components, and it has a
right adjoint if they do.

## Main results

* `InfinityCat.areNaturallyEquivalent_component`
* `InfinityCat.exists_rightAdjoint_of_components`
-/

universe u

open CategoryTheory SSet Simplicial Limits

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- The member of a family at a vertex of the base. -/
abbrev memberQCat {X S : SSet.{u}} (q : X ⟶ S) [InnerFibration q] (s : S _⦋0⦌) : SSet.QCat.{u} :=
  ⟨(fibre q s : SSet.{u}), quasicategory_fibre q s⟩

variable {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} [InnerFibration q]
  (hq : IsCoCartesianFibration q) {K : Type} {x x' : S _⦋0⦌} {y y' : K → S _⦋0⦌} {d : Edge x x'}
  {e : ∀ j, Edge x (y j)} {e' : ∀ j, Edge x' (y' j)} {c : ∀ j, Edge (y j) (y' j)}
  {k : ∀ j, Edge x (y' j)} (s : ∀ j, Edge.CompStruct (e j) (c j) (k j))
  (s' : ∀ j, Edge.CompStruct d (e' j) (k j))
  {R : ∀ j, memberQCat q x ⟶ memberQCat q (y j)} (hR : ∀ j, IsAssociatedFunctor q (e j) (R j).hom)
  {R' : ∀ j, memberQCat q x' ⟶ memberQCat q (y' j)}
  (hR' : ∀ j, IsAssociatedFunctor q (e' j) (R' j).hom)
  {D : memberQCat q x ⟶ memberQCat q x'} (hD : IsAssociatedFunctor q d D.hom)
  {F : ∀ j, memberQCat q (y j) ⟶ memberQCat q (y' j)}
  (hF : ∀ j, IsAssociatedFunctor q (c j) (F j).hom)
include hq s s' hR hR' hD hF

/-- **The functor of an edge is given by those of its components.** -/
theorem areNaturallyEquivalent_component (j : K) :
    AreNaturallyEquivalent (D.hom ≫ (R' j).hom) ((R j).hom ≫ (F j).hom) := by
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (k j)
  exact (IsAssociatedFunctor.areNaturallyEquivalent_triangle hq (s' j).simplex (s' j).d₂ (s' j).d₀
    (s' j).d₁ hD (hR' j) hT).trans (IsAssociatedFunctor.areNaturallyEquivalent_triangle hq
      (s j).simplex (s j).d₂ (s j).d₀ (s j).d₁ (hR j) (hF j) hT).symm

/-- **A functor between products has a right adjoint if its components do**, and the components of
the right adjoint are theirs. -/
theorem exists_rightAdjoint_of_components (hx : IsEquivalence (Pi.lift fun j => (R j).hom))
    (hx' : IsEquivalence (Pi.lift fun j => (R' j).hom))
    {G : ∀ j, memberQCat q (y' j) ⟶ memberQCat q (y j)}
    (adj : ∀ j, Bicategory.Adjunction (F j) (G j)) :
    ∃ T : memberQCat q x' ⟶ memberQCat q x, Nonempty (Bicategory.Adjunction D T) ∧
      ∀ j, AreNaturallyEquivalent (T.hom ≫ (R j).hom) ((R' j).hom ≫ (G j).hom) := by
  obtain ⟨a⟩ := Adjunction.nonempty_pi fun j =>
    ((Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj j⟩).some
  have h : AreNaturallyEquivalent (D.hom ≫ Pi.lift fun j => (R' j).hom)
      ((Pi.lift fun j => (R j).hom) ≫ Limits.Pi.map fun j => (F j).hom) := by
    have e₁ : (D.hom ≫ Pi.lift fun j => (R' j).hom) = Pi.lift fun j => D.hom ≫ (R' j).hom :=
      Pi.hom_ext _ _ fun j => by simp
    have e₂ : ((Pi.lift fun j => (R j).hom) ≫ Limits.Pi.map fun j => (F j).hom) =
        Pi.lift fun j => (R j).hom ≫ (F j).hom := Pi.hom_ext _ _ fun j => by simp
    rw [e₁, e₂]
    exact .pi_lift (areNaturallyEquivalent_component hq s s' hR hR' hD hF)
  obtain ⟨T, hT, hT'⟩ := exists_rightAdjoint_square D a
    (ΦC := ObjectProperty.homMk (Pi.lift fun j => (R j).hom))
    (ΦD := ObjectProperty.homMk (Pi.lift fun j => (R' j).hom)) hx hx' h
  refine ⟨T, (Adjunction.nonempty_iff_bicategory _ _).1 hT, fun j => ?_⟩
  have := hT'.comp_right (Pi.π (fun j => (memberQCat q (y j)).obj) j)
  simpa using this

end InfinityCat

end
