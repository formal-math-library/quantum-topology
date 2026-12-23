import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.SeamArc

/-!
# The labels that a mapping class carries

Isotopic homeomorphisms of extended surfaces agree on the boundary circles. So all the
homeomorphisms in the mapping class of a morphism of labelled surfaces preserve the labels, and not
just one of them.

## Main results

* `FurtherNotions.preservesLabels_of_mappingClass_eq`: every representative preserves the labels.
* `FurtherNotions.exists_hom_refl_iff`: the class of the identity is a morphism between two labellings
  of a surface only if they are equal.
-/

open ExtendedSurface

namespace FurtherNotions

variable {L : Type} [ModularFunctor.LabelSet L]

/-- Every homeomorphism in the mapping class of a morphism of labelled surfaces sends each boundary
circle to one with the same label. -/
theorem preservesLabels_of_mappingClass_eq {Y₁ Y₂ : LabeledExtendedSurface L}
    [Finite Y₂.toExtendedSurface.boundaryIndex] (g : Y₁.Hom Y₂)
    {f : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface}
    (hf : g.toExtendedMorphism.mappingClass = Quot.mk _ f) :
    f.PreservesLabels Y₁.label Y₂.label := by
  have key : ∀ {a b : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface},
      Relation.EqvGen Isotopic a b → ∀ i t, a.toHomeomorph (Y₁.toExtendedSurface.param i t) =
        b.toHomeomorph (Y₁.toExtendedSurface.param i t) := by
    intro a b h
    induction h with
    | rel _ _ h => exact ComplementaryLemmas.eq_of_isotopic_param h
    | refl => exact fun _ _ => rfl
    | symm _ _ _ h => exact fun i t => (h i t).symm
    | trans _ _ _ _ _ h h' => exact fun i t => (h i t).trans (h' i t)
  obtain ⟨f', hf', h⟩ := g.exists_preservesLabels
  replace key := key (Quot.eqvGen_exact (hf'.trans hf))
  intro i
  obtain ⟨j, hj, hl⟩ := h i
  exact ⟨j, fun t => (key i t).symm.trans (hj t), hl⟩

/-- The class of the identity is a morphism between two labellings of one surface only if they are
equal: the labels are compared circle by circle. -/
theorem exists_hom_refl_iff {Y : ExtendedSurface} [Finite Y.boundaryIndex]
    (l l' : Y.boundaryIndex → L) :
    (∃ g : LabeledExtendedSurface.Hom (⟨Y, l⟩ : LabeledExtendedSurface L) ⟨Y, l'⟩,
      g.toExtendedMorphism.mappingClass = Quot.mk _ (Homeo.refl Y)) ↔ l = l' := by
  constructor
  · rintro ⟨g, hg⟩
    funext i
    obtain ⟨j, hj, hl⟩ := preservesLabels_of_mappingClass_eq g hg i
    obtain rfl : i = j := by
      by_contra hij
      let t₀ : stdPLCircle := (StandardSurfaceConstruction.Q 0).circle.symm 1
      exact Set.disjoint_left.1 (Y.param_disjoint hij) ⟨t₀, rfl⟩ ⟨t₀, (hj t₀).symm⟩
    exact hl.symm
  · rintro rfl
    exact ⟨⟨ExtendedMorphism.id _, Homeo.refl _, rfl, fun i => ⟨i, fun _ => rfl, rfl⟩⟩, rfl⟩

end FurtherNotions
