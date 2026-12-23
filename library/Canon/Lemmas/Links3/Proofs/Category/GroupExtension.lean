import Canon.Lemmas.Links3.Proofs.Category.Grading
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.FaithfulExtension

/-!
# Extensions of tensor categories by a group

For a semisimple tensor category `C` the relation `Canon.IsGroupExtension` of the proofs asks for
some faithful grading with a given trivial component.  In the official notion the grading is part of
the data.

## Main results

* `Published3.Links.GroupExtension.isFaithful_iff`: faithful gradings are the same.
* `Published3.Links.GroupExtension.isGroupExtension_iff`: `C` is an extension in the sense of the
  proofs exactly when some official grading of `C` makes it one.
-/

universe w w' v u v' u'

open CategoryTheory MonoidalCategory Limits

namespace Published3.Links.GroupExtension

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Canon.IsSemisimpleCategory C] {G : Type w} [Group G]

/-- A grading of the proofs is faithful exactly when the official grading with the same components
is. -/
theorem isFaithful_iff (Γ : Canon.Grading C G) :
    Γ.IsFaithful ↔ (GroupGrading.toGrading Γ).IsFaithful := by
  constructor
  · intro h g
    obtain ⟨s, rfl⟩ := h g
    exact ⟨s.rep, (Γ.component_simple_iff _ _).2 (by simp),
      fun h0 => id_nonzero s.rep (h0.eq_of_src _ _)⟩
  · intro h g
    obtain ⟨X, hX, h0⟩ := h g
    obtain ⟨S, _, r, -⟩ := Canon.exists_simple_retract_comp_ne_zero (f := 𝟙 X)
      fun h1 => h0 ((IsZero.iff_id_eq_zero X).2 h1)
    exact ⟨_, Γ.degree_eq_of_component r hX⟩

/-- **Extensions by a group.**  A semisimple tensor category `C` is an extension of `D` by `G` in
the sense of the proofs exactly when it is one with some official grading. -/
theorem isGroupExtension_iff (k : Type w') [Field k] [Linear k C] (D : Type u') [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] :
    Canon.IsGroupExtension (C := C) k G D ↔
      ∃ γ : TensorCat.Grading G C, TensorCat.IsFaithfulExtension k γ D := by
  constructor
  · rintro ⟨Γ, hΓ, F, hF, hA, hL, hE⟩
    have h : TensorCat.IsTensorEquivalent k Γ.trivialComponent.prop.FullSubcategory D :=
      ⟨F, hF, TensorCat.IsTensorFunctor.of_isEquivalence F, hE⟩
    exact ⟨GroupGrading.toGrading Γ, (isFaithful_iff Γ).1 hΓ, h.symm⟩
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨e, he⟩ := GroupGrading.exists_grading_equiv (C := C) (G := G)
    obtain ⟨Γ, rfl⟩ : ∃ Γ, GroupGrading.toGrading Γ = γ := ⟨e.symm γ,
      TensorCat.Grading.eq_of_component_eq ((funext fun g => he (e.symm γ) g).symm.trans (by simp))⟩
    obtain ⟨F, hF, hT, hE⟩ := TensorCat.IsTensorEquivalent.symm h
    exact ⟨Γ, (isFaithful_iff Γ).2 hγ, F, hF, hT.1, hT.2.1, hE⟩

end Published3.Links.GroupExtension
