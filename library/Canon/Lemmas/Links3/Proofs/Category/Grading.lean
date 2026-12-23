import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.TensorCat.GCrossed.GradingFinite
import Canon.Other.Proofs.Category.Fusion.Grading

/-!
# Gradings of semisimple tensor categories

Some proofs grade a semisimple tensor category by a group with `Canon.Grading`, which gives a
degree to every simple object.  The official gradings are `TensorCat.Grading`, decompositions into
full subcategories.  They are the same: corresponding gradings have the same component in every
degree.

The library also has `CategoryTheory.MonoidalCategory.GradingFunctor`, the monoidal functors to a
group, which grade categorical groups.  In a category with a zero object they are another notion,
since only one of their components contains the zero object.

## Main results

* `Published3.Links.GroupGrading.exists_grading_equiv`: the gradings of the proofs are the official
  ones.
* `Published3.Links.GroupGrading.gradingFunctor_component_ne`: they are not monoidal functors to the
  group.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace Published3.Links.GroupGrading

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Canon.IsSemisimpleCategory C] {G : Type w} [Group G]

/-- The official grading that has the components of a grading of the proofs. -/
def toGrading (Γ : Canon.Grading C G) : TensorCat.Grading G C where
  component := Γ.component
  tensor_mem := Γ.component_tensor
  eq_zero_of_ne {g h} hgh X Y hX hY f := by
    by_contra hf
    obtain ⟨S, _, r, hr⟩ := Canon.exists_simple_retract_comp_ne_zero hf
    exact hgh ((Γ.degree_eq_of_component r hX).symm.trans (hY S _ hr))
  unit_mem := Γ.component_one_unit
  exists_decomposition X := by
    obtain ⟨n, S, hS, b, hb, e⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    exact ⟨n, fun i => Γ.degree (@Canon.SimpleClass.mk _ _ _ (S i) (hS i)), S, b,
      fun i => have := hS i; (Γ.component_simple_iff _ _).2 rfl, hb, e⟩
  biproduct_mem g n Y b hb h := (Γ.component g).prop_of_isLimit hb.isLimit fun j => h j.as
  isClosedUnderIsomorphisms g := inferInstance
  isClosedUnderKernels g := inferInstance
  isClosedUnderCokernels g := inferInstance
  monoidalPreadditive := inferInstance

/-- **Gradings.**  The gradings of a semisimple tensor category by a group that the proofs use give
a degree to every simple object.  They correspond one to one to the official gradings, and
corresponding gradings have the same component in every degree. -/
theorem exists_grading_equiv :
    ∃ e : Canon.Grading C G ≃ TensorCat.Grading G C,
      ∀ (Γ : Canon.Grading C G) (g : G), (e Γ).component g = Γ.component g := by
  refine ⟨.ofBijective toGrading ⟨fun Γ Γ' h => ?_, fun γ => ?_⟩, fun _ _ => rfl⟩
  · refine Canon.Grading.ext (funext fun s => ?_)
    have hs : (toGrading Γ).component (Γ.degree s) s.rep := by
      simp [toGrading, Γ.component_simple_iff]
    rw [h] at hs
    simpa [toGrading, Γ'.component_simple_iff, eq_comm] using hs
  · choose d hd using fun s : Canon.SimpleClass C => γ.exists_component_of_simple s.rep
    have hd' (X : C) [Simple X] : γ.component (d (Canon.SimpleClass.mk X)) X := by
      obtain ⟨e⟩ := Canon.SimpleClass.mk_eq_mk_iff.1 (Canon.SimpleClass.mk_rep (.mk X))
      exact γ.of_iso e (hd _)
    refine ⟨⟨d, fun X Y Z _ _ _ f hf => γ.eq_of_hom_ne_zero (hd' Z)
      (γ.tensor_mem (hd' X) (hd' Y)) hf⟩, TensorCat.Grading.eq_of_component_eq (funext fun g => ?_)⟩
    ext X
    refine ⟨fun h => ?_, fun h Z _ f hf => γ.eq_of_hom_ne_zero (hd' Z) h hf⟩
    obtain ⟨n, S, hS, b, ⟨hb⟩, ⟨e⟩⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun i => ?_)
    have := hS i
    rw [← h (S i) (b.ι i ≫ e.inv) fun h0 => id_nonzero (S i) (by
      simpa using congrArg (· ≫ e.hom ≫ b.π i) h0)]
    exact hd' (S i)

open scoped ZeroObject in
/-- A monoidal functor from a semisimple tensor category to a group with more than one element never
has the components of a grading: the zero object lies in every component of a grading, and in only
one component of such a functor. -/
theorem gradingFunctor_component_ne [Nontrivial G] (Γ : Canon.Grading C G)
    (d : GradingFunctor G C) : d.component ≠ Γ.component := by
  intro h
  have h0 (g : G) : (d.obj 0).as = g := by
    change d.component g 0
    rw [h]
    exact fun Z _ f hf => absurd ((isZero_zero C).eq_of_tgt f 0) hf
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg ((h0 g).symm.trans (h0 1))

end Published3.Links.GroupGrading
