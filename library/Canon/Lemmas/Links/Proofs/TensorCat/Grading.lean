import Canon.Other.Proofs.Category.Fusion.Grading
import Canon.TensorCat.Graded

/-!
# Gradings of semisimple tensor categories by degrees and by components

A grading of a tensor category by a group is written in the library in two ways. In
`TensorCat.Grading` it is a decomposition of the category into full subcategories, the components.
In `Canon.Grading`, which is about semisimple tensor categories, it is a degree for every
isomorphism class of simple objects. On a semisimple tensor category the two are the same: a simple
object is homogeneous of exactly one degree, and the component of degree `g` consists of the objects
all whose simple constituents have degree `g`. The faithful gradings are the same, and so are the
components of degree `1`.

## Main results

* `Published.Links.TensorGrading.gradingEquiv`: the two kinds of grading are in bijection.
* `Published.Links.TensorGrading.isFaithful_gradingEquiv_iff`: the faithful gradings correspond.
* `Published.Links.TensorGrading.prop_trivialComponent`: the trivial component is the component of
  degree `1`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe v u w

namespace Published.Links.TensorGrading

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {G : Type w} [Group G]

section Components

variable (γ : TensorCat.Grading G C)

/-- A non-zero object is homogeneous of at most one degree. -/
theorem eq_of_component {g h : G} {X : C} (hX : ¬IsZero X) (hg : γ.component g X)
    (hh : γ.component h X) : g = h := by
  by_contra hne
  exact hX ((IsZero.iff_id_eq_zero X).2 (γ.eq_zero_of_ne hne hg hh _))

/-- A simple object is homogeneous. -/
theorem exists_component (X : C) [Simple X] : ∃ g, γ.component g X := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  obtain ⟨i, hi⟩ : ∃ i, e.hom ≫ b.π i ≠ 0 := by
    by_contra! h
    refine id_nonzero X ?_
    rw [← cancel_mono e.hom]
    exact hb.isLimit.hom_ext fun ⟨i⟩ => by simpa using h i
  have hs : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 (Y i) := by simp
  have : IsSplitMono (b.ι i ≫ e.inv) := ⟨⟨⟨_, hs⟩⟩⟩
  have : IsIso (b.ι i ≫ e.inv) := isIso_of_mono_of_nonzero fun h => hi <| by
    rw [← Category.comp_id (e.hom ≫ b.π i), ← hs, h, zero_comp, comp_zero]
  have := γ.isClosedUnderIsomorphisms (g i)
  exact ⟨g i, (γ.component (g i)).prop_of_iso (asIso (b.ι i ≫ e.inv)) (hY i)⟩

/-- The degree of an isomorphism class of simple objects for a grading by components. -/
def degree (s : Canon.SimpleClass C) : G :=
  (exists_component γ s.rep).choose

/-- A simple object is homogeneous of the degree of its isomorphism class. -/
theorem component_degree (X : C) [Simple X] :
    γ.component (degree γ (Canon.SimpleClass.mk X)) X := by
  have := γ.isClosedUnderIsomorphisms (degree γ (Canon.SimpleClass.mk X))
  obtain ⟨e⟩ := Canon.SimpleClass.mk_eq_mk_iff.1 (Canon.SimpleClass.mk_rep (Canon.SimpleClass.mk X))
  exact (γ.component _).prop_of_iso e (exists_component γ _).choose_spec

/-- Gradings with the same components are equal. -/
theorem eq_of_component_eq {γ γ' : TensorCat.Grading G C} (h : γ.component = γ'.component) :
    γ = γ' := by
  cases γ
  cases γ'
  cases h
  rfl

end Components

variable [MonoidalPreadditive C] [RigidCategory C] [Canon.IsSemisimpleCategory C]

/-- The degrees of the simple objects for a grading by components form a grading by degrees. -/
def toDegree (γ : TensorCat.Grading G C) : Canon.Grading C G where
  degree := degree γ
  degree_tensor X Y Z _ _ _ f hf := by
    by_contra hne
    exact hf (γ.eq_zero_of_ne hne (component_degree γ Z)
      (γ.tensor_mem (component_degree γ X) (component_degree γ Y)) f)

/-- The components of a grading by degrees form a grading by components. -/
def toComponent (Γ : Canon.Grading C G) : TensorCat.Grading G C where
  component := Γ.component
  tensor_mem := Γ.component_tensor
  eq_zero_of_ne {g h} hgh {X Y} hX hY f := by
    by_contra hf
    obtain ⟨S, _, r, hr⟩ := Canon.exists_simple_retract_comp_ne_zero hf
    exact hgh ((Γ.degree_eq_of_component r hX).symm.trans (hY S (r.i ≫ f) hr))
  unit_mem := Γ.component_one_unit
  exists_decomposition X := by
    obtain ⟨n, Y, hY, b, hb, e⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    exact ⟨n, fun i => have := hY i; Γ.degree (Canon.SimpleClass.mk (Y i)), Y, b,
      fun i => have := hY i; (Γ.component_simple_iff _ _).2 rfl, hb, e⟩
  biproduct_mem g {n Y} b hb hY Z _ f hf := by
    obtain ⟨i, hi⟩ : ∃ i, f ≫ b.π i ≠ 0 := by
      by_contra! h
      exact hf (hb.isLimit.hom_ext fun ⟨i⟩ => by simpa using h i)
    exact hY i Z _ hi
  isClosedUnderIsomorphisms g := inferInstance
  isClosedUnderKernels g := inferInstance
  isClosedUnderCokernels g := inferInstance
  monoidalPreadditive := inferInstance

/-- **Gradings.** On a semisimple tensor category the gradings `Canon.Grading`, by degrees of the
simple objects, are the gradings `TensorCat.Grading`, by components: the component of degree `g`
consists of the objects all whose simple constituents have degree `g`, and the degree of a simple
object is the degree of which it is homogeneous. -/
def gradingEquiv : Canon.Grading C G ≃ TensorCat.Grading G C where
  toFun := toComponent
  invFun := toDegree
  left_inv Γ := Canon.Grading.ext <| funext fun s => by
    rw [← Canon.SimpleClass.mk_rep s]
    exact ((Γ.component_simple_iff _ _).1 (component_degree (toComponent Γ) s.rep)).symm
  right_inv γ := eq_of_component_eq <| funext₂ fun g X => propext <| by
    refine ⟨fun h => ?_, fun h Z _ f hf => ?_⟩
    · obtain ⟨n, Y, hY, b, ⟨hb⟩, ⟨e⟩⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
      have := γ.isClosedUnderIsomorphisms g
      refine (γ.component g).prop_of_iso e.symm (γ.biproduct_mem g b hb fun i => ?_)
      have := hY i
      have hi : degree γ (Canon.SimpleClass.mk (Y i)) = g := h (Y i) (b.ι i ≫ e.inv) fun h0 =>
        id_nonzero (Y i) (by simpa using congrArg (· ≫ e.hom ≫ b.π i) h0)
      exact hi ▸ component_degree γ (Y i)
    · by_contra hne
      exact hf (γ.eq_zero_of_ne hne (component_degree γ Z) h f)

/-- The bijection `gradingEquiv` keeps the components. -/
theorem component_gradingEquiv (Γ : Canon.Grading C G) (g : G) :
    (gradingEquiv Γ).component g = Γ.component g := rfl

/-- The bijection `gradingEquiv` keeps the degrees of the simple objects. -/
theorem component_gradingEquiv_simple_iff (Γ : Canon.Grading C G) (g : G) (X : C) [Simple X] :
    (gradingEquiv Γ).component g X ↔ Γ.degree (Canon.SimpleClass.mk X) = g :=
  Γ.component_simple_iff g X

/-- **Faithful gradings.** The gradings that are faithful in the sense of
`Canon.Grading.IsFaithful`, every group element being the degree of a simple object, are those that
are faithful in the sense of `TensorCat.Grading.IsFaithful`, every component having a non-zero
object. -/
theorem isFaithful_gradingEquiv_iff (Γ : Canon.Grading C G) :
    (gradingEquiv Γ).IsFaithful ↔ Γ.IsFaithful := by
  refine forall_congr' fun g => ⟨fun ⟨X, hX, h0⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩
  · obtain ⟨S, _, r, -⟩ := Canon.exists_simple_retract_comp_ne_zero
      fun h => h0 ((IsZero.iff_id_eq_zero X).2 h)
    exact ⟨_, Γ.degree_eq_of_component r hX⟩
  · refine ⟨s.rep, (Γ.component_simple_iff g s.rep).2 ?_, Simple.not_isZero _⟩
    rw [Canon.SimpleClass.mk_rep, hs]

/-- **The trivial component.** The tensor subcategory `Canon.Grading.trivialComponent` is the
component of degree `1` of the corresponding grading `TensorCat.Grading`: they have the same
objects, and both are full subcategories. -/
theorem prop_trivialComponent (Γ : Canon.Grading C G) :
    Γ.trivialComponent.prop = (gradingEquiv Γ).component 1 := rfl

end Published.Links.TensorGrading
