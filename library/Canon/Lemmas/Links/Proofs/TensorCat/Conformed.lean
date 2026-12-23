import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.Links.Proofs.TensorCat.RibbonFunctor
import Canon.Lemmas.Links3.Proofs.Category.SplitSimpleFamily
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# 3-conformed and 4-conformed categories

`TensorCat.IsThreeConformed` and `TensorCat.IsFourConformed` are conditions on an automorphism `θ`
of the identity functor of a braided linear category; that `θ` is the ribbon structure of a
pre-modular category and that simple objects have only scalar endomorphisms are parts of them.
`Canon.IsThreeConformed` and `Canon.IsFourConformed` are conditions on a ribbon fusion category, a
category with the structures `Canon.RibbonCategory` and `Canon.IsFusionCategory`. The first of them
is defined only if simple objects have only scalar endomorphisms, and the second one does not ask
for this.

A pre-modular category is abelian and has left duals. With these structures given, the ribbon fusion
categories are the pre-modular categories, by `Published.Links.RibbonFunctor.ribbonCategoryEquiv`,
and across this correspondence the conditions agree.

## Main results

* `Published.Links.Conformed.isThreeConformed_iff`: a ribbon fusion category is 3-conformed exactly
  when its twist is.
* `Published.Links.Conformed.isFourConformed_iff`: the same for 4-conformed categories, if simple
  objects have only scalar endomorphisms.
* `Published.Links.Conformed.isThreeConformed_iff_exists`,
  `Published.Links.Conformed.isFourConformed_iff_exists`: every automorphism `θ` that satisfies one
  of the conditions is the twist of such a ribbon fusion category.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open Published.Links.RibbonFunctor (ribbonCategoryEquiv)
open Published3.Links.SplitSimpleFamily (hasScalarEnd_iff)

namespace Published.Links.Conformed

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

/-- The two forms of the condition that simple objects have only scalar endomorphisms. -/
theorem forall_hasScalarEnd_iff : (∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep) ↔
    ∀ X : C, Simple X → IsSimpleObject k X :=
  ⟨fun h X _ => ((hasScalarEnd_iff k _).1 (h (Canon.SimpleClass.mk X))).of_iso
    (SimpleClass.nonempty_out_mk_iso X).some,
    fun h _ => (hasScalarEnd_iff k _).2 (h _ inferInstance)⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C]

section Iff

variable [r : Canon.RibbonCategory C] [Canon.IsFusionCategory k C]

/-- A ribbon fusion category is a pre-modular category. -/
theorem isPremodular : IsPremodular k (ribbonCategoryEquiv C r).1 :=
  ⟨IsFusion.of_otherFusionCategory k C, (ribbonCategoryEquiv C r).2⟩

variable [Finite (Canon.SimpleClass C)]

/-- **The two notions of a 3-conformed category agree**: a ribbon fusion category satisfies
`Canon.IsThreeConformed` exactly when its ribbon structure satisfies `TensorCat.IsThreeConformed`.
The first notion exists only for categories whose simple objects have no endomorphisms but the
scalars. -/
theorem isThreeConformed_iff [h₀ : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] :
    Canon.IsThreeConformed k C ↔ TensorCat.IsThreeConformed k (ribbonCategoryEquiv C r).1 := by
  have hP := isPremodular k C
  have h₁ : Canon.gaussSum k C = TensorCat.gaussSum k (ribbonCategoryEquiv C r).1 1 :=
    otherGaussSum_eq k hP.2 hP
  have h₂ : Canon.gaussSumInv k C = TensorCat.gaussSum k (ribbonCategoryEquiv C r).1 (-1) :=
    otherGaussSumInv_eq k hP.2 hP
  have : Fact (∀ X : C, Simple X → IsSimpleObject k X) := ⟨(forall_hasScalarEnd_iff k C).1 h₀⟩
  rw [Canon.IsThreeConformed, h₁, h₂]
  refine ⟨fun h => ⟨hP, fun ε => ?_⟩, fun h => ⟨h.2 1, h.2 (-1)⟩⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  exacts [h.1, h.2]

/-- **The two notions of a 4-conformed category**: the ribbon structure of a ribbon fusion category
satisfies `TensorCat.IsFourConformed` exactly when the category satisfies `Canon.IsFourConformed`
and its simple objects have no endomorphisms but the scalars. -/
theorem isFourConformed_iff :
    TensorCat.IsFourConformed k (ribbonCategoryEquiv C r).1 ↔
      (∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep) ∧ Canon.IsFourConformed k C := by
  have hP := isPremodular k C
  have h₁ : Canon.kirbyHopfValue k C = TensorCat.hopfValue k (ribbonCategoryEquiv C r).1 :=
    otherKirbyHopfValue_eq k hP.2 hP
  have h₂ : Canon.sphericalDim k C = TensorCat.premodularDim k (ribbonCategoryEquiv C r).1 :=
    otherSphericalDim_eq k hP.2 hP
  rw [Canon.IsFourConformed, h₁, h₂, forall_hasScalarEnd_iff]
  exact ⟨fun h => ⟨h.isSimpleObject.out, h.ne_zero⟩, fun h => have := Fact.mk h.1; ⟨hP, h.2⟩⟩

end Iff

variable {C}

/-- An automorphism `θ` of the identity functor satisfies `TensorCat.IsThreeConformed` exactly when
it is the twist of a ribbon fusion category that satisfies `Canon.IsThreeConformed`. -/
theorem isThreeConformed_iff_exists (θ : 𝟭 C ≅ 𝟭 C) :
    TensorCat.IsThreeConformed k θ ↔
      ∃ (r : Canon.RibbonCategory C) (_ : Canon.IsFusionCategory k C)
        (_ : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep)
        (_ : Finite (Canon.SimpleClass C)),
        (ribbonCategoryEquiv C r).1 = θ ∧ Canon.IsThreeConformed k C := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1.1
    have hF := IsFusion.toOtherFusionCategory k C
    have hfin : Finite (Canon.SimpleClass C) := hF.finite_simpleClass
    have hs := (forall_hasScalarEnd_iff k C).2 h.isSimpleObject.out
    let r := (ribbonCategoryEquiv C).symm ⟨θ, h.1.2⟩
    exact ⟨r, hF, hs, hfin, rfl, (isThreeConformed_iff k C).2 h⟩
  · rintro ⟨r, _, _, _, rfl, h⟩
    exact (isThreeConformed_iff k C).1 h

/-- An automorphism `θ` of the identity functor satisfies `TensorCat.IsFourConformed` exactly when
it is the twist of a ribbon fusion category that satisfies `Canon.IsFourConformed` and whose simple
objects have no endomorphisms but the scalars. -/
theorem isFourConformed_iff_exists (θ : 𝟭 C ≅ 𝟭 C) :
    TensorCat.IsFourConformed k θ ↔
      (∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep) ∧
        ∃ (r : Canon.RibbonCategory C) (_ : Canon.IsFusionCategory k C)
          (_ : Finite (Canon.SimpleClass C)),
          (ribbonCategoryEquiv C r).1 = θ ∧ Canon.IsFourConformed k C := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1.1
    have hF := IsFusion.toOtherFusionCategory k C
    have hfin : Finite (Canon.SimpleClass C) := hF.finite_simpleClass
    let r := (ribbonCategoryEquiv C).symm ⟨θ, h.1.2⟩
    obtain ⟨h₀, h⟩ := (isFourConformed_iff k C).1 h
    exact ⟨h₀, r, hF, hfin, rfl, h⟩
  · rintro ⟨h₀, r, _, _, rfl, h⟩
    exact (isFourConformed_iff k C).2 ⟨h₀, h⟩

end Published.Links.Conformed
