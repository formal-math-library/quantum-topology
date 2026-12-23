import Canon.Lemmas.TensorCat.CompositionMultiplicity
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing.Multiplicity

/-!
# Multiplicities of simple objects

Some proofs count how often a simple object occurs in an object `X` of an abelian category with
`Canon.multiplicity`, among the composition factors of `X`.  The official number is
`CategoryTheory.Abelian.compositionMultiplicity`, read off from a Jordan–Hölder series of
subobjects of `X`.  The two numbers are equal whenever both are defined, that is, in every abelian
category whose objects have finite length.
-/

open CategoryTheory

universe w v u

namespace Published3.Links

/-- **Composition multiplicities.**  In an abelian category whose objects are Artinian and
Noetherian, the multiplicity of a simple object `S` in an object `X` that the proofs use is the
official one, `[X : S]`. -/
theorem multiplicity_eq_compositionMultiplicity (k : Type w) {C : Type u} [Category.{v} C]
    [Abelian C] [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X] (X S : C)
    [Simple S] :
    Canon.multiplicity k X (Canon.SimpleClass.mk S) = Abelian.compositionMultiplicity X S := by
  classical
  refine Abelian.eq_of_additive_of_compositionValue S
    (fun X => Canon.multiplicity k X (Canon.SimpleClass.mk S))
    (fun X hX => Canon.multiplicity_of_isZero k hX _)
    (fun T hT => Canon.multiplicity_shortExact k hT _) (fun T hT => ?_)
    (Abelian.compositionValue_compositionMultiplicity (Abelian.exists_isJordanHolderSeries_iff.2
      ((TensorCat.exists_compositionValue_iff_isArtinianObject_and_isNoetherianObject X).2
        ⟨inferInstance, inferInstance⟩)) S)
  simp only [Canon.multiplicity_simple, Abelian.isoIndicator, Canon.SimpleClass.mk_eq_mk_iff]

end Published3.Links
