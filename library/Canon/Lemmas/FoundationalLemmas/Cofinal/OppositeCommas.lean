import Canon.Lemmas.FoundationalLemmas.Cofinal.ContractibleCommas
import Canon.Lemmas.FoundationalLemmas.Cofinal.WeakEquivalence
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Functors with contractible categories of structured arrows have left cofinal nerves

A category with weakly contractible nerve has an opposite with weakly contractible nerve.  So the
criterion of contractible comma categories for right cofinality, applied to the opposite functor,
gives the criterion for left cofinality: it suffices that for every object `y` the nerve of the
category of maps from `y` to values of the functor is weakly contractible (Lurie, *Higher topos
theory*, Theorem 4.1.3.1).

## Main results

* `FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_op`
* `FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat

noncomputable section

namespace FoundationalLemmas.Cofinal

variable {A B : Type u} [SmallCategory A] [SmallCategory B]

/-- Equivalent categories have nerves that are weakly contractible together. -/
theorem isWeakEquivalence_nerve_of_equivalence (e : A ≌ B)
    (h : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve B))) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve A)) := by
  rw [← stdSimplex.isTerminalObj₀.comp_from (nerveMap e.functor)]
  exact (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence e.functor).comp h

/-- The opposite of a category with weakly contractible nerve has weakly contractible nerve. -/
theorem isWeakEquivalence_nerve_op
    (h : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve A))) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve Aᵒᵖ)) := by
  let Ψ : A ⥤ Discrete PUnit.{u + 1} := (Functor.const A).obj ⟨⟨⟩⟩
  have hΨ : IsRightCofinal (nerveMap Ψ) :=
    isRightCofinal_nerveMap_of_isWeakEquivalence Ψ fun y => by
      have : (CostructuredArrow.proj Ψ y).Full :=
        ⟨fun f => ⟨CostructuredArrow.homMk f (Subsingleton.elim _ _), rfl⟩⟩
      have : (CostructuredArrow.proj Ψ y).EssSurj :=
        ⟨fun a => ⟨CostructuredArrow.mk (eqToHom (Subsingleton.elim (Ψ.obj a) y)), ⟨Iso.refl a⟩⟩⟩
      have : (CostructuredArrow.proj Ψ y).IsEquivalence := { }
      exact isWeakEquivalence_nerve_of_equivalence (CostructuredArrow.proj Ψ y).asEquivalence h
  have hpt : IsIso (stdSimplex.isTerminalObj₀.from (nerve (Discrete PUnit.{u + 1})).op) := by
    have : ∀ n,
      IsIso ((stdSimplex.isTerminalObj₀.from (nerve (Discrete PUnit.{u + 1})).op).app n) :=
      fun n => (isIso_iff_bijective _).2 ⟨fun x y _ => opObjEquiv.injective
        (Functor.hext (fun _ => Subsingleton.elim _ _) fun i j f =>
          (Subsingleton.helim (congrArg₂ (· ⟶ ·) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
            _ _)), fun z => ⟨opObjEquiv.symm ((Functor.const _).obj ⟨⟨⟩⟩),
              SSet.stdSimplex.ext _ _ fun _ => Fin.subsingleton_one.elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have hop : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve A).op) := by
    rw [← stdSimplex.isTerminalObj₀.comp_from (opFunctor.map (nerveMap Ψ))]
    exact (isWeakEquivalence_of_isCofinal hΨ).comp (HigherCat.isWeakEquivalence_of_isIso _)
  rw [← stdSimplex.isTerminalObj₀.comp_from (nerveOppositeIso A).hom]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp hop

/-- **Quillen's Theorem A for nerves, left form.**  If all categories of structured arrows of `Ψ`
from objects of `B` have weakly contractible nerves, then the nerve of `Ψ` is left cofinal. -/
theorem isLeftCofinal_nerveMap_of_isWeakEquivalence (Ψ : A ⥤ B)
    (h : ∀ y : B, HigherCat.IsWeakEquivalence
      (stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow y Ψ)))) :
    IsLeftCofinal (nerveMap Ψ) := by
  have hop : IsCofinal (opFunctor.map (nerveMap Ψ.op)) :=
    isRightCofinal_nerveMap_of_isWeakEquivalence Ψ.op fun y =>
      isWeakEquivalence_nerve_of_equivalence (structuredArrowOpEquivalence Ψ y.unop).symm
        (isWeakEquivalence_nerve_op (h y.unop))
  let e (C : Type u) [SmallCategory C] : (nerve Cᵒᵖ).op ≅ nerve C :=
    opFunctor.mapIso (nerveOppositeIso C) ≪≫ opFunctorCompOpFunctorIso.app (nerve C)
  have w : (e A).hom ≫ nerveMap Ψ = opFunctor.map (nerveMap Ψ.op) ≫ (e B).hom := rfl
  change IsCofinal (nerveMap Ψ)
  rwa [← isCofinal_iso_comp_iff (e A), w, isCofinal_comp_iso_iff]

end FoundationalLemmas.Cofinal
