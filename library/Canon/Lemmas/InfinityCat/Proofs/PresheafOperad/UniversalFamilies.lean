import Canon.Lemmas.CobordismProgram.KanLifts
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.FreeMembers
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.Universal
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Families of free cocompletions are universal

A family of free cocompletions is a universal arrow from a family of infinity-categories to the
families of presentable infinity-categories.

## Main results

* `InfinityCat.PresentableFamily.isWeakEquivalence_precomp_homOfMembers`
* `InfinityCat.PrLTensor.isUniversalArrow_of_isFreeCocompletion`
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory Opposite
  CartesianMonoidalCategory
open Supplements (IsFreeCocompletion)

namespace InfinityCat.PresentableFamily

variable {m : ℕ} {X : Fin m → CatObj.{u}} {Y : Fin m → PresentableObj.{w, u}}
  {j : ∀ i, (X i).carrier ⟶ (Y i).carrier}

/-- Restriction along a family of free cocompletions is an equivalence on the mapping spaces to
families of presentable infinity-categories. -/
theorem isWeakEquivalence_precomp_homOfMembers (hj : ∀ i, IsFreeCocompletion.{w} (j i))
    (S : PresentableFamily.{w, u}) : HigherCat.IsWeakEquivalence
      (subcategory.{w, u}.inclusion.map ⟨m, Y⟩ S ≫ CoherentNerve.sPrecomp
        (CatFamily.homOfMembers (X := X) (Y := (toCatFamily ⟨m, Y⟩).2) j) (toCatFamily S)) := by
  have : KanComplex (EnrichedCategory.Hom (V := SSet.{u}) (C := subcategory.{w, u}.Obj)
    (⟨m, Y⟩ : PresentableFamily.{w, u}) S) := kanComplex_sHom _ _
  refine CobordismProgram.KanLifts.isWeakEquivalence_of_lifts _ fun l σ τ h => ?_
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let β : Fin m → Option (Fin S.1) := t.1
  have hτ : ∀ d k, ((SSet.yonedaEquiv.symm t).app d k).1 = β := fun d k => rfl
  have hσ := fun d s => ConcreteCategory.congr_hom (NatTrans.congr_app h d) s
  obtain ⟨y, b, -, h₁, h₂, h₃, h₄⟩ := (isFreeHom_of_members hj).exists_extension S β ∂Δ[l] σ _
    (fst _ _ ≫ ∂Δ[l].ι ≫ SSet.yonedaEquiv.symm t)
    (fun d s => (congrArg Sigma.fst (hσ d s)).trans (hτ d s.1)) hτ
    (fun d s => hτ d s.1.1) (ι₀_fst_assoc _ _) fun d s => (hσ d s).symm
  refine ⟨y, b, h₁, h₂, ?_, ?_⟩
  · ext d k
    exact h₄ d k
  · rw [h₃, h]

end InfinityCat.PresentableFamily

namespace InfinityCat

open CoherentNerve

/-- **Families of free cocompletions are universal arrows** to the families of presentable
infinity-categories. -/
theorem PrLTensor.isUniversalArrow_of_isFreeCocompletion {m : ℕ} {X Y : Fin m → CatObj.{u}}
    {j : ∀ i, (X i).carrier ⟶ (Y i).carrier} (hj : ∀ i, IsFreeCocompletion.{w} (j i))
    {c : CatInftyTimes.{u} _⦋0⦌} {d : PrLTensor.{w, u} _⦋0⦌}
    (e : Edge c (PrLTensor.inclusion.app _ d))
    (he : e.edge = (nerveEdge (CatFamily.homOfMembers j)).edge) :
    IsUniversalArrow PrLTensor.inclusion e := by
  obtain ⟨⟨n, D⟩, rfl⟩ := exists_eq_vertexOf d
  have hs := (nerveEdge (CatFamily.homOfMembers j)).src_eq.symm.trans
    ((congrArg _ he.symm).trans e.src_eq)
  have ht := (nerveEdge (CatFamily.homOfMembers j)).tgt_eq.symm.trans
    ((congrArg _ he.symm).trans e.tgt_eq)
  have hD : (⟨m, Y⟩ : CatFamily.{u}) = PresentableFamily.toCatFamily ⟨n, D⟩ :=
    congrArg (fun z : CatInftyTimes.{u} _⦋0⦌ => EnrichedFunctor.obj z ⟨⟨0⟩⟩) ht
  obtain rfl : m = n := congrArg Sigma.fst hD
  obtain rfl : Y = fun i => PresentableObj.forget.obj (D i) := eq_of_heq (Sigma.mk.inj hD).2
  have : ∀ P Q : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom P Q) :=
    PresentableFamily.kanComplex_sHom
  obtain ⟨η, hη, h⟩ := exists_isUniversalArrow_of_universal
    PresentableFamily.subcategory.{w, u}.inclusion (W := (⟨m, X⟩ : CatFamily.{u})) rfl
    (Z := (⟨m, D⟩ : PresentableFamily.{w, u})) (CatFamily.homOfMembers j)
    (PresentableFamily.isWeakEquivalence_precomp_homOfMembers hj)
  exact IsUniversalArrow.of_endpoints_eq h hs rfl e
    (he.trans ((hη.trans (FurtherNotions.YonedaRigid.precomposedEdge_eq _)).symm))

end InfinityCat
