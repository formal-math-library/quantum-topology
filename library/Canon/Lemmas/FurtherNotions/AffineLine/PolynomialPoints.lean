import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.Yoneda
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.FurtherNotions.AffineLine.StrictPoints

/-!
# Polynomial algebras corepresent the values at their variables

The maps of animated algebras out of a polynomial algebra are the points of the value at its
variables, over any ground ring.  So the prestack of these points, for one variable the affine line,
is the spectrum of the polynomial algebra.

## Main results

* `FurtherNotions.exists_isStronglyInitial_pullback_of_isUniversalArrow`: base change of corepresented
  left fibrations.
* `FurtherNotions.exists_isUniversalArrow_polynomials`: the universal point.
* `FurtherNotions.exists_isEquivalence_spec_polynomials`: the prestack of points is a spectrum.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat InfinityFoundations DerivedGeometry
open FurtherTheory.AnimatedEquivalence (animatedValue onePoint isUniversalArrow_valueAt
  isUniversalArrow_comp_of_isFullyFaithful valueAt)

noncomputable section

namespace FurtherNotions

/-- **Corepresented left fibrations pull back along universal arrows to corepresented ones.** -/
theorem exists_isStronglyInitial_pullback_of_isUniversalArrow {A S X : SSet.{u}} [Quasicategory A]
    [Quasicategory X] {π : S ⟶ X} (hπ : leftFibrations π) {s : S _⦋0⦌} (hs : IsStronglyInitial s)
    {G : A ⟶ X} {d : A _⦋0⦌} {e : SSet.Edge (π.app _ s) (G.app _ d)} (he : IsUniversalArrow G e) :
    ∃ v : (pullback π G : SSet.{u}) _⦋0⦌, IsStronglyInitial v ∧ (pullback.snd π G).app _ v = d := by
  obtain ⟨t, ht⟩ := exists_vertex_app_eq_of_rlp
    (underObjects.trivialFibrations_toBaseObjects hπ G s) (underObjects.ofEdge e)
  have h₁ := (isStronglyInitial_app_iff_of_trivialFibration
    (underObjects.trivialFibrations_toBaseObjects hπ G s) t).1
      (ht ▸ underObjects.isStronglyInitial_of_isUniversalArrow he)
  refine ⟨_, (isStronglyInitial_app_iff_of_trivialFibration
    (underObjects.trivialFibrations_base_along (pullback.fst π G) hs) t).2 h₁, ?_⟩
  have h₂ : underObjects.toBaseObjects π G s ≫ underObjects.base G _ =
      underObjects.base _ s ≫ pullback.snd π G := underObjects.mk_base _ _ _ _
  refine (congrArg (fun φ => φ.app _ t) h₂).symm.trans ((congrArg _ ht).trans ?_)
  exact underObjects.base_ofEdge e

variable {k : Type u} [CommRing k]

/-- **A polynomial algebra corepresents the value at its variables.** -/
theorem exists_isUniversalArrow_polynomials (a : PolynomialAlgebraCat k) :
    ∃ e : SSet.Edge (CoherentNerve.vertexOf onePoint.{u})
      ((animatedValue k a).app _ (animatedAlgebras.ofAlgebra a.Ring)),
      IsUniversalArrow (animatedValue k a) e := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  let J := AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ
  let G : J ⥤ _ := AsSmall.down ⋙ pointsFunctor (k := k) a.Ring
  let j : J := AsSmall.up.obj (op a)
  have : ∀ b : J, Nonempty (j ⟶ b) := fun b =>
    ⟨AsSmall.up.map (show (AsSmall.down.obj b).unop ⟶ a from MvPolynomial.aeval 0).op⟩
  let x : onePoint.{u} ⟶ G.obj j := ObjectProperty.homMk
    { app := fun d => ↾fun _ => AlgHom.id k a.Ring
      naturality := fun _ _ _ => rfl }
  have hx : ∀ (b : J) (c : SimplexCategoryᵒᵖ), Function.Bijective
      fun f : j ⟶ b => (x ≫ G.map f).hom.app c default := by
    intro b c
    exact ⟨fun f g h => ULift.ext f g (Quiver.Hom.unop_inj ((AlgHom.id_comp _).symm.trans
      (Eq.trans h (AlgHom.id_comp _)))), fun z => ⟨AsSmall.up.map (Quiver.Hom.op
        (show (AsSmall.down.obj b).unop ⟶ a from z)), AlgHom.id_comp _⟩⟩
  have h₁ : CoherentNerve.vertexOf (G.obj j) = (valueAt j).app _
      (SSet.diagramVertex (CoherentNerve.nerveToCoherent G)) :=
    ((SSet.evalAt_app_diagramVertex (CoherentNerve.nerveToCoherent G)
      (ComposableArrows.mk₀ j)).trans (CoherentNerve.nerveToCoherent_objVertex G j)).symm
  let e : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) ((valueAt j).app _
      (SSet.diagramVertex (CoherentNerve.nerveToCoherent G))) :=
    ((nerve.edgeMk x).map (CoherentNerve.ofNerve InfinityCat.Kan.{u})).ofEq rfl h₁
  have key : ∀ w, w = SSet.diagramVertex (CoherentNerve.nerveToCoherent G) →
      ∃ e : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) ((valueAt j).app _ w),
        IsUniversalArrow (valueAt j) e := by
    rintro _ rfl
    exact ⟨e, isUniversalArrow_valueAt G x hx e rfl⟩
  obtain ⟨e, he⟩ := key ((animatedAlgebras.ι k).app _ (animatedAlgebras.ofAlgebra a.Ring)) rfl
  have := animatedAlgebras.quasicategory k
  exact ⟨e, isUniversalArrow_comp_of_isFullyFaithful (isFullyFaithful_fullSubcomplex_ι _) he e rfl⟩

/-- **The prestack of points of the value at some variables is the spectrum of their polynomial
algebra.** -/
theorem exists_isEquivalence_spec_polynomials {a : PolynomialAlgebraCat k} {Y : Prestack k}
    {g : Y.points ⟶ altSliceUnder kanComplexNerve.point.{u}}
    (sq : IsPullback g Y.proj pointedSpacesProjection (animatedValue k a)) :
    ∃ f : Prestack.Spec (animatedAlgebras.ofAlgebra a.Ring) ⟶ Y,
      InfinityCat.IsEquivalence (Prestack.Hom.points f) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have := animatedAlgebras.quasicategory k
  obtain ⟨s, hs, hsp⟩ := exists_slice_vertex (kanComplexNerve.point.{u})
  obtain ⟨e, he⟩ : ∃ e : SSet.Edge ((altSlice.forget (SSet.const kanComplexNerve.point.{u} :
      Δ[0] ⟶ infinityCategoryOfSpaces.{u})).app _ s)
      ((animatedValue k a).app _ (animatedAlgebras.ofAlgebra a.Ring)),
      IsUniversalArrow (animatedValue k a) e := by
    rw [hsp, CoherentNerve.eq_vertexOf_obj kanComplexNerve.point.{u}]
    exact exists_isUniversalArrow_polynomials a
  obtain ⟨v, hv, hva⟩ := exists_isStronglyInitial_pullback_of_isUniversalArrow
    (altSlice.leftFibrations_forget _) hs he
  let B : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra a.Ring
  have hw := (isStronglyInitial_app_iff_of_isIso sq.isoPullback.inv v).2 hv
  have hwB : Y.proj.app _ (sq.isoPullback.inv.app _ v) = B :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) v) sq.isoPullback_inv_snd).trans hva
  have hB : IsStronglyInitial (Prestack.Spec.identityPoint B) :=
    HomInitial.isStronglyInitial_identity B
  obtain ⟨f, hf, hfv⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Prestack.Spec B).proj hB _ (hwB.trans (Prestack.Spec.proj_identityPoint B).symm)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf),
    SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Prestack.Spec B).property Y.property
      f hf hB (hfv.symm ▸ hw)⟩

end FurtherNotions
