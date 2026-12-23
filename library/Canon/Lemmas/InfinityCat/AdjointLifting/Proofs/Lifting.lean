import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjointLifting.Squares
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.FreeGenerate

/-!
# Lifting adjoints along a monadic functor

Let `G : D ⟶ C` be a conservative functor with a left adjoint which preserves colimits of
simplicial objects, and let `U : E ⟶ D` be a functor from an infinity-category with these colimits.
If `U` followed by `G` has a left adjoint, so has `U`.  If `U` is the left side of a square of
functors that preserves these colimits, universal arrows to `U` have universal images as soon as
those out of free objects have.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.14 and Corollary 4.7.3.16.

## Main results

* `InfinityCat.Adjunction.exists_isLeftAdjoint_of_comp`: adjoint lifting.
* `InfinityCat.Adjunction.hasUniversalImage`: universal arrows with universal images.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A value of a left adjoint has a universal arrow to `U` if the object has one to `U` followed by
the right adjoint. -/
theorem exists_isUniversalArrow_of_comp (adj : InfinityCat.Adjunction F G) {X : SSet.{u}}
    [Quasicategory X] {U : X ⟶ D.obj} {x : C.obj _⦋0⦌} {m : X _⦋0⦌}
    {a : Edge x ((U ≫ G.hom).app _ m)} (ha : IsUniversalArrow (U ≫ G.hom) a) :
    ∃ e : Edge (F.hom.app _ x) (U.app _ m), IsUniversalArrow U e := by
  have := C.property
  have := D.property
  obtain ⟨u, -, -, hu⟩ := adj.isLeftAdjoint
  obtain ⟨η, -, hη⟩ := hu x
  obtain ⟨e, ⟨s⟩⟩ := hη.exists_compStruct a
  exact ⟨e, hη.of_comp_of_compStruct ha s⟩

/-- **Universal arrows from free objects**: if the values of the left adjoint have universal arrows
to `U`, every object has one. -/
theorem exists_isUniversalArrow_of_free (adj : InfinityCat.Adjunction F G)
    (hcons : IsConservative G.hom) (hD : HasColimitsOfShape (NDelta.{u} 1) D.obj)
    (hG : PreservesColimitsOfShape (NDelta.{u} 1) G.hom) {X : SSet.{u}} [Quasicategory X]
    (hX : HasColimitsOfShape (NDelta.{u} 1) X) {U : X ⟶ D.obj}
    (hU : ∀ x, ∃ (m : X _⦋0⦌) (e : Edge (F.hom.app _ x) (U.app _ m)), IsUniversalArrow U e)
    (y : D.obj _⦋0⦌) : ∃ (m : X _⦋0⦌) (e : Edge y (U.app _ m)), IsUniversalArrow U e := by
  have := D.property
  exact adj.forall_mem_of_free hcons hD hG (P := {y | ∃ (m : X _⦋0⦌) (e : Edge y (U.app _ m)),
    IsUniversalArrow U e}) hU (fun _ _ hc h => exists_isUniversalArrow_of_isColimitCocone hX hc h) y

/-- **Adjoint lifting**: a functor `U` has a left adjoint if its composite has one with a
conservative functor that has a left adjoint and preserves colimits of simplicial objects. -/
theorem exists_isLeftAdjoint_of_comp (adj : InfinityCat.Adjunction F G)
    (hcons : IsConservative G.hom) (hD : HasColimitsOfShape (NDelta.{u} 1) D.obj)
    (hG : PreservesColimitsOfShape (NDelta.{u} 1) G.hom) {E : SSet.QCat.{u}}
    (hE : HasColimitsOfShape (NDelta.{u} 1) E.obj) {U : E ⟶ D} {L : C ⟶ E}
    (hL : IsLeftAdjoint L.hom (U.hom ≫ G.hom)) : ∃ L' : D ⟶ E, IsLeftAdjoint L'.hom U.hom := by
  have := D.property
  have := E.property
  refine exists_isLeftAdjoint_of_underObjects U fun y => ?_
  obtain ⟨m, e, he⟩ := adj.exists_isUniversalArrow_of_free hcons hD hG hE (U := U.hom) (fun x => by
    obtain ⟨u, -, -, hu⟩ := hL
    obtain ⟨a, -, ha⟩ := hu x
    exact ⟨_, adj.exists_isUniversalArrow_of_comp ha⟩) y
  exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow he⟩

/-- **Universal arrows with universal images**: if a square of functors preserves colimits of
simplicial objects and the values of the left adjoint have universal arrows with universal images,
every object has. -/
theorem hasUniversalImage (adj : InfinityCat.Adjunction F G) (hcons : IsConservative G.hom)
    (hD : HasColimitsOfShape (NDelta.{u} 1) D.obj)
    (hG : PreservesColimitsOfShape (NDelta.{u} 1) G.hom) {X X' S' : SSet.{u}} [Quasicategory X]
    [Quasicategory X'] [Quasicategory S'] {U : X ⟶ D.obj} {U' : X' ⟶ S'} {w : D.obj ⟶ S'}
    {v : X ⟶ X'} {α : X ⊗ Δ[1] ⟶ S'} {α₀ : ι₀ ≫ α = U ≫ w} {α₁ : ι₁ ≫ α = v ≫ U'}
    (hX : HasColimitsOfShape (NDelta.{u} 1) X) (hw : PreservesColimitsOfShape (NDelta.{u} 1) w)
    (hv : PreservesColimitsOfShape (NDelta.{u} 1) v)
    (hU : ∀ x, HasUniversalImage α₀ α₁ (F.hom.app _ x)) (y : D.obj _⦋0⦌) :
    HasUniversalImage α₀ α₁ y := by
  have := D.property
  exact adj.forall_mem_of_free hcons hD hG (P := {y | HasUniversalImage α₀ α₁ y}) hU
    (fun c z hc h => hasUniversalImage_of_isColimitCocone hX hv hc (hw c z hc) h) y

end InfinityCat.Adjunction
