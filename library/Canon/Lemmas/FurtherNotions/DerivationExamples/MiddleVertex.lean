/-
Maps out of a triangle from an initial object.
-/
import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.InitialTriangle
import Canon.Lemmas.InfinityCat.MappingSpaceInvertible
import Canon.Lemmas.InfinityCat.UniversalArrowCancellation
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullInclusions

/-!
# Maps out of a triangle from an initial object

In a full subcategory, maps from a triangle `i ⟶ b ⟶ b` with `i` initial to another triangle are
maps from `b` to its middle vertex.

## Main results

* `DerivedGeometry.isHomotopyEquivalence_mapSpaceMap_middle`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  InfinityCat FurtherTheorems.IntegralTransforms

noncomputable section

namespace DerivedGeometry

variable {X : SSet.{u}} [SSet.Quasicategory X] (P : Set (X _⦋0⦌))

/-- **Maps out of a triangle from an initial object whose last edge is constant** are maps out of
its middle vertex, on triangles in a full subcategory. -/
theorem isHomotopyEquivalence_mapSpaceMap_middle
    {f : ((ihom (Δ[1] : SSet.{u})).obj (fullSubcomplex X P : SSet.{u})) _⦋0⦌}
    (hf : IsStronglyInitial ((SSet.evalAt (fullSubcomplex X P : SSet.{u})
      (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f))
    {c T : ((ihom (Δ[2] : SSet.{u})).obj X) _⦋0⦌}
    (hc : ((ihom (Δ[2] : SSet.{u})).map (fullSubcomplex X P).ι).app _
      (((pre (SSet.stdSimplex.σ (1 : Fin 2))).app (fullSubcomplex X P : SSet.{u})).app _ f) = c)
    (hT : ∀ v, ∃ s, (fullSubcomplex X P).ι.app _ s = (SSet.evalAt X v).app _ T) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3))) c T) := by
  let A : SSet.{u} := (fullSubcomplex X P : SSet.{u})
  let v₁ : (Δ[2] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  have hι := SSet.isFullInclusion_infinityCat_fullSubcomplex P
  let i := (ihom (Δ[2] : SSet.{u})).map (fullSubcomplex X P).ι
  let c' : ((ihom (Δ[2] : SSet.{u})).obj A) _⦋0⦌ :=
    ((pre (SSet.stdSimplex.σ (1 : Fin 2))).app A).app _ f
  obtain ⟨T', hT'⟩ := hι.exists_ihom_app_eq (K := (Δ[2] : SSet.{u})) T fun v => by
    obtain ⟨s, hs⟩ := hT v
    refine ⟨s, hs.trans ?_⟩
    change ((ihom.ev (Δ[2] : SSet.{u})).app X).app _
      (((SSet.const v : (ihom Δ[2]).obj X ⟶ Δ[2]).app _ T, T) : _ × _) = _
    rw [SSet.const_app_vertex]
  -- the triangle is initial over its middle vertex
  have hz₀ : IsStronglyInitial (((homVertexEquiv Δ[2] A).symm c').app _
      (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    refine (congrArg IsStronglyInitial ?_).mpr hf
    rw [homVertexEquiv_symm_pre_app, SSet.evalAt_app_eq_homOfVertex_app]
    exact congrArg (((homVertexEquiv Δ[1] A).symm f).app _)
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  let b : A _⦋0⦌ := ((homVertexEquiv Δ[1] A).symm f).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)
  have hz : SSet.stdSimplex.δ 0 ≫ (homVertexEquiv Δ[2] A).symm c' = SSet.const b := by
    have e : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
      refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => ?_)
      fin_cases j <;> rfl
    rw [homVertexEquiv_symm_pre_app, reassoc_of% e, SSet.const_comp]
  have hm : i ≫ SSet.evalAt X v₁ = SSet.evalAt A v₁ ≫ (fullSubcomplex X P).ι := by
    rw [SSet.evalAt, SSet.evalAt, Category.assoc]
    rfl
  subst hc hT'
  refine MappingClass.isHomotopyEquivalence_mapSpaceMap_of_comp_left (F := i)
    (isFullyFaithful_iff.1 (isFullyFaithful_of_isFullInclusion (hι.ihom _)) c' T') ?_
  rw [hm]
  exact isHomotopyEquivalence_mapSpaceMap_comp
    (isHomotopyEquivalence_mapSpaceMap_of_isInitialOver
      (isInitialOver_evalAt_middle b hz₀ hz) T')
    (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι P) _ _)

end DerivedGeometry
