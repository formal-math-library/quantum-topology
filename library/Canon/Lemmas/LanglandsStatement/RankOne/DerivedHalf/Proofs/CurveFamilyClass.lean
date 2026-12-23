import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Connected
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.KernelClass
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.SectionClass

/-!
# Families on a curve over the path `k ⊕ k[2] → k` with constant end, not constant

On a smooth projective curve `X` over an algebraically closed field of characteristic zero the
degree class gives families on the de Rham prestack of `X` over the path `k ⊕ k[2] → k`, valued
in the affine prestack of a smooth algebra with a non-zero cotangent space at every point, that
end at the constant family of a section and are not in the component of the constant one.

## Main definitions

* `DerivedGeometry.squareZeroShiftInl`: the inclusion `C → C ⊕ N[j]`.

## Main results

* `RankOne.nontrivial_π₀_fibre_constants_curve`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint

noncomputable section

namespace DerivedGeometry

variable (k C N : Type u) [CommRing k] [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N]
  [Module C N] [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] (j : ℤ)

/-- The inclusion `C → C ⊕ N[j]`. -/
def squareZeroShiftInl : CommDGAlgCat.ofAlgebra k C ⟶ squareZeroShift k C N j :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.inlAlgHom k C N
      map_mem := fun hx =>
        ⟨fun hm => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm hx, fun _ => rfl⟩
      map_d := fun _ => map_zero (TrivSqZeroExt.inlAlgHom k C N) }

end DerivedGeometry

namespace DerivedGeometry

variable (k C N : Type u) [Field k] [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N]
  [Module C N] [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] (j : ℤ)

/-- The inclusion is a section of the projection. -/
theorem squareZeroShiftInl_comp_fst :
    squareZeroShiftInl k C N j ≫ squareZeroShiftFst k C N j = 𝟙 _ :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))

end DerivedGeometry

namespace RankOne

open LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [Algebra k H] [Algebra.Smooth k H]

/-- **Families on a curve over `k ⊕ k[2] → k` that end at a constant one and are not
constant.** -/
theorem nontrivial_π₀_fibre_constants_curve (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hH : ∀ ε : H →ₐ[k] k, Nontrivial (RingHom.ker ε).Cotangent)
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj) :
    let K := modelsCylinder (squareZeroShiftFst k k k 2)
    let q := SSet.mapπ₀ (mapOver.precomp SSet.ι₁ (rfl : SSet.ι₁ ≫ K = _)
      (mappingFibration (schemeDeRham X).obj
        (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj).hom)
    (q ⁻¹' {q (SSet.π₀.mk (sectionCylinderPoint
      (constantsSection (schemeDeRham X).obj σ) K))}).Nontrivial := by
  let p := squareZeroShiftFst k k k 2
  have hs := squareZeroShiftInl_comp_fst k k k 2
  exact Prestack.nontrivial_π₀_fibre_constants_of_cylinderMaps p
    (c := fun R _ => (0 : R)) (zeroCoordinate_map X)
    (resolvedAlgebra (CommDGAlgCat.ofAlgebra k H)) hT σ
    (fun V hV => isLocalAlong_dgPoints_schemeDeRham X hV)
    (isWeakEquivalence_toCylinderMaps (c := fun R _ => (0 : R)) (zeroCoordinate_map X) p _
      (squareZeroShift_connective k k k (by omega))
      fun i hi => (Submodule.eq_bot_iff _).2 fun _ hx =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hx)
    (exists_cylinderMaps_section_ne (c := fun R _ => (0 : R)) (zeroCoordinate_map X) p
      (squareZeroShiftInl k k k 2) hs
      (fun b => ⟨TrivSqZeroExt.inl b, rfl⟩) (mul_eq_zero_of_squareZeroShiftFst k k k 2) hH
      fun n hn h => by
        obtain ⟨s, hs⟩ := exists_π₀_sections_ne X k k (⟨0, hn⟩ : Fin n)
          (ν := (1 : k)) one_ne_zero
        have := h
        exact hs (Subsingleton.elim _ _))

end RankOne

end
