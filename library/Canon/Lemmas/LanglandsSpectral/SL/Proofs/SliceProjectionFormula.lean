import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SlicePushforward
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Canon.Lemmas.InfinityCat.Operators.ProjectionPointwise

/-!
# The projection formula over the source of a left fibration

Let `π : Z ⟶ Y` be a left fibration on points and `f : X ⟶ Y` a map of perfect Artin stacks.
Pushforward from the fibre product to `Z` commutes with restriction to the slices under the points
of `Z`, over which it satisfies the projection formula as these are affine.  So it satisfies the
projection formula.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, proof of Proposition 3.10.

## Main results

* `LanglandsSpectral.isIso_projectionMap_fst_of_leftFibration`: the formula.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Z : Prestack k} (f : X ⟶ Y)
  (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y) (π : Z ⟶ Y)
  (hπl : leftFibrations (dgPointsMap π))

include hX hY hπl in
/-- Over a slice under a point the exchange map is invertible and the projection formula
holds. -/
theorem exists_exchange_projection_slice (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
    {G : underlyingQCat (qcohMonoidal hq (fibreProduct π f)) ⟶ underlyingQCat (qcohMonoidal hq Z)}
    (adj : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst π f)) G) :
    let t := pointSlice.toBase Z z.1.1
    ∃ G', ∃ adj' : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst (t ≫ π) f)) G',
      IsExchangeEquivalence adj adj' (qcatPullback hq t)
          (qcatPullback hq (fibreProduct.mapLeft (g := f) t (rfl : t ≫ π = t ≫ π)))
          (CartesianMonoidalCategory.fst _ Δ[1] ≫
            (qcatPullback hq t ≫ qcatPullback hq (fibreProduct.fst (t ≫ π) f)).hom) ∧
        SatisfiesProjectionFormula
          (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst (t ≫ π) f)) adj' := by
  intro t
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have := quasicategory_dgPoints Z
  have := quasicategory_dgPoints (pointSlice Z z.1.1)
  obtain ⟨⟨G', adj', hG'⟩, -⟩ := exists_pushforward_slice hq f hX hY π hπl z
  obtain ⟨w, hsq⟩ := exists_fibreProduct_slice t π f
  have hQ : underlyingPullback (fibreProduct.fst π f) ≫
      underlyingPullback (fibreProduct.mapLeft (g := f) t (rfl : t ≫ π = t ≫ π)) =
      underlyingPullback t ≫ underlyingPullback (fibreProduct.fst (t ≫ π) f) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  refine ⟨G', adj', Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
    (qcatPullback hq t)
    (qcatPullback hq (fibreProduct.mapLeft (g := f) t (rfl : t ≫ π = t ≫ π))) hQ
    (fun y => isStronglyFinal_mapSquare_counitObject hq.1 (fibreProduct.fst π f) rfl
      (hq.1.of_isPullback isPullback_moduleOneProj)
      (hasPointwisePushforward_fst_of_leftFibration hq f hX hY π hπl)
      adj (pointSlice.leftFibrations_dgPointsMap Z _) hsq hQ y), ?_⟩
  exact satisfiesProjectionFormula_underlyingPullback_of_affine hq
    (pointSlice.isEquivalence_underlyingEvaluation Z z (isEquivalence_toAnimated k) hq.1)
    (fibreProduct.fst (t ≫ π) f) adj' hG'

include hX hY hπl in
/-- **The projection formula for pushforward to the source of a left fibration.** -/
theorem isIso_projectionMap_fst_of_leftFibration {Γ}
    (adjC : colourPullback hq (fibreProduct.fst π f) ⊣ Γ) (B A) :
    IsIso (adjC.projectionMap B A) := by
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_fst hq f hX hY π hπl
  let t := fun z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => pointSlice.toBase Z z.1.1
  exact Operators.isIso_projectionMap_of_pointwise (Y := qcohMonoidal hq Z)
    (X₁ := qcohMonoidal hq (fibreProduct π f))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst π f))
    (ι := (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
    (C' := fun z => qcohMonoidal hq (pointSlice Z z.1.1))
    (D' := fun z => qcohMonoidal hq (fibreProduct (t z ≫ π) f))
    (fun z => isSymmetricMonoidalFunctor_pullback hq (t z))
    (fun z => isSymmetricMonoidalFunctor_pullback hq
      (fibreProduct.mapLeft (g := f) (t z) (rfl : t z ≫ π = t z ≫ π)))
    (fun z => isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst (t z ≫ π) f)) adj
    (fun z => by rw [← pullback_comp, ← pullback_comp, (exists_fibreProduct_slice (t z) π f).1])
    (fun {M N} d hd => isIso_of_forall_pullback hq t (fun z => ⟨z,
      pointSlice.identityDGPoint Z z, pointSlice.dgPointsMap_identityDGPoint Z z⟩) d hd)
    (fun z => exists_exchange_projection_slice hq f hX hY π hπl z adj) adjC B A

end LanglandsSpectral
