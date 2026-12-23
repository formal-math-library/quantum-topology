/-
Roots of determinant bundles for a product of groups.
-/
import Canon.Lemmas.FurtherNotions.DeterminantRoot
import Canon.Lemmas.FurtherProofs.BundleProducts.Determinants
import Canon.Lemmas.FurtherProofs.BundleProducts.External
import Canon.Lemmas.FurtherProofs.BundleProducts.Factors

/-!
# Roots of determinant bundles for a product of groups

The external product of roots of determinant bundles for several groups is one for the product of
the groups: powers of it and determinant line bundles are compared on the bundles of each factor.

## Main results

* `ClassicalLanglands.Bun.isDeterminantRoot_externalProduct`
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open StatementNotions StackModule

namespace ClassicalLanglands.Bun

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}

/-- **The external product of roots of determinant bundles** is one. -/
theorem isDeterminantRoot_externalProduct [IsSmoothProjectiveCurve C.hom] {A : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] {r : ℕ} {H : Fin r → Type u} [∀ j, CommRing (H j)]
    [∀ j, HopfAlgebra k (H j)] [∀ j, Algebra.FiniteType k (H j)]
    {p : ∀ j, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of (H j))).asOver (Spec (CommRingCat.of k))} [∀ j, IsMonHom (p j)]
    (hp : IsLimit (Fan.mk _ p)) {i : ∀ j, A →ₐc[k] H j}
    (hi : ∀ j, algHomEquivSpec (i j : A →ₐ[k] H j) ≫ p j = 𝟙 _)
    (hi' : ∀ j l, l ≠ j → algHomEquivSpec (i j : A →ₐ[k] H j) ≫ p l = toUnit _ ≫ MonObj.one)
    (hc : ∀ j, IsCoveredByAffineSpaces (toBase : Bun C _ ⥤ _) (trivialPoint C
      ((Spec (CommRingCat.of (H j))).asOver (Spec (CommRingCat.of k)))))
    {b : LinearMap.BilinForm k (PointDerivation k A)} {N : ∀ j, StackModule (toBase (C := C)
      (G := (Spec (CommRingCat.of (H j))).asOver (Spec (CommRingCat.of k))))}
    (hN : ∀ j, FurtherNotions.IsDeterminantRoot C (b.compl₁₂ (PointDerivation.map (i j) : _ →ₗ[k] _)
      (PointDerivation.map (i j) : _ →ₗ[k] _)) (N j)) :
    FurtherNotions.IsDeterminantRoot C b (externalProduct p N) := by
  have (j : Fin r) : IsMonHom (algHomEquivSpec (i j : A →ₐ[k] H j)) :=
    ((bialgSpec (.of k)).map (CommBialgCat.ofHom (i j)).op).isMonHom_hom
  have hL := isLineBundle_externalProduct (p := p) fun j ↦ (hN j).1
  refine ⟨hL, fun V m hV ↦ ?_⟩
  have hO := (isLocallyFreeOfRank_one_structureModule C.left).isVectorBundle
  have hD := isLineBundle_normalisedDet V hO
  refine nonempty_iso_const_of_factors hp hi hi' hc ((hL.tensorPow m).tensor hD) fun j ↦ ?_
  have hj := (hN j).2 (V.restrict (i j).toCoalgHom) m (by
    ext ξ η
    rw [FDComod.traceForm_restrict, hV]
    rfl)
  have hNj := (hN j).1
  have hDj := isLineBundle_normalisedDet (V.restrict (i j).toCoalgHom) hO
  have hc := isLocallyFreeOfRank_one_structureModule (Spec (CommRingCat.of k))
  refine ((((hL.tensorPow m).tensor hD).pullbackAlong _ _).class_eq_iff
    (isLineBundle_const toBase hc)).1 ((class_pullbackAlong_tensor _ (hL.tensorPow m) hD).trans ?_)
  refine (congrArg₂ (· * ·) ((class_pullbackAlong_tensorPow _ hL m).trans (congrArg (· ^ m)
    (((hL.pullbackAlong _ _).class_eq_iff hNj).2 (nonempty_pullbackAlong_externalProduct
      (fun j ↦ (hN j).1) (hi j) (hi' j))))) (((hD.pullbackAlong _ _).class_eq_iff hDj).2
        (nonempty_pullbackAlong_normalisedDet (i j) V hO))).trans ?_
  refine Eq.trans ?_ ((((hNj.tensorPow m).tensor hDj).class_eq_iff (isLineBundle_const _ hc)).2 hj)
  rw [IsLineBundle.class_eq_mul ((hNj.tensorPow m).tensor hDj) (hNj.tensorPow m) hDj (Iso.refl _),
    hNj.class_tensorPow]

end ClassicalLanglands.Bun
