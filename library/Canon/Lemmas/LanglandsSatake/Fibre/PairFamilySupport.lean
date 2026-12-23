import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLatticeSmooth
import Canon.Lemmas.LanglandsSatake.Fibre.SwappedBox
import Canon.Lemmas.LanglandsSatake.Fibre.TorsorFamilyConstant

/-!
# The supported sections of the family of pairs at a box

For a holonomic module `A` of level `N` supported on the closure of the points of loops and a
holonomic module `M` of level `a` the sections with support over the torsor of `q^! e_* fst^!` of
`(A ⊠ M)[-1]`, in the family with roots `0` and `X`, are the module `K_S` of the family of pairs
shifted by the dimension of the jets.

## Main results

* `LanglandsSatake.nonempty_familyPairTorsor_sections_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison DerivedCategory
open scoped Polynomial
open Polynomial (X)
open AlgebraicGeometry (JetAlgebra)

namespace LanglandsSatake

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line smooth_coordinates
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient standardDModuleDerived smooth_smoothVariety smooth_prodObj
  quasiCompact_prodObj

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ N).obj)}
  (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N))
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ a).obj)}
  (hM : IsHolonomicDModule M)
  {X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (eX : X₀.obj ≅ ((singleFunctor _ 0).obj (((externalProduct (ambientVariety ρ N).obj
    (ambientVariety ρ a).obj).obj A).obj M))⟦-((1 : ℕ) : ℤ)⟧)

include hG F I hA hoff hM eX in
/-- **The supported sections of the family of pairs at a box** are the module of the family,
shifted by the dimension of the jets. -/
theorem nonempty_familyPairTorsor_sections_iso :
    Nonempty ((holSupportedSections
        ((familyTorsor ρ a (N + a) N (X : k[X])).preimage (toSchemeHom (parameterFst
          (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]))).continuous)
        (familyTransfer holonomicPreservation
          (q := familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
          (e := familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N)) X₀)).obj ≅
      ((singleFunctor _ 0).obj (((pairFamilyModule ρ ((X : (k[X])[X]) ^ N)
        (rootPolynomial (X : k[X]) a)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
        (familyTorsor ρ a (N + a) N (X : k[X]))
        (externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
          (ambientVariety ρ a).obj)).obj A).obj M))⟦(jetsDimension k H (2 * a) : ℤ)⟧) := by
  have : SmoothOfRelativeDimension 1 (parameterVariety k k[X]).obj.hom :=
    smoothOfRelativeDimension_line k
  have hqs : Smooth
      (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa).hom.left :=
    smooth_familyLattice_rootPolynomial ρ (X : k[X]) (N + a) hf hfa
  have : Smooth (prodVarietyMap
      (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa)
      (ambientVariety ρ a)).hom.left :=
    MorphismProperty.of_isPullback (P := @Smooth.{u}) (isPullback_prodVarietyFst _ _ _
      (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa)) hqs
  have := smoothOfRelativeDimension_prodVarietyFst (S := parameterVariety k k[X]) 1
    (ambientVariety ρ N)
  have : Smooth (prodVarietyFst (ambientVariety ρ N) (parameterVariety k k[X])).hom.left :=
    SmoothOfRelativeDimension.smooth 1
      (prodVarietyFst (ambientVariety ρ N) (parameterVariety k k[X])).hom.left
  have := (prodVariety (ambientVariety ρ N) (parameterVariety k k[X])).property.1
  have := (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).property.1
  let N₀ : Hol.{u + 1} (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])) :=
    ⟨_, holonomicPreservation.pull
      (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa) _
      (holonomicComplexes_single _ (isHolonomicDModule_pushforward
        (familyInclusionMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
        (isHolonomicDModule_transferPullback
          (prodVarietyFst (ambientVariety ρ N) (parameterVariety k k[X])).hom hA)))⟩
  let E : Closeds
      (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.toTopCat :=
    familyTorsor ρ a (N + a) N (X : k[X])
  have hz := isZero_homology_torsorLift hG ρ F a hf hfa I E rfl hA hoff
  have : (holSupportedSections E N₀).obj.IsGE (-(jetsDimension k H (2 * a) : ℤ)) :=
    (isGE_iff _ _).2 fun m hm => hz m (by omega)
  have : (holSupportedSections E N₀).obj.IsLE (-(jetsDimension k H (2 * a) : ℤ)) :=
    (isLE_iff _ _).2 fun m hm => hz m (by omega)
  obtain ⟨eL⟩ := nonempty_iso_single_homology (holSupportedSections E N₀).obj
    (-(jetsDimension k H (2 * a) : ℤ))
  exact nonempty_supportedSections_familyTransfer_box_single_iso holonomicPreservation I hM
    (q := familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa)
    (e := familyInclusionMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
    (ObjectProperty.hom_ext _ (prod.lift_snd _ _))
    (ObjectProperty.hom_ext _ (familyActHom_snd ρ _ _)) rfl rfl 1 hA eX N₀ (Iso.refl _) E eL

end LanglandsSatake

end
