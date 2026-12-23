import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex
import Canon.Lemmas.GeometricCanonicalBasis.Support
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Constructible complexes and rational points

On a scheme of finite type over an algebraically closed field, a constructible complex is zero if it
is zero at all rational points. So a morphism of constructible complexes is invertible if it is so
at all rational points.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] {S : Scheme.{u}}
  (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]

/-- A nonempty scheme that is locally of finite type over an algebraically closed field has a
rational point. -/
theorem exists_rationalPoint [Nonempty S] : ∃ i : Spec (.of k) ⟶ S, i ≫ s = 𝟙 _ := by
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := S))
    isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint s x hx, pointOfClosedPoint_comp s x hx⟩

variable [QuasiCompact s]

/-- A constructible sheaf is zero if it is zero at all rational points. -/
theorem AdicSheaf.IsConstructible.isZero_of_point {F : AdicSheaf ℓ S} (hF : F.IsConstructible)
    (h : ∀ i : Spec (.of k) ⟶ S, i ≫ s = 𝟙 _ → IsZero ((AdicSheaf.pullback ℓ i).obj F)) :
    IsZero F := by
  have := isNoetherian_of_finiteType s
  obtain ⟨ι, hι, Z, i, hi, hZ, hc, hF, -⟩ := exists_stratification hF hF
  have (j : ι) : NoetherianSpace (Z j) := (i j).isEmbedding.isInducing.noetherianSpace
  refine isZero_of_finite i hc fun j ↦ ?_
  obtain ⟨x, hx⟩ := exists_rationalPoint (i j ≫ s)
  exact (hF j).isZero_of_isZero_pullback x
    ((isZero_pullback_comp_iff _ _).1 (h _ ((Category.assoc _ _ _).trans hx)))

/-- A constructible complex is zero if it is zero at all rational points. -/
theorem AdicComplex.IsConstructible.isZero_of_point {K : AdicComplex ℓ S} (hK : K.IsConstructible)
    (h : ∀ i : Spec (.of k) ⟶ S, i ≫ s = 𝟙 _ → IsZero ((AdicComplex.pullback ℓ i).obj K)) :
    IsZero K :=
  (plus_isZero_iff _).2 fun n ↦ AdicSheaf.IsConstructible.isZero_of_point s (hK.2 n) fun i hi ↦
    (Functor.map_isZero (Plus.homologyFunctor _ n) (h i hi)).of_iso
      ((AdicComplex.pullbackHomologyIso ℓ i n).symm.app K)

/-- A morphism of constructible complexes is invertible if it is so at all rational points. -/
theorem isIso_of_point {K L : AdicComplex ℓ S} (hK : K.IsConstructible) (hL : L.IsConstructible)
    {f : K ⟶ L}
    (h : ∀ i : Spec (.of k) ⟶ S, i ≫ s = 𝟙 _ → IsIso ((AdicComplex.pullback ℓ i).map f)) :
    IsIso f := by
  have := isNoetherian_of_finiteType s
  obtain ⟨N, a, b, hN⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hN).1 (AdicComplex.IsConstructible.isZero_of_point s
    (ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hN hK hL) fun i hi ↦ ?_)
  exact (Triangle.isZero₃_iff_isIso₁ _ ((AdicComplex.pullback ℓ i).map_distinguished _ hN)).2
    (h i hi)

end ComparisonTheorems.GeometricCanonicalBasis
