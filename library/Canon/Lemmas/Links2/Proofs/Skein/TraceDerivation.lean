import Canon.Lemmas.Links2.Proofs.Skein.CoefficientChange
import Canon.Lemmas.Links2.Proofs.Skein.StackingProduct
import Canon.Other.Proofs.Lemmas.Skein.Derivation.TraceFunctions
import Canon.Published2.PoissonCentre

/-!
# Derivations of trace functions as Hamiltonian derivations

At a root of unity `ζ` the threading of a curve is central in the skein algebra. Commutators with it
over the dual numbers, divided by the infinitesimal, give a derivation of the coordinate ring of the
character variety. It is the Hamiltonian derivation of the threaded curve.

## Main results

* `Published2.Links.SkeinAlgebra.isTraceDerivation_iff`
-/

open Polynomial
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Published2.Links.SkeinAlgebra

open Published2.PoissonCentre

/-- Isomorphisms of algebras that commute with the reductions carry Hamiltonian derivations to
Hamiltonian derivations. -/
theorem isHamiltonianDerivation_iff {R B A B' A' Z : Type*} [CommRing R] [Ring B] [Algebra R B]
    [Ring A] [Ring B'] [Algebra R B'] [Ring A'] [CommRing Z] {π : B →+* A} {π' : B' →+* A'}
    (e : B ≃ₐ[R] B') (e' : A ≃+* A') (h : ∀ x, π' (e x) = e' (π x)) {r : R} {f : Z →+* A} {z : B}
    {δ : Z → Z} :
    IsHamiltonianDerivation π r f z δ ↔
      IsHamiltonianDerivation π' r (e'.toRingHom.comp f) (e z) δ := by
  refine ⟨fun H b x hx => ?_, fun H b x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨c, hc, hc'⟩ := H b x (e'.injective ((h x).symm.trans hx))
    exact ⟨e c, by rw [← map_mul, ← map_mul, ← map_sub, hc, map_smul],
      (h c).trans (congrArg e' hc')⟩
  · obtain ⟨c, hc, hc'⟩ := H b (e x) ((h x).trans (congrArg e' hx))
    obtain ⟨c, rfl⟩ := e.surjective c
    refine ⟨c, e.injective ?_, e'.injective ((h c).symm.trans hc')⟩
    rw [map_smul, ← hc, map_sub, map_mul, map_mul]

/-- The complex numbers are an algebra over the dual numbers, in which the infinitesimal is zero. -/
local instance : Algebra (DualNumber ℂ) ℂ :=
  (TrivSqZeroExt.fstHom ℂ ℂ ℂ : DualNumber ℂ →+* ℂ).toAlgebra

/-- The deformation of a unit over the dual numbers lies over the unit. -/
theorem algebraMap_dualUnit (ζ : ℂˣ) :
    algebraMap (DualNumber ℂ) ℂ (Canon.SkeinAlgebra.dualUnit ζ : DualNumber ℂ) = ζ :=
  congrArg Units.val (Canon.SkeinAlgebra.map_fst_dualUnit ζ)

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {o : Canon.ManifoldOrientation (𝓡 2) F} {N : ℕ} {ζ : ℂˣ} (hζN : (ζ : ℂ) ^ N = 1)
  [Module.Free (DualNumber ℂ)
    (Canon.SkeinAlgebra o (DualNumber ℂ) (Canon.SkeinAlgebra.dualUnit ζ))]
  {x : F} (f : Canon.CharacterVariety.coordinateRing (FundamentalGroup F x) →ₐ[ℂ]
    Canon.SkeinAlgebra o ℂ ζ)

open Canon.SkeinAlgebra in
/-- A derivation of the coordinate ring comes from the commutators with a threaded curve over the
dual numbers exactly when it is the Hamiltonian derivation of that curve. -/
theorem isTraceDerivation_iff_reduction (γ : Canon.SimpleClosedCurve (𝓡 2) F)
    (δ : Derivation ℂ (Canon.CharacterVariety.coordinateRing (FundamentalGroup F x))
      (Canon.CharacterVariety.coordinateRing (FundamentalGroup F x))) :
    IsTraceDerivation hζN f γ δ ↔ IsHamiltonianDerivation (reduction o ζ)
      (DualNumber.eps : DualNumber ℂ) f.toRingHom
      (aeval (γ.skein o (DualNumber ℂ) (dualUnit ζ)) (Chebyshev.C (DualNumber ℂ) (N : ℤ))) δ := by
  have E := isFirstOrderExtension_dualNumber (o := o) ζ
  have hz := commute_map_aeval_chebyshev (o := o) finrank_euclideanSpace_fin hζN γ
  refine ⟨fun H b w hw => ?_, fun H b => ?_⟩
  · obtain ⟨c, hc⟩ := E.exists_commutator hz w
    exact ⟨c, hc.trans (Algebra.smul_def _ _).symm,
      (E.derivation_map hz hc).symm.trans ((congrArg (E.derivation hz) hw).trans (H b))⟩
  · obtain ⟨w, hw⟩ := E.surjective (f b)
    obtain ⟨c, hc, hc'⟩ := H b w hw
    exact (congrArg (E.derivation hz) hw.symm).trans
      ((E.derivation_map hz (hc.trans (Algebra.smul_def _ _))).trans hc')

variable [SecondCountableTopology F]

open Canon.SkeinAlgebra in
/-- **The derivation of a threaded curve** on the coordinate ring of the character variety is its
Hamiltonian derivation in the skein algebra over the dual numbers, for every surface without
boundary and every root of unity at which the skein algebra is free. -/
theorem isTraceDerivation_iff (γ : Canon.SimpleClosedCurve (𝓡 2) F)
    (δ : Derivation ℂ (Canon.CharacterVariety.coordinateRing (FundamentalGroup F x))
      (Canon.CharacterVariety.coordinateRing (FundamentalGroup F x))) :
    IsTraceDerivation hζN f γ δ ↔ IsHamiltonianDerivation
      ((SkeinCoefficients.algEquiv (Manifold.Orientation.ofOther o)
        (algebraMap_dualUnit ζ)).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
      (DualNumber.eps : DualNumber ℂ)
      ((kauffmanBracketEquiv o finrank_euclideanSpace_fin ℂ ζ).toRingEquiv.toRingHom.comp
        f.toRingHom)
      (aeval (kauffmanBracketEquiv o finrank_euclideanSpace_fin (DualNumber ℂ) (dualUnit ζ)
        (γ.skein o (DualNumber ℂ) (dualUnit ζ))) (Chebyshev.C (DualNumber ℂ) (N : ℤ))) δ := by
  refine (isTraceDerivation_iff_reduction hζN f γ δ).trans ((isHamiltonianDerivation_iff
    (π' := (SkeinCoefficients.algEquiv (Manifold.Orientation.ofOther o)
      (algebraMap_dualUnit ζ)).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
    (kauffmanBracketEquiv o finrank_euclideanSpace_fin (DualNumber ℂ) (dualUnit ζ))
    (kauffmanBracketEquiv o finrank_euclideanSpace_fin ℂ ζ).toRingEquiv fun y =>
      (SkeinBoundary.algebraEquiv_coeffRingHom (Manifold.Orientation.ofOther o)
        (algebraMap_dualUnit ζ) finrank_euclideanSpace_fin y).symm).trans ?_)
  exact iff_of_eq (congrArg (fun z => IsHamiltonianDerivation _ _ _ z _)
    (aeval_algHom_apply (kauffmanBracketEquiv o finrank_euclideanSpace_fin (DualNumber ℂ)
      (dualUnit ζ)).toAlgHom _ _).symm)

end Published2.Links.SkeinAlgebra
