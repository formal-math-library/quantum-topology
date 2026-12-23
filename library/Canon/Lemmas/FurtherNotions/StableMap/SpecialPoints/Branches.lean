import Canon.Lemmas.FurtherNotions.StableMap.ChartJets
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.BranchRings
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The branches at a point of a nodal curve

At a closed point of a curve with at most nodes there are two maps of the local ring to discrete
valuation rings, the two branches at a node. A quotient of functions that has the same value on both
branches is a function.

## Main results

* `FurtherNotions.StableMap.exists_isBranches`
-/

open CategoryTheory AlgebraicGeometry IsLocalRing

noncomputable section

namespace FurtherNotions.StableMap

/-- The branches of a local ring with an étale algebra that is étale over the union of the axes. -/
theorem hasBranches_localization {R B : Type} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] [CommRing B] [Algebra ℂ B] {f : R →ₐ[ℂ] B} {g : AxesRing →ₐ[ℂ] B}
    {y : Ideal B} [y.IsPrime] (hf : f.toRingHom.Etale) (hg : g.toRingHom.Etale) {P : Ideal R}
    [P.IsMaximal] (hP : y.comap f = P) : HasBranches (Localization.AtPrime P) := by
  algebraize [f.toRingHom, g.toRingHom]
  have : y.LiesOver P := ⟨hP.symm⟩
  let := Localization.AtPrime.algebraOfLiesOver P y
  have : IsScalarTower ℂ R B := .of_algebraMap_eq fun c => (f.commutes c).symm
  have hB : Algebra.FiniteType R B := inferInstance
  have : Algebra.FiniteType ℂ B := .trans ‹_› hB
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have : Algebra.FiniteType ℂ P.ResidueField :=
    .of_surjective (IsScalarTower.toAlgHom ℂ R P.ResidueField) P.algebraMap_residueField_surjective
  have : Module.Finite ℂ P.ResidueField := finite_of_finite_type_of_isJacobsonRing ℂ P.ResidueField
  have : Module.Finite ℂ y.ResidueField := .trans P.ResidueField _
  have hc (z : Localization.AtPrime y) :
      ∃ c : ℂ, z - algebraMap ℂ _ c ∈ maximalIdeal (Localization.AtPrime y) := by
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)
      (K := y.ResidueField)).2 (residue _ z)
    exact ⟨c, Ideal.Quotient.eq.1 hc.symm⟩
  let φ : AxesRing →ₐ[ℂ] Localization.AtPrime y := (IsScalarTower.toAlgHom ℂ B _).comp g
  have hφ : φ.toRingHom = algebraMap AxesRing (Localization.AtPrime y) := rfl
  obtain ⟨V, _, _, _, r, hr⟩ := hasBranches_of_axes (φ := φ)
    (by
      rw [hφ, RingHom.flat_algebraMap_iff]
      exact .trans AxesRing B _)
    (by
      let Q := y.under AxesRing
      let := Localization.AtPrime.algebraOfLiesOver Q y
      have h := ((Algebra.isUnramifiedAt_iff_map_eq AxesRing Q y).1 inferInstance).2
      have h' : (maximalIdeal (Localization.AtPrime y)).comap φ = Q :=
        congrArg (Ideal.comap (algebraMap AxesRing B))
          (Localization.AtPrime.under_maximalIdeal (I := y))
      rw [h']
      exact h) hc
  refine ⟨V, _, _, _, _, hr.comp (f := algebraMap (Localization.AtPrime P) _)
    (RingHom.flat_algebraMap_iff.2 inferInstance) ?_ fun s => ?_⟩
  · have : Algebra.EssFiniteType (Localization.AtPrime P) (Localization.AtPrime y) := .of_comp R _ _
    exact Algebra.FormallyUnramified.map_maximalIdeal
  · obtain ⟨c, hc⟩ := hc s
    refine ⟨algebraMap ℂ _ c, ?_⟩
    rwa [← IsScalarTower.algebraMap_apply ℂ (Localization.AtPrime P)]

/-- **The branches at a closed point** with an étale chart to the union of the axes. -/
theorem exists_isBranches {C : Scheme.{0}} {p : C ⟶ Spec (.of ℂ)} [LocallyOfFiniteType p] {x : C}
    (hx : HasAxesChart p x) (hcl : IsClosed {x}) : HasBranches (C.presheaf.stalk x) := by
  obtain ⟨R, i, _, y, rfl⟩ := C.exists_Spec_apply_eq x
  obtain ⟨k, hk⟩ := Spec.map_surjective (i ≫ p)
  let := k.hom.toAlgebra
  have h : HasAxesChart (Spec.map k) y := hk ▸ hx.comap i
  have : Algebra.FiniteType ℂ R := by
    have : LocallyOfFiniteType (Spec.map k) := hk ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).1 (by
    have := hcl.preimage i.continuous
    rwa [← Set.image_singleton, Set.preimage_image_eq _ i.isOpenEmbedding.injective] at this)
  obtain ⟨B, _, _, f, g, z, hf, hg, _, hz⟩ := exists_etale_of_chart h
  obtain ⟨V, _, _, _, r, hr⟩ := hasBranches_localization hf hg hz
  let e := i.stalkMap y ≫ (Spec.stalkIso R y).hom
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e
  exact ⟨V, _, _, _, _, hr.comp (.of_bijective he) (map_maximalIdeal_of_surjective _ he.2)
    fun s => (he.2 s).imp fun c hc => by simp [hc]⟩

end FurtherNotions.StableMap
