import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafExact
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Idempotents
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.Idempotents
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Acyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RootSystem

/-!
# Roots of unity of integral algebras

A homomorphism between rings over which all étale covers split induces isomorphisms of the
cohomology of roots of unity if it is bijective on idempotents. This applies to the base change of
integral algebras.

## Main results

* `isTorsionEquiv_of_isIdempotentElem`: homomorphisms that are bijective on idempotents.
* `isTorsionEquiv_includeLeft_of_isIntegral`: integral algebras.
-/

universe u v

open TensorProduct StatementNotions StatementNotions.EtaleCohomology WebsterWilliamson

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {F : Type*} [Field F] {N : ℕ} [NeZero N] (hF : (primitiveRoots N F).Nonempty)

section

variable {A B : Type u} [CommRing A] [CommRing B] (ι : F →+* A) (φ : A →+* B)
  (h : ∀ e, IsIdempotentElem e → φ e = 0 → e = 0)
  (h' : ∀ e, IsIdempotentElem e → ∃ e', IsIdempotentElem e' ∧ φ e' = e)

include hF ι h h'

/-- A ring homomorphism that is bijective on idempotents is bijective on roots of unity. -/
theorem bijective_restrictRootsOfUnity : Function.Bijective (restrictRootsOfUnity φ N) := by
  let _ : TopologicalSpace (Additive (rootsOfUnity N F)) := ⊥
  have : DiscreteTopology (Additive (rootsOfUnity N F)) := ⟨rfl⟩
  obtain ⟨h₁, h₂⟩ := comap_preimage_isClopen φ h h'
  let i : C(PrimeSpectrum B, PrimeSpectrum A) := ⟨_, PrimeSpectrum.continuous_comap φ⟩
  have hu (u : rootsOfUnity N A) : (rootsOfUnity.toFunction hF (φ.comp ι)
      (.ofMul (restrictRootsOfUnity φ N u))).toContinuousMap =
        (rootsOfUnity.toFunction hF ι (.ofMul u)).toContinuousMap.comp i :=
    ContinuousMap.ext fun P ↦ rootsOfUnity.toFunction_restrict hF ι φ (.ofMul u) P
  refine ⟨fun u v huv ↦ ?_, fun u ↦ ?_⟩
  · refine Additive.ofMul.injective ((rootsOfUnity.bijective_toFunction hF ι).1
      (LocallyConstant.toContinuousMap_injective (injective_comp_of_isClopen (i := i) h₁ ?_)))
    exact (hu u).symm.trans ((congrArg (fun w ↦ (rootsOfUnity.toFunction hF (φ.comp ι)
      (.ofMul w)).toContinuousMap) huv).trans (hu v))
  · obtain ⟨f, hf⟩ := surjective_comp_of_isClopen (i := i) h₁
      (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ hs.isOpen) fun x s hx hs ↦
        ⟨s, isClopen_discrete s, hx, subset_rfl⟩) h₂
      (rootsOfUnity.toFunction hF (φ.comp ι) (.ofMul u)).toContinuousMap
    obtain ⟨v, hv⟩ := (rootsOfUnity.bijective_toFunction hF ι).2
      ⟨f, (IsLocallyConstant.iff_continuous f).2 f.continuous⟩
    refine ⟨v.toMul, Additive.ofMul.injective ((rootsOfUnity.bijective_toFunction hF (φ.comp ι)).1
      (LocallyConstant.toContinuousMap_injective ((hu _).trans (Eq.trans ?_ hf))))⟩
    exact congrArg (ContinuousMap.comp · i) (congrArg LocallyConstant.toContinuousMap hv)

end

section

variable {A B : Type u} [CommRing A] [CommRing B] [HasEtaleSections A] [HasEtaleSections B]
  {k : Type u} [CommRing k] [Algebra k A] [Algebra k B] (J : UnitsResolution.{u, v} k)
  (ι : F →+* A) (φ : A →ₐ[k] B) (h : ∀ e, IsIdempotentElem e → φ e = 0 → e = 0)
  (h' : ∀ e, IsIdempotentElem e → ∃ e', IsIdempotentElem e' ∧ φ e' = e)

include hF ι h h'

/-- A homomorphism between rings over which all étale covers split induces isomorphisms of the
cohomology of roots of unity if it is bijective on idempotents. -/
theorem isTorsionEquiv_of_isIdempotentElem : J.IsTorsionEquiv N φ := by
  have hN : IsUnit (N : A) := by
    obtain ⟨ζ, hζ⟩ := hF
    have := ((mem_primitiveRoots (NeZero.pos N)).1 hζ).neZero'
    simpa using (isUnit_iff_ne_zero.2 (NeZero.ne (N : F))).map ι
  have hφ := bijective_restrictRootsOfUnity hF ι φ.toRingHom h h'
  refine UnitsResolution.isTorsionEquiv_of_isTorsionAcyclic (NeZero.ne N)
    (J.isTorsionAcyclic_of_hasEtaleSections (NeZero.ne N) hN)
    (J.isTorsionAcyclic_of_hasEtaleSections (NeZero.ne N) (by simpa using hN.map φ))
    (fun x hx hx' ↦ ?_) fun y hy ↦ ?_
  · have := @hφ.1 (rootsOfUnity.mkOfPowEq x hx) 1 (Subtype.ext (Units.ext
      (hx'.trans (map_one φ).symm)))
    exact congrArg (fun u : rootsOfUnity N A ↦ ((u : Aˣ) : A)) this
  · obtain ⟨u, hu⟩ := hφ.2 (rootsOfUnity.mkOfPowEq y hy)
    refine ⟨(u : Aˣ), congrArg Units.val u.2, ?_⟩
    exact congrArg (fun u : rootsOfUnity N B ↦ ((u : Bˣ) : B)) hu

end

include hF in
/-- The base change of an integral algebra along a local homomorphism between rings over which all
étale covers split induces isomorphisms of the cohomology of roots of unity if all idempotents come
from the first ring. -/
theorem isTorsionEquiv_includeLeft_of_isIntegral {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [HasEtaleSections A] [HasEtaleSections C] [Algebra A B] [Algebra.IsIntegral A B]
    [Algebra A C] [IsLocalHom (algebraMap A C)]
    (hC : ∀ c : C, IsIdempotentElem c → ∃ a : A, IsIdempotentElem a ∧ algebraMap A C a = c)
    {k : Type u} [CommRing k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    (J : UnitsResolution.{u, v} k) (ι : F →+* B) :
    J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[A] C) := by
  have := hasEtaleSections_of_isIntegral A B
  have := hasEtaleSections_of_isIntegral C (C ⊗[A] B)
  have := hasEtaleSections_of_ringEquiv (Algebra.TensorProduct.comm A C B).toRingEquiv
  obtain ⟨h, h'⟩ := isIdempotentElem_tensorProduct A C hC B
  exact isTorsionEquiv_of_isIdempotentElem hF J ι _ h h'

end ComparisonTheorems.GeometricCanonicalBasis
