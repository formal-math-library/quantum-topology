import Canon.Lemmas.ClassicalLanglands.FppfPoints
import Canon.Lemmas.FurtherNotions.LoopTests.EtaleLoops

/-!
# Rational points of the affine Grassmannian come from loops

For a smooth affine group over an algebraically closed field an étale covering of a point has a
rational point, so every rational point of the affine Grassmannian is the coset of a loop.

## Main results

* `AlgebraicGeometry.cosetToTorsorGrassmannian_surjective`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra

namespace AlgebraicGeometry

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- **Over an algebraically closed field every rational point is a coset of loops.** -/
theorem cosetToTorsorGrassmannian_surjective :
    Function.Surjective ((cosetToTorsorGrassmannian k H).app (CommAlgCat.of k k)) := by
  intro c
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨S, φ, g, hφ, hflat, hg⟩ := FurtherNotions.LoopTests.exists_etale_map_eq_coset _ c
  obtain ⟨q, hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hflat).2 ⊥
  obtain ⟨π, hπ⟩ := exists_algHom_of_mem_range φ.hom hφ.finitePresentation (AlgHom.id k k) q
    ((congrArg PrimeSpectrum.asIdeal hq).trans
      ((RingHom.injective_iff_ker_eq_bot (RingHom.id k)).1 Function.injective_id).symm)
  refine ⟨ULift.up (AffineGrassmannian.ofLoop k H k
    ((loopGroupPresheaf k H).map (CommAlgCat.ofHom π) g)), ?_⟩
  refine (map_loopTorsorClass k H (CommAlgCat.ofHom π) g).symm.trans
    ((congrArg ((torsorGrassmannian _).map (CommAlgCat.ofHom π)) hg.symm).trans ?_)
  have h := congr($((torsorGrassmannian ((Spec (.of H)).asOver
    (Spec (CommRingCat.of k)))).map_comp φ (CommAlgCat.ofHom π)) c)
  rw [show φ ≫ CommAlgCat.ofHom π = 𝟙 (CommAlgCat.of k k) from CommAlgCat.hom_ext hπ,
    CategoryTheory.Functor.map_id] at h
  exact h.symm

end AlgebraicGeometry
