import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.FurtherTheory.CraneYetter.ProjectivePlaneSquares
import Canon.Lemmas.RelativeCohomology.Forget

/-!
# The second Steenrod square of the complex projective plane

The square `Sq²` takes every nonzero class of degree two of the complex projective plane relative
to a point, with coefficients modulo two, to a nonzero class.
-/

open AlgebraicTopology Kirby
open scoped Manifold

namespace FurtherProofs.ReflectionComparison

/-- The square `Sq²` of a nonzero class of degree two of the projective plane is not zero. -/
theorem steenrodSq_two_projectivePlane_ne_zero (p : ProjectivePlane)
    {c : relativeCohomology (ZMod 2) ProjectivePlane (ZMod 2) {p} 2} (hc : c ≠ 0) :
    steenrodSq 2 {p} (n := 2) (m := 4) rfl c ≠ 0 := by
  intro h
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [steenrodSq_self, relativeCohomology.mk_eq_zero_iff] at h
  obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 h
  change _ = cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ.1 φ.1 at hη
  obtain ⟨v, hv⟩ := FurtherTheory.ProjectivePlaneSquare.exists_lineValue.{0} (ZMod 2)
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    ProjectivePlane.orientation (n := 4) finrank_euclideanSpace_fin
  let ψ : singularCocyclesB ℤ ProjectivePlane (ZMod 2) 2 :=
    ⟨φ.1, mem_singularCocycles_iff.2 (mem_singularCocycles_iff.1 φ.2.2)⟩
  have h1 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ.1 φ.1) z = 0 := by
    rw [← hη, linearCombination_singularCoboundary_eq (R := ZMod 2)]
    exact (congrArg _ hz.boundary_eq_zero).trans (map_zero _)
  have h2 : v (Submodule.Quotient.mk ψ) = 0 :=
    mul_self_eq_zero.1 ((hv z hz (LinearMap.mul ℤ (ZMod 2)) ψ).symm.trans h1)
  have h3 : v (Submodule.Quotient.mk 0) = 0 := by
    refine mul_self_eq_zero.1 ((hv z hz (LinearMap.mul ℤ (ZMod 2)) 0).symm.trans ?_)
    exact (congrArg (fun f => Finsupp.linearCombination ℤ f z) (map_zero _)).trans
      (by rw [Finsupp.linearCombination_zero, LinearMap.zero_apply])
  obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1
    (singularCohomologyB.mk_eq_zero_iff.1 (v.injective (h2.trans h3.symm)))
  have hpt : ∀ m, m ≠ 0 → Subsingleton (singularCohomologyB (ZMod 2) ({p} : Set ProjectivePlane)
      (ZMod 2) m) := fun m hm => subsingleton_singularCohomology_of_subsingleton (ZMod 2) _ _ hm
  have := hpt 1 one_ne_zero
  have := hpt (1 + 1) two_ne_zero
  refine hc ((relativeCohomology.forget_bijective_of_subsingleton (ZMod 2) (ZMod 2)
    (S := {p}) (n := 1)).1 ?_)
  rw [map_zero]
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨ζ, hζ⟩)

end FurtherProofs.ReflectionComparison
