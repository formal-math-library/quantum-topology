import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Germs
import Canon.Published2.LocallyZero

/-!
# Locally zero cochains and cochains that vanish in a subset

The proofs on germs of singular cochains take cochains to be functions of the continuous maps from
the standard simplex.  A function of the official singular simplices is locally zero, or vanishes on
the simplices in a subset, exactly when the same function of continuous maps does.

## Main results

* `Published2.Links.SingularCohomology.mem_locallyZeroCochains_iff`
* `Published2.Links.SingularCohomology.mem_relativeSingularCochains_iff_zeroWithin`
-/

open AlgebraicTopology CategoryTheory Set Simplicial

namespace Published2.Links.SingularCohomology

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R] {n : ℕ}

/-- A cochain is locally zero near `K` along `f` in the official sense exactly when the same
function of continuous maps is in the sense of the proofs. -/
theorem mem_locallyZeroCochains_iff {f : C(Y, X)} {K : Set X} (φ : singularCochain Y R n) :
    φ ∈ LocallyZero.locallyZeroCochains R R f K n ↔
      (fun σ => φ (SingularSimplex.ofMap σ)) ∈ Canon.locallyZero R f K n := by
  refine forall₂_congr fun x _ => exists_congr fun U => and_congr_right fun _ => ?_
  rw [mem_relativeCochains_iff_forall]
  refine ⟨fun h σ hσ => h _ fun s => ?_, fun h σ hσ => ?_⟩
  · rw [SingularSimplex.toMap_ofMap]
    exact hσ ⟨s, rfl⟩
  · rw [← SingularSimplex.ofMap_toMap σ]
    exact h _ (range_subset_iff.2 hσ)

/-- A cochain is officially a cochain relative to the subset `S` exactly when the same function of
continuous maps vanishes on the simplices within `S`. -/
theorem mem_relativeSingularCochains_iff_zeroWithin {S : Set Y}
    (φ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ → R) :
    φ ∈ relativeSingularCochains R R (TopCat.of Y) {S} n ↔
      (fun σ => φ (SingularSimplex.ofMap σ)) ∈ Canon.zeroWithin R S n := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply, mem_singleton_iff, exists_eq_left]
  refine ⟨fun h σ hσ => h _ (by rwa [SingularSimplex.ofMap, Equiv.apply_symm_apply]),
    fun h σ hσ => ?_⟩
  exact (congrArg φ (SingularSimplex.ofMap_toMap σ)).symm.trans (h (SingularSimplex.toMap σ) hσ)

end Published2.Links.SingularCohomology
