import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.PermutationAction
import Canon.Lemmas.Subfactor.TensorJonesTower

/-!
# Local algebras in the infinite tensor power of a matrix algebra

The algebraic infinite tensor power of the `n × n` matrices is embedded in every official
quasi-local algebra with `n` levels at the sites `0, 1, 2, …`. The embedding carries the local
algebra of a finite set of sites, and in particular the level `k` of the tower of the proofs, the
matrices on the sites `0, …, k - 1`, onto the official algebra of this set of sites.

## Main results

* `Published2.Links.TensorTower.map_loc`: local algebras of finite sets of sites.
* `Published2.Links.TensorTower.map_matrixLevel`: the levels of the tower.
-/

open Quantum.Lattice Published2.Links.SmallIndexSubfactors

namespace Published2.Links.TensorTower

open _root_.TensorTower

variable {n : ℕ} {A : Type*} [CStarAlgebra A] {κ : ∀ X : Finset ℕ, VolumeOp (fun _ ↦ n) X →⋆ₐ[ℂ] A}

/-- In every quasi-local algebra with `n` levels at the sites `0, 1, 2, …` the matrices on a finite
set of sites form the official algebra of this set. -/
theorem map_loc (hκ : IsQuasiLocalAlgebra (fun _ ↦ n) κ) (T : Finset ℕ) :
    (loc n T).map (localEmbedding hκ) = hκ.regionAlgebra T := by
  have hmem (a : VolumeOp (fun _ ↦ n) T) : κ T a ∈ (loc n T).map (localEmbedding hκ) :=
    ⟨of T ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a), of_mem_loc _, by
      change localEmbedding hκ _ = _
      rw [localEmbedding_of, StarAlgEquiv.apply_symm_apply]⟩
  refine le_antisymm ?_ (hκ.regionAlgebra_le ?_ fun X hX a ↦ ?_)
  · rintro - ⟨-, ⟨x, rfl⟩, rfl⟩
    exact hκ.apply_mem_regionAlgebra subset_rfl _
  · let L : Loc n T →ₗ[ℂ] A := ((localEmbedding hκ).comp (of T)).toAlgHom.toLinearMap
    have hL : ((loc n T).map (localEmbedding hκ) : Set A) = LinearMap.range L := by
      ext x
      constructor
      · rintro ⟨-, ⟨y, rfl⟩, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [hL]
    exact Submodule.closed_of_finiteDimensional _
  · rw [← hκ.apply_includeOp (Finset.coe_subset.1 hX) a]
    exact hmem _

/-- In every quasi-local algebra with `n` levels at the sites `0, 1, 2, …` the level `k` of the
tower is the official algebra of the sites less than `k`. -/
theorem map_matrixLevel (hκ : IsQuasiLocalAlgebra (fun _ ↦ n) κ) (k : ℕ) :
    (level n k).map (localEmbedding hκ) = hκ.regionAlgebra (Set.Iio k) := by
  rw [level, map_loc, Finset.coe_range]

end Published2.Links.TensorTower
