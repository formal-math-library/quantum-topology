import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.PermutationAction
import Canon.Lemmas.SmallIndexSubfactors.GroupModel.KernelTower
import Canon.Published2.SpinModel

/-!
# The tower of a spin model in the infinite tensor power

The proofs about group–subgroup subfactors build the tower `ℂ ⊆ Δ ⊆ Mₙ ⊆ Mₙ ⊗ Δ ⊆ ⋯` of a spin model
in the algebraic infinite tensor power of the `n × n` matrices. The embedding of this tensor power
in a quasi-local algebra with `n` levels at each site sends its levels and its Jones projections to
the official ones.

## Main results

* `Published2.Links.SmallIndexSubfactors.map_kernelLevel`: the levels agree.
* `Published2.Links.SmallIndexSubfactors.localEmbedding_meanProj`,
  `Published2.Links.SmallIndexSubfactors.localEmbedding_diagProj`,
  `Published2.Links.SmallIndexSubfactors.localEmbedding_kernelJones`: the projections agree.
-/

open Quantum.Lattice SmallIndexSubfactors TensorTower Published2.SpinModel

namespace Published2.Links.SmallIndexSubfactors

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {κ : ∀ X : Finset ℕ, VolumeOp (fun _ ↦ n) X →⋆ₐ[ℂ] A}
  (hκ : IsQuasiLocalAlgebra (fun _ ↦ n) κ)

/-- The matrix `x` at the site `s` is the combination of the matrix units there whose coefficients
are the entries of `x`. -/
theorem localEmbedding_sum_siteUnit (s : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    localEmbedding hκ (∑ i, ∑ j, x i j • siteUnit s i j) = siteOp hκ s x := by
  have h : ∑ i, ∑ j, x i j • siteUnit s i j =
      of {s} (x.submatrix (cstEquiv n s).symm (cstEquiv n s).symm) := by
    simp only [siteUnit, ← map_smul, ← map_sum]
    congr 1
    ext p q
    obtain ⟨k, rfl⟩ := (cstEquiv n s).surjective p
    obtain ⟨l, rfl⟩ := (cstEquiv n s).surjective q
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [h, localEmbedding_of, siteOp, productOp]
  congr 2
  ext p q
  rw [Matrix.of_apply, Fintype.prod_unique]
  rfl

/-- A matrix unit at the site `s`. -/
theorem localEmbedding_siteUnit (s : ℕ) (i j : Fin n) :
    localEmbedding hκ (siteUnit s i j) = siteOp hκ s (Matrix.single i j 1) := by
  rw [← localEmbedding_sum_siteUnit hκ]
  simp [Matrix.single_apply, ite_and, ite_smul]

/-- The projection onto the constant functions at a site is the mean projection. -/
theorem localEmbedding_meanProj (s : ℕ) :
    localEmbedding hκ (meanProj n s) = meanProjection hκ s := by
  simp only [meanProjection, ← localEmbedding_sum_siteUnit hκ, meanProj, Finset.smul_sum,
    Matrix.of_apply]

/-- The projection onto the diagonal of two neighbouring sites is the diagonal projection. -/
theorem localEmbedding_diagProj (s : ℕ) :
    localEmbedding hκ (diagProj n s) = diagonalProjection hκ s := by
  simp only [diagProj, map_sum, map_mul, localEmbedding_siteUnit, diagonalProjection]

/-- The Jones projections of the tower agree, for every index. -/
theorem localEmbedding_kernelJones (k : ℕ) :
    localEmbedding hκ (kernelJones n k) = jonesProjection hκ k := by
  obtain _ | k := k
  · exact map_zero _
  rw [jonesProjection]
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [kernelJones_odd, if_pos (even_two_mul l), Nat.mul_div_cancel_left l two_pos,
      localEmbedding_meanProj]
  · rw [kernelJones_even, if_neg (Nat.not_even_two_mul_add_one l),
      show (2 * l + 1) / 2 = l by omega, localEmbedding_diagProj]

/-- The levels of the tower agree. -/
theorem map_kernelLevel (k : ℕ) :
    (kernelLevel n k).map (localEmbedding hκ) = level hκ k := by
  have hmono : Monotone (kernelLevel n) := monotone_nat_of_le_succ kernelLevel_mono
  have hmem : ∀ s x, (2 * s + 1 < k ∨ 2 * s + 1 = k ∧ x.IsDiag) → siteOp hκ s x ∈ level hκ k :=
    fun s x h ↦ StarAlgebra.subset_adjoin ℂ _ ⟨s, x, h, rfl⟩
  have heven : ∀ l, 2 * l ≤ k → ∀ y ∈ TensorTower.level n l, localEmbedding hκ y ∈ level hκ k := by
    intro l
    induction l with
    | zero =>
      intro _ y hy
      rw [level_zero] at hy
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hy
      rw [AlgHomClass.commutes]
      exact algebraMap_mem _ c
    | succ l ih =>
      intro hl y hy
      obtain ⟨z, hz, rfl⟩ := exists_eq_sum_mul_siteUnit (Finset.self_mem_range_succ l)
        (show y ∈ loc n (Finset.range (l + 1)) from hy)
      rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self] at hz
      simp only [map_sum, map_mul, localEmbedding_siteUnit]
      exact sum_mem fun i _ ↦ sum_mem fun j _ ↦
        mul_mem (ih (by omega) _ (hz i j)) (hmem l _ (.inl (by omega)))
  refine le_antisymm ?_ (StarAlgebra.adjoin_le ?_)
  · rintro _ ⟨y, hy, rfl⟩
    change localEmbedding hκ y ∈ level hκ k
    obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact heven l le_rfl y (by rwa [← kernelLevel_two_mul])
    · obtain ⟨z, hz, rfl⟩ := exists_eq_sum_mul_diag hy
      simp only [map_sum, map_mul, localEmbedding_siteUnit]
      exact sum_mem fun i _ ↦ mul_mem (heven l (by omega) _ (hz i))
        (hmem l _ (.inr ⟨rfl, fun a b hab ↦
          Matrix.single_apply_of_ne _ _ _ _ _ fun h ↦ hab (h.1.symm.trans h.2)⟩))
  · rintro _ ⟨s, x, hs, rfl⟩
    refine ⟨_, ?_, localEmbedding_sum_siteUnit hκ s x⟩
    change ∑ i, ∑ j, x i j • siteUnit s i j ∈ kernelLevel n k
    obtain hs | ⟨rfl, hx⟩ := hs
    · refine hmono (show 2 * (s + 1) ≤ k by omega) ?_
      rw [kernelLevel_two_mul]
      exact sum_mem fun i _ ↦ sum_mem fun j _ ↦
        SMulMemClass.smul_mem _ (loc_mono (by simp) (siteUnit_mem_loc s i j))
    · refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
      obtain rfl | hij := eq_or_ne i j
      · exact SMulMemClass.smul_mem _ (siteUnit_diag_mem s i)
      · rw [hx hij, zero_smul]
        exact zero_mem _

end Published2.Links.SmallIndexSubfactors
