/-
A series in the completed skein of the solid torus that is no element of the skein.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedBraidWinding
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedGrading
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedSeries
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptyOrder

/-!
# The series of the parallel cores

## Main results

* `SkeinCount.single_smul_cores_mem_iff`: the order of a power of `z` times parallel cores.
* `SkeinCount.exists_notMem_range_of`: the sum of `zⁿ` times `n` parallel cores is in the completed
  skein, but not in the skein.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly Homfly.Annulus
open Braid (BraidGroup)

/-- The `n` parallel cores of the solid torus. -/
abbrev cores (n : ℕ) : CountSkein region :=
  braidClosure 1 framingVar⁻¹ _ (1 : BraidGroup n)

/-- The `n` parallel cores are a link that winds `n` times around the axis. -/
theorem exists_cores_eq (n : ℕ) :
    ∃ D : ClosedLink region, HasWinding D n ∧ cores n = linkClass D := by
  obtain ⟨D, hD, h⟩ := exists_hasWinding_closureClass (1 : BraidGroup n)
  refine ⟨D, hD, ?_⟩
  rw [cores, braidClosure, h]
  rfl

/-- The value of `n` parallel cores in the plane is that of `n` circles. -/
theorem planeValue_cores (n : ℕ) : planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv (cores n) =
    HahnSeries.single (-n : ℤ) (circleNumerator ^ n) := by
  have h := Braid.ClosedBraid.isConfLoop_strandPos ([] : List (Fin (n - 1) × Bool))
  let L : ClosedLink univ := ⟨_, AnnulusLoop.isSurfaceTangle_curves mem_interior_univ h
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)⟩
  have h1 := congrArg (planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv)
    (proj_braidClass_one (x := 1) isUnit_rootVar_sub_inv rootVar_sub_inv_mul_single n)
  rw [show (1 : BraidGroup n) = BraidGroup.mk n (FreeGroup.mk []) from rfl,
    AnnulusLoop.braidClass_mk, map_smul, planeValue_empty, smul_eq_mul, mul_one,
    HahnSeries.single_pow, nsmul_eq_mul, mul_neg_one] at h1
  rw [← h1]
  exact (planeValue_mk 1 framingVar⁻¹ isUnit_rootVar_sub_inv _).trans
    (planeValue_mk 1 framingVar⁻¹ isUnit_rootVar_sub_inv L).symm

/-- The parallel cores wind as often as there are cores. -/
theorem countProj_cores (k : ℤ) (n : ℕ) :
    countProj k (cores n) = if (n : ℤ) = k then cores n else 0 := by
  exact countProj_of_mem_span (Submodule.subset_span (exists_cores_eq n))

/-- **The order of `z ^ k` times parallel cores** is `k`. -/
theorem single_smul_cores_mem_iff {k N : ℤ} {n : ℕ} :
    (HahnSeries.single k 1 : Scalars) • cores n ∈ orderSubgroup region N ↔ N ≤ k := by
  constructor
  · intro h
    have h1 := planeValue_mem_weightGroup h
    rw [map_smul, planeValue_cores, smul_eq_mul, HahnSeries.single_mul_single, one_mul,
      single_mem_weightGroup_iff] at h1
    omega
  · intro h
    obtain ⟨D, -, hD⟩ := exists_cores_eq n
    exact AddSubgroup.subset_closure ⟨D, _, fun m hm => HahnSeries.coeff_single_of_ne (by omega),
      congrArg _ hD⟩

/-- **The sum of `zⁿ` times `n` parallel cores of the solid torus** is in the completed skein, but
not in the skein. -/
theorem exists_notMem_range_of : ∃ x : CompletedSkein region, (∀ N : ℕ, x.1 N =
    (∑ n ∈ Finset.range N, (HahnSeries.single (n : ℤ) 1 : Scalars) • cores n : CountSkein region)) ∧
      x ∉ Set.range (CompletedSkein.of (F := region)) := by
  refine (exists_eq_sum 0 (y := fun n => (HahnSeries.single (n : ℤ) 1 : Scalars) • cores n)
    fun n => single_smul_cores_mem_iff.2 (zero_add _).le).imp fun x hx₀ => ?_
  have hx : ∀ N : ℕ, x.1 N = _ := fun N => zero_add (N : ℤ) ▸ hx₀ N
  refine ⟨hx, ?_⟩
  rintro ⟨y, rfl⟩
  obtain ⟨s, hs, -⟩ := exists_finset_windingProj y
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s.preimage (Nat.cast : ℕ → ℤ)
    Nat.cast_injective.injOn)
  rw [Finset.mem_preimage] at hn
  have h1 := countProj_mem_orderSubgroup (k := n) (QuotientAddGroup.eq.1 (hx (n + 1)))
  rw [map_add, map_neg, countProj, hs n hn, neg_zero, zero_add, map_sum,
    Finset.sum_eq_single_of_mem n (Finset.mem_range.2 (by omega)) fun m _ hm => by
      rw [map_smul, countProj_cores, if_neg (by exact_mod_cast hm), smul_zero], map_smul,
    countProj_cores, if_pos rfl, single_smul_cores_mem_iff] at h1
  omega

end SkeinCount
