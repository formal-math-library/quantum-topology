/-
The geometries of the sup distance and the taxicab distance on the lattice.
-/
import Canon.Lemmas.LatticeDynamics.FiniteRange
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Int

/-!
# Geometries on integer lattices

The sup distance and the taxicab distance on `ι → ℤ` have values in `ℕ` and balls inside cubes,
so both give a `SiteGeometry` of dimension `card ι`.

* `LatticeDynamics.supGeometry`, `LatticeDynamics.taxicabGeometry`: the geometries.
* `LatticeDynamics.dist_eq_supGeometry`: the first is Mathlib's distance of functions.
-/

open Finset

namespace LatticeDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube of radius `n` around a point. -/
noncomputable def latticeCube (x : ι → ℤ) (n : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (x i - n) (x i + n)

/-- A point is in a cube when each coordinate is within the radius. -/
theorem mem_latticeCube {x z : ι → ℤ} {n : ℕ} :
    z ∈ latticeCube x n ↔ ∀ i, (z i - x i).natAbs ≤ n := by
  simp only [latticeCube, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun i => ⟨fun h => by omega, fun h => by omega⟩

variable (ι)

/-- The lattice with the sup distance. -/
noncomputable def supGeometry : SiteGeometry (ι → ℤ) where
  dist x y := univ.sup fun i => (x i - y i).natAbs
  ball := latticeCube
  growth := 2 ^ Fintype.card ι
  dim := Fintype.card ι
  dist_self x := by simp
  dist_comm x y := Finset.sup_congr rfl fun i _ => by omega
  dist_triangle x y z := Finset.sup_le fun i _ => by
    have h1 := le_sup (f := fun i => (x i - z i).natAbs) (mem_univ i)
    have h2 := le_sup (f := fun i => (z i - y i).natAbs) (mem_univ i)
    omega
  mem_ball x n z := by
    rw [mem_latticeCube, Finset.sup_le_iff]
    exact ⟨fun h i _ => by have := h i; omega, fun h i => by have := h i (mem_univ i); omega⟩
  growth_nonneg := by positivity
  card_ball_le x n := card_le_of_forall_natAbs_sub_le x n _ fun _ hz => mem_latticeCube.1 hz

/-- The lattice with the taxicab distance. -/
noncomputable def taxicabGeometry : SiteGeometry (ι → ℤ) where
  dist x y := ∑ i, (x i - y i).natAbs
  ball x n := (latticeCube x n).filter fun z => ∑ i, (x i - z i).natAbs ≤ n
  growth := 2 ^ Fintype.card ι
  dim := Fintype.card ι
  dist_self x := by simp
  dist_comm x y := sum_congr rfl fun i _ => by omega
  dist_triangle x y z := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  mem_ball x n z := by
    simp only [Finset.mem_filter, mem_latticeCube, and_iff_right_iff_imp]
    intro h i
    have h1 := (single_le_sum (f := fun i => (x i - z i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans h
    omega
  growth_nonneg := by positivity
  card_ball_le x n :=
    card_le_of_forall_natAbs_sub_le x n _ fun _ hz => mem_latticeCube.1 (Finset.mem_filter.1 hz).1

/-- The sup distance is the distance of functions. -/
theorem dist_eq_supGeometry (x y : ι → ℤ) : dist x y = ((supGeometry ι).dist x y : ℝ) := by
  refine le_antisymm ((dist_pi_le_iff (Nat.cast_nonneg _)).2 fun i => ?_) ?_
  · rw [Int.dist_eq', Int.abs_eq_natAbs, Int.cast_natCast]
    exact Nat.cast_le.2 (le_sup (f := fun i => (x i - y i).natAbs) (mem_univ i))
  · rcases (univ : Finset ι).eq_empty_or_nonempty with h | h
    · simp [supGeometry, h, dist_nonneg]
    · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup _ h fun i => (x i - y i).natAbs
      refine le_trans (le_of_eq ?_) (dist_le_pi_dist x y i)
      rw [Int.dist_eq', Int.abs_eq_natAbs, Int.cast_natCast]
      exact congrArg (Nat.cast : ℕ → ℝ) hi

/-- The taxicab distance as a sum of real absolute values. -/
theorem sum_abs_eq_taxicabGeometry (x y : ι → ℤ) :
    ∑ i, |((x i - y i : ℤ) : ℝ)| = ((taxicabGeometry ι).dist x y : ℝ) := by
  rw [show (taxicabGeometry ι).dist x y = ∑ i, (x i - y i).natAbs from rfl, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

end LatticeDynamics
