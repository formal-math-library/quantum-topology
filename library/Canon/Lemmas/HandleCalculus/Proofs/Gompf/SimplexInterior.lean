/-
Discs in a simplex of their dimension.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexDisc
import Canon.Lemmas.Triangulation.SimplexRange
import Canon.Models.InvarianceOfDomain.Final

/-!
# Discs in a simplex of their dimension

An injective continuous map of `ℝᵏ` to a simplex of dimension `k` does not meet its boundary, by
invariance of domain.

## Main results

* `HandleCalculus.Gompf.carrier_eq_of_injective`
-/

open Set Function Topology
open EulerVect (coords carrier mem_carrier_iff_pos)

noncomputable section

namespace HandleCalculus.Gompf

variable {k : ℕ} {X : Type} [TopologicalSpace X] {T : TriangulationB X} {s : T.Simplex k}

/-- **A disc in a simplex of its dimension lies in the open simplex.** -/
theorem carrier_eq_of_injective {c : EuclideanSpace ℝ (Fin k) → X} (hc : Continuous c)
    (hi : Injective c) (hs : ∀ x, c x ∈ T.simplex s.1) (x : EuclideanSpace ℝ (Fin k)) :
    carrier T (c x) = s.1 := by
  have hy : ∀ x, ∃ y : stdSimplex ℝ (Fin (k + 1)), s.toSingular y = c x := fun x =>
    s.range_toSingular_eq_simplex.superset (hs x)
  choose y hy using hy
  have hcy : ∀ x j, coords T (c x) (s.vertex j) = y x j := fun x j => by
    rw [← hy, show coords T (s.toSingular (y x)) = stdSimplex.map s.vertex (y x) from
      EulerVect.coords_toHomeomorph _, s.map_vertex_apply]
  let b : EuclideanSpace ℝ (Fin k) → Fin k → ℝ := fun x j => y x j.succ
  have hb0 : ∀ x, y x 0 = 1 - ∑ j, b x j := fun x => by
    rw [eq_sub_iff_add_eq, ← Fin.sum_univ_succ]
    exact (y x).2.2
  have hbc : Continuous b := continuous_pi fun j => by
    simp only [b, ← hcy]
    exact (continuous_apply _).comp (EulerVect.continuous_coords.comp hc)
  have hbi : Injective b := fun x x' h => hi (by
    rw [← hy, ← hy]
    refine congrArg s.toSingular (Subtype.ext (funext (Fin.cases ?_ fun j => congrFun h j)))
    show y x 0 = y x' 0
    rw [hb0, hb0, h])
  have ho : IsOpen (range b) :=
    (InvarianceOfDomain.isOpenMap_of_injective (by simp) hbc hbi).isOpen_range
  refine Finset.Subset.antisymm (EulerVect.mem_simplex_iff_carrier_subset.1 (hs x)) fun i hi => ?_
  obtain ⟨j, rfl⟩ := exists_vertex_eq hi
  rw [mem_carrier_iff_pos, hcy]
  refine lt_of_le_of_ne ((y x).2.1 j) fun h0 => ?_
  -- the point is moved in each direction
  have key : ∀ w : Fin k → ℝ, ∃ t : ℝ, 0 < t ∧ ∃ x', b x' = b x + t • w := fun w => by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), b x + t • w ∈ range b :=
      nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).eventually_mem
        (ho.mem_nhds (by simp)))
    obtain ⟨t, ⟨x', hx'⟩, ht⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, ht, x', hx'⟩
  cases j using Fin.cases with
  | zero =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [hb0] at h0
    obtain ⟨t, ht, x', hx'⟩ := key (Pi.single ⟨0, hk⟩ 1)
    have h2 := (y x').2.1 0
    rw [show (y x').1 0 = y x' 0 from rfl, hb0, hx'] at h2
    rw [hb0] at h0
    simp [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    linarith
  | succ j =>
    obtain ⟨t, ht, x', hx'⟩ := key (Pi.single j (-1))
    have h2 : 0 ≤ b x' j := (y x').2.1 j.succ
    rw [hx', Pi.add_apply, show b x j = 0 from h0.symm] at h2
    simp at h2
    linarith

end HandleCalculus.Gompf
