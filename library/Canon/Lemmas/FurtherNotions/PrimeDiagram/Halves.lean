/-
A plane diagram cut in two along a set of crossings.
-/
import Canon.Lemmas.Diagram.ClosestPair
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Arcs

/-!
# The two parts of a plane diagram

A set of crossings cuts a plane diagram in two compact parts: the arcs between its crossings, with
the first halves of the arcs that leave it, and the remaining arcs and halves, with the components
that pass through no crossing.  The two parts have the midpoints of the cut arcs in common.

## Main definitions and results

* `FurtherNotions.PrimeDiagram.Arcs.part`: the part of the diagram at a set of crossings.
* `FurtherNotions.PrimeDiagram.crossingless`: the components without crossings.
* `FurtherNotions.PrimeDiagram.Arcs.exists_midpoint`: the common points.

This file contains lemmas and auxiliary definitions only.
-/

open Diagram Set

noncomputable section

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {D : PlaneDiagram n}

/-- The union of the components of a diagram that pass through no crossing. -/
def crossingless (D : PlaneDiagram n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i ∈ {i | ∀ t, D i t ∉ D.crossings}, range (D i)

theorem isCompact_crossingless (D : PlaneDiagram n) : IsCompact (crossingless D) :=
  (toFinite _).isCompact_biUnion fun i _ => D.isCompact_range_apply i

namespace Arcs

variable (A : Arcs P D) (σ : P.Crossing → Prop)

/-- The part of a diagram at a set of crossings: the arcs between crossings of the set, and the
first halves of the arcs that leave it. -/
def part : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ e θ, σ e.1 ∧ θ ∈ Icc 0 (A.len e) ∧ (¬ σ (P.edge e).1 → θ ≤ A.len e / 2) ∧
    A.point e θ = z}

theorem isCompact_part : IsCompact (A.part σ) := by
  have : A.part σ = ⋃ e : P.Dart, A.point e ''
      (Icc 0 (A.len e) ∩ {θ | σ e.1 ∧ (¬ σ (P.edge e).1 → θ ≤ A.len e / 2)}) := by
    ext z
    simp only [part, mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff]
    exact exists_congr fun e => exists_congr fun θ => by tauto
  rw [this]
  refine isCompact_iUnion fun e => (isCompact_Icc.inter_right ?_).image (A.continuous_point e)
  have hc : IsClosed {θ | θ ≤ A.len e / 2} := isClosed_Iic
  by_cases h1 : σ e.1 <;> by_cases h2 : σ (P.edge e).1 <;> simp [h1, h2, hc]

variable {σ}

/-- An end of an arc at a crossing of the set belongs to the part. -/
theorem point_mem_part {e : P.Dart} {θ : ℝ} (h : σ e.1) (hθ : θ ∈ Icc 0 (A.len e))
    (h' : ¬ σ (P.edge e).1 → θ ≤ A.len e / 2) : A.point e θ ∈ A.part σ :=
  ⟨e, θ, h, hθ, h', rfl⟩

/-- The two parts cover the arcs. -/
theorem point_mem_part_or (e : P.Dart) {θ : ℝ} (hθ : θ ∈ Icc 0 (A.len e)) :
    A.point e θ ∈ A.part σ ∨ A.point e θ ∈ A.part fun c => ¬ σ c := by
  have h' : A.len e - θ ∈ Icc 0 (A.len (P.edge e)) := by
    rw [A.len_edge]
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  by_cases h1 : σ e.1 <;> by_cases h2 : σ (P.edge e).1
  · exact .inl (A.point_mem_part h1 hθ fun h => absurd h2 h)
  · rcases le_total θ (A.len e / 2) with h | h
    · exact .inl (A.point_mem_part h1 hθ fun _ => h)
    · rw [← A.point_edge]
      exact .inr (A.point_mem_part (σ := fun c => ¬ σ c) h2 h' fun _ => by
        rw [A.len_edge]; linarith)
  · rcases le_total θ (A.len e / 2) with h | h
    · exact .inr (A.point_mem_part (σ := fun c => ¬ σ c) h1 hθ fun _ => h)
    · rw [← A.point_edge]
      exact .inl (A.point_mem_part h2 h' fun _ => by rw [A.len_edge]; linarith)
  · exact .inr (A.point_mem_part (σ := fun c => ¬ σ c) h1 hθ fun h => absurd h2 h)

/-- A point of an arc does not lie on a component without crossings. -/
theorem point_notMem_crossingless {e : P.Dart} {θ : ℝ} (hθ : θ ∈ Icc 0 (A.len e)) :
    A.point e θ ∉ crossingless D := by
  intro h
  simp only [crossingless, mem_iUnion, mem_ofPred_eq] at h
  obtain ⟨i, hi, t, ht⟩ := h
  rcases hθ.1.eq_or_lt with rfl | h0
  · exact hi t (ht ▸ A.point_zero_mem e)
  rcases hθ.2.eq_or_lt with rfl | h1
  · exact hi t (ht ▸ A.point_len e ▸ A.point_zero_mem _)
  · obtain ⟨rfl, -⟩ := A.simple e θ ⟨h0, h1⟩ i t ht
    exact hi _ (A.mem_crossings e)

/-- The two parts make up the diagram. -/
theorem part_union_eq : A.part σ ∪ (A.part (fun c => ¬ σ c) ∪ crossingless D) =
    ⋃ i, range (D i) := by
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨e, θ, -, -, -, rfl⟩ | ⟨e, θ, -, -, -, rfl⟩ | h)
    · exact mem_iUnion.2 ⟨_, _, rfl⟩
    · exact mem_iUnion.2 ⟨_, _, rfl⟩
    · simp only [crossingless, mem_iUnion] at h
      obtain ⟨i, -, h⟩ := h
      exact mem_iUnion.2 ⟨i, h⟩
  · rintro z h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    by_cases hi : ∃ u, D i u ∈ D.crossings
    · obtain ⟨e, θ, hθ, h⟩ := A.cover i t hi
      rw [h]
      exact (A.point_mem_part_or e hθ).imp id .inl
    · push Not at hi
      exact .inr (.inr (mem_biUnion (x := i) hi (mem_range_self t)))

/-- A crossing in the part of a set of crossings belongs to the set. -/
theorem exists_dart_of_mem_part {z : EuclideanSpace ℝ (Fin 2)} (h : z ∈ A.part σ)
    (hz : z ∈ D.crossings) : ∃ e : P.Dart, σ e.1 ∧ A.point e 0 = z := by
  obtain ⟨e, θ, he, hθ, he', rfl⟩ := h
  rcases hθ.1.eq_or_lt with rfl | h0
  · exact ⟨e, he, rfl⟩
  rcases hθ.2.eq_or_lt with rfl | h1
  · exact ⟨P.edge e, by_contra fun h => by linarith [he' h], (A.point_len e).symm⟩
  · exact absurd hz (point_notMem_crossings ⟨h0, h1⟩)

/-- **The two parts have the midpoints of the cut arcs in common.** -/
theorem exists_midpoint {z : EuclideanSpace ℝ (Fin 2)} (h : z ∈ A.part σ)
    (h' : z ∈ A.part (fun c => ¬ σ c) ∪ crossingless D) :
    ∃ e : P.Dart, σ e.1 ∧ ¬ σ (P.edge e).1 ∧ A.point e (A.len e / 2) = z := by
  rcases h' with h' | h'
  swap
  · obtain ⟨e, θ, -, hθ, -, rfl⟩ := h
    exact absurd h' (A.point_notMem_crossingless hθ)
  by_cases hz : z ∈ D.crossings
  · obtain ⟨e, he, rfl⟩ := A.exists_dart_of_mem_part h hz
    obtain ⟨f, hf, hfe⟩ := A.exists_dart_of_mem_part h' hz
    exact absurd (A.fst_eq_iff_point.2 hfe ▸ he) hf
  obtain ⟨e, θ, he, hθ, he', rfl⟩ := h
  obtain ⟨f, θ', hf, hθ', hf', h⟩ := h'
  have hθ0 : θ ∈ Ioo 0 (A.len e) := by
    refine ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩
    · rintro rfl
      exact hz (A.point_zero_mem e)
    · rintro rfl
      exact hz (A.point_len e ▸ A.point_zero_mem _)
  rcases eq_or_eq_edge_of_point hθ0 hθ' h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · exact absurd he hf
  · refine ⟨e, he, hf, congrArg _ (le_antisymm ?_ (he' hf))⟩
    have := hf' (by rwa [P.edge_edge, not_not])
    rw [A.len_edge] at this
    linarith

end Arcs

end FurtherNotions.PrimeDiagram
