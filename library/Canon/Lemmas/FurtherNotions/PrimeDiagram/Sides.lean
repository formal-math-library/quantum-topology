/-
Closed sets that meet a prime diagram in two points.
-/
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Arcs
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Cut

/-!
# The crossings of a prime diagram lie on one side of a curve

A set that meets a prime diagram in at most two points, neither of them a crossing, does not
separate the crossings: an arc that joins two crossings in different components of the complement
meets the set, so there are at most two such arcs.

## Main results

* `FurtherNotions.PrimeDiagram.mem_connectedComponentIn_of_isPrime`.
-/

open Diagram Set

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}

/-- **The crossings of a prime diagram lie on one side.**  Let the plane be mapped to a space and
let a subset of this space meet the image of a prime diagram in at most two points, neither of
them a crossing.  Then the images of the crossings lie in one component of the complement of the
subset. -/
theorem mem_connectedComponentIn_of_isPrime (h : P.Presents o D)
    (hP : P.numPieces ≤ 1 ∧ ∀ d d' : P.Dart, P.nextCorner.SameCycle d d' →
      P.nextCorner.SameCycle (P.edge d) (P.edge d') → d' = d)
    {X : Type*} [TopologicalSpace X] {φ : EuclideanSpace ℝ (Fin 2) → X} (hφ : Continuous φ)
    {J : Set X} {p q : EuclideanSpace ℝ (Fin 2)} (hJ : ∀ i t, φ (D i t) ∈ J → D i t = p ∨ D i t = q)
    (hJc : ∀ c ∈ D.crossings, φ c ∉ J) {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ D.crossings)
    (hb : b ∈ D.crossings) : φ b ∈ connectedComponentIn Jᶜ (φ a) := by
  obtain ⟨A⟩ := nonempty_arcs h
  obtain ⟨da, rfl⟩ := A.exists_point_zero ha
  obtain ⟨db, rfl⟩ := A.exists_point_zero hb
  set U := connectedComponentIn Jᶜ (φ (A.point da 0))
  have hpt : ∀ d : P.Dart, A.point (d.1, 0) 0 = A.point d 0 := fun d => A.fst_eq_iff_point.1 rfl
  -- an arc between different components meets the set
  have hmeet : ∀ d : P.Dart, φ (A.point d 0) ∈ U → φ (A.point (P.edge d) 0) ∉ U →
      ∃ θ ∈ Ioo 0 (A.len d), A.point d θ = p ∨ A.point d θ = q := by
    intro d hd hd'
    by_contra! hno
    have hsub : (fun θ => φ (A.point d θ)) '' Icc 0 (A.len d) ⊆ Jᶜ := by
      rintro _ ⟨θ, hθ, rfl⟩ hθJ
      rcases hθ.1.eq_or_lt with rfl | h0
      · exact hJc _ (A.point_zero_mem d) hθJ
      rcases hθ.2.eq_or_lt with rfl | h1
      · exact hJc _ (A.point_len d ▸ A.point_zero_mem _) hθJ
      · exact (hJ _ _ hθJ).elim (hno θ ⟨h0, h1⟩).1 (hno θ ⟨h0, h1⟩).2
    have hpre : IsPreconnected ((fun θ => φ (A.point d θ)) '' Icc 0 (A.len d)) :=
      isPreconnected_Icc.image _ (hφ.comp (A.continuous_point d)).continuousOn
    have := hpre.subset_connectedComponentIn ⟨0, left_mem_Icc.2 (A.len_pos d).le, rfl⟩ hsub
      ⟨A.len d, right_mem_Icc.2 (A.len_pos d).le, rfl⟩
    simp only [A.point_len] at this
    rw [← connectedComponentIn_eq hd] at this
    exact hd' this
  -- a point is met by one arc only
  have heq : ∀ {d e : P.Dart} {θ θ' : ℝ}, θ ∈ Ioo 0 (A.len d) → θ' ∈ Ioo 0 (A.len e) →
      φ (A.point d 0) ∈ U → φ (A.point (P.edge e) 0) ∉ U → A.point d θ = A.point e θ' → d = e := by
    intro d e θ θ' hθ hθ' hd he h
    rcases Arcs.eq_or_eq_edge_of_point hθ (Ioo_subset_Icc_self hθ') h.symm with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1.symm
    · exact absurd hd (by rwa [h1, P.edge_edge] at he)
  have key := forall_of_isPrime (σ := fun c => φ (A.point (c, 0) 0) ∈ U) hP ?_ (c := da.1)
    (by rw [hpt]; exact mem_connectedComponentIn (hJc _ ha)) db.1
  · rwa [hpt] at key
  intro d e f hd hd' he he' hf hf'
  rw [hpt] at hd hd' he he' hf hf'
  obtain ⟨θ, hθ, h1⟩ := hmeet d hd hd'
  obtain ⟨θ', hθ', h2⟩ := hmeet e he he'
  obtain ⟨θ'', hθ'', h3⟩ := hmeet f hf hf'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
      | exact .inl (heq hθ hθ' hd he' (h1.trans h2.symm))
      | exact .inr (.inl (heq hθ hθ'' hd hf' (h1.trans h3.symm)))
      | exact .inr (.inr (heq hθ' hθ'' he hf' (h2.trans h3.symm)))

end FurtherNotions.PrimeDiagram
