/-
Parity on finite connected graphs.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parity on connected graphs

A finite connected graph has at most one vertex more than edges.  When each vertex has two edges,
so that the graph is a cycle, a function on the edges modulo two is the change of one on the
vertices exactly when its sum vanishes.

## Main results

* `HandleCalculus.LineField.card_le_card_edges_add_one`: vertices and edges.
* `HandleCalculus.LineField.exists_change_iff_sum_eq_zero`: changes on a cycle.
-/

open Finset Module

namespace HandleCalculus.LineField

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : κ → ι}

/-- The change along the edges of a function on the vertices, modulo two. -/
def changeMap (a b : κ → ι) : (ι → ZMod 2) →ₗ[ZMod 2] κ → ZMod 2 :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) a + LinearMap.funLeft (ZMod 2) (ZMod 2) b

omit [Fintype ι] [Fintype κ] in
/-- The value of the change. -/
theorem changeMap_apply (f : ι → ZMod 2) (k : κ) : changeMap a b f k = f (a k) + f (b k) :=
  rfl

omit [Fintype κ] in
/-- On a connected graph only constants have no change, so the changes have one dimension less
than the functions on the vertices. -/
theorem finrank_range_changeMap [Nonempty ι]
    (hconn : ∀ U : Set ι, U.Nonempty → (∀ k, a k ∈ U ↔ b k ∈ U) → U = Set.univ) :
    finrank (ZMod 2) (LinearMap.range (changeMap a b)) + 1 = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (changeMap a b)
  rw [finrank_fintype_fun_eq_card] at h
  have hker : LinearMap.ker (changeMap a b) = Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
    refine le_antisymm (fun f hf => ?_) ?_
    · obtain ⟨i⟩ := ‹Nonempty ι›
      refine Submodule.mem_span_singleton.2 ⟨f i, funext fun j => ?_⟩
      have := hconn {j | f j = f i} ⟨i, rfl⟩ fun k => by
        have hk : f (a k) + f (b k) = 0 := congrFun (LinearMap.mem_ker.1 hf) k
        simp only [Set.mem_ofPred_eq, CharTwo.add_eq_zero.1 hk]
      simp [show f j = f i from this.ge (Set.mem_univ j)]
    · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (LinearMap.mem_ker.2 ?_))
      exact funext fun _ => CharTwo.add_self_eq_zero (1 : ZMod 2)
  rw [hker, finrank_span_singleton (fun e => one_ne_zero (congrFun e (Classical.arbitrary ι)))] at h
  omega

/-- **A connected graph has at most one vertex more than edges.** -/
theorem card_le_card_edges_add_one
    (hconn : ∀ U : Set ι, U.Nonempty → (∀ k, a k ∈ U ↔ b k ∈ U) → U = Set.univ) :
    Fintype.card ι ≤ Fintype.card κ + 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Fintype.card_eq_zero]
  · rw [← finrank_range_changeMap hconn, add_le_add_iff_right,
      ← finrank_fintype_fun_eq_card (ZMod 2)]
    exact Submodule.finrank_le _

/-- **Changes on a cycle.**  Where each vertex has two edges, a function on the edges of a
connected graph is a change exactly when its sum vanishes. -/
theorem exists_change_iff_sum_eq_zero [DecidableEq ι] [Nonempty ι]
    (hconn : ∀ U : Set ι, U.Nonempty → (∀ k, a k ∈ U ↔ b k ∈ U) → U = Set.univ)
    (hdeg : ∀ i, #{k | a k = i} + #{k | b k = i} = 2) (σ : κ → ZMod 2) :
    (∃ f : ι → ZMod 2, ∀ k, σ k = f (a k) + f (b k)) ↔ ∑ k, σ k = 0 := by
  classical
  have hcard : Fintype.card κ = Fintype.card ι := by
    have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset κ)) (t := univ) (f := a)
      fun _ _ => mem_univ _
    have h2 := card_eq_sum_card_fiberwise (s := (univ : Finset κ)) (t := univ) (f := b)
      fun _ _ => mem_univ _
    have h3 : ∑ i : ι, (#{k | a k = i} + #{k | b k = i}) = ∑ _i : ι, 2 :=
      sum_congr rfl fun i _ => hdeg i
    rw [sum_add_distrib, ← h1, ← h2, sum_const, card_univ, card_univ, smul_eq_mul] at h3
    omega
  let S : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ k, LinearMap.proj k
  have hS : ∀ σ, S σ = ∑ k, σ k := fun σ => by simp [S]
  have hle : LinearMap.range (changeMap a b) ≤ LinearMap.ker S := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, hS]
    simp only [changeMap_apply, sum_add_distrib]
    rw [← sum_fiberwise univ a, ← sum_fiberwise univ b, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [sum_congr rfl fun k hk => congrArg f (mem_filter.1 hk).2,
      sum_congr rfl fun k hk => congrArg f (mem_filter.1 hk).2, sum_const, sum_const, ← add_smul,
      hdeg, two_nsmul, CharTwo.add_self_eq_zero]
  have heq : LinearMap.range (changeMap a b) = LinearMap.ker S := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h := LinearMap.finrank_range_add_finrank_ker S
    rw [finrank_fintype_fun_eq_card, hcard, ← finrank_range_changeMap hconn] at h
    have hpos : Nonempty κ := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
    obtain ⟨k₀⟩ := hpos
    have hsurj : LinearMap.range S = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨Pi.single k₀ c, by simp [hS, Pi.single_apply]⟩
    rw [hsurj, finrank_top, Module.finrank_self] at h
    omega
  rw [← hS, ← LinearMap.mem_ker, ← heq, LinearMap.mem_range]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, funext fun k => (hf k).symm⟩, fun ⟨f, hf⟩ => ⟨f, fun k => by
    rw [← hf, changeMap_apply]⟩⟩

end HandleCalculus.LineField
