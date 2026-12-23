/-
Commutators modulo the next term of the lower central series.
-/
import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Mathlib.Tactic.Group

/-!
# Commutators modulo the next term of the lower central series

For elements in terms of the lower central series of a group, numbered from `0`, the commutator
of conjugates agrees with the commutator modulo the next term, the commutator is multiplicative
in each argument modulo the next term, and each term is generated modulo the next one by the
commutators of the elements of the term before it with generators of the group.

## Main results

* `Subgroup.commutator_conj_div_mem_lowerCentralSeries`: commutators of conjugates.
* `Subgroup.lowerCentralSeries_succ_le_closure_sup`: generation modulo the next term.
-/

open scoped commutatorElement

namespace Subgroup

variable {G : Type*} [Group G]

/-- Modulo the term `2` of the lower central series, the commutator of two elements does not
change when they are conjugated. -/
theorem commutator_conj_div_mem_lowerCentralSeries (q p x y : G) :
    ⁅q * x * q⁻¹, p * y * p⁻¹⁆ * ⁅x, y⁆⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2)
  have hc : ∀ a b : G, π ⁅a, b⁆ ∈ Subgroup.center _ := by
    intro a b
    rw [Subgroup.mem_center_iff]
    intro h
    induction h using QuotientGroup.induction_on with
    | H c =>
      have h2 : ⁅⁅a, b⁆, c⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
        commutator_mem_commutator (commutator_mem_commutator (mem_top a) (mem_top b)) (mem_top c)
      have h3 : π ⁅⁅a, b⁆, c⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h2
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h3
      exact h3.symm
  have hconj : ∀ a b : G, π (a * b * a⁻¹) = π b * π ⁅b⁻¹, a⁆ := fun a b => by
    rw [← map_mul, commutatorElement_def]
    exact congrArg π (by group)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
  change π _ = π _
  rw [map_commutatorElement, map_commutatorElement, hconj, hconj,
    commutatorElement_mul_left_of_mem_center (hc _ _),
    commutatorElement_mul_right_of_mem_center (hc _ _)]

/-- If conjugates of two elements commute, then their commutator lies in the term `2` of the
lower central series. -/
theorem commutator_mem_lowerCentralSeries_two_of_commute_conj {q p x y : G}
    (h : Commute (q * x * q⁻¹) (p * y * p⁻¹)) : ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  have h' := commutator_conj_div_mem_lowerCentralSeries q p x y
  rwa [commutatorElement_eq_one_iff_mul_comm.mpr h.eq, one_mul, inv_mem_iff] at h'

/-- If the set `S` generates the group, then each term of the lower central series is generated,
modulo the next one, by the commutators of the elements of the term before it with elements of
`S`. -/
theorem lowerCentralSeries_succ_le_closure_sup {S : Set G} (hS : closure S = ⊤) (k : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤
      closure {c | ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∃ s ∈ S, ⁅g, s⁆ = c} ⊔
        (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  set C := {c | ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∃ s ∈ S, ⁅g, s⁆ = c}
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
  have key : ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries k, ∀ h : G,
      π ⁅g, h⁆ ∈ (closure C).map π := by
    intro g hg h
    have hcent : ∀ s a : G, π (a * ⁅g, s⁆ * a⁻¹) = π ⁅g, s⁆ := fun s a => by
      have h2 : ⁅⁅g, s⁆, a⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) :=
        commutator_mem_commutator (commutator_mem_commutator hg (mem_top s)) (mem_top a)
      have h3 : π ⁅⁅g, s⁆, a⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h2
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h3
      rw [map_mul, map_mul, map_inv, ← h3, mul_inv_cancel_right]
    have hh : h ∈ closure S := by rw [hS]; exact mem_top h
    induction hh using closure_induction with
    | mem s hs => exact mem_map_of_mem π (subset_closure ⟨g, hg, s, hs, rfl⟩)
    | one =>
      rw [commutatorElement_one_right, map_one]
      exact one_mem _
    | mul a b _ _ ha hb =>
      have e : ⁅g, a * b⁆ = ⁅g, a⁆ * (a * ⁅g, b⁆ * a⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [e, map_mul, hcent]
      exact mul_mem ha hb
    | inv a _ ha =>
      have e : ⁅g, a⁻¹⁆ = (a⁻¹ * ⁅g, a⁆ * a⁻¹⁻¹)⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [e, map_inv, hcent]
      exact inv_mem ha
  have h1 : ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).map π ≤ (closure C).map π :=
    map_le_iff_le_comap.mpr (commutator_le.mpr fun g hg h _ => key g hg h)
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 (mem_map_of_mem π hx)
  rw [← mul_inv_cancel_left c x]
  exact mul_mem (mem_sup_left hc) (mem_sup_right (QuotientGroup.eq.mp e))

end Subgroup
