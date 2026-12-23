/-
Closed chains of steps in leaf planes, as compact sets.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FilledSet
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafStep

/-!
# Rings

The steps of a closed chain in a leaf plane form a compact connected set, a *ring*.

## Main definitions

* `IsRing γ r ρ w m q x K`: the set `K` is a ring around the points `x 0`, ..., `x m`.

## Main results

* `exists_isRing`: closed chains have rings.
* `IsRing.exists_nhds`: simply connected neighbourhoods of the filled ring.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {T : Type*} [MetricSpace T] {Y : Type u} [MetricSpace Y] {γ : C(T, Y)} {r ρ w : ℝ}
  {q : ℂ → Y} {m : ℕ} {x : ℕ → ℂ} {K : Set ℂ}

/-- The places `i` and `j` in a closed chain of `m` steps have at least three steps between them. -/
def AreApart (m i j : ℕ) : Prop :=
  i + 3 ≤ j ∧ j + 3 ≤ i + m ∨ j + 3 ≤ i ∧ i + 3 ≤ j + m

/-- The compact connected set `K` is a *ring* around the points `x 0`, ..., `x m` of the plane over
`q`: its points are joined to these by steps, and neighbours among them are joined within it. -/
structure IsRing (γ : C(T, Y)) (r ρ w : ℝ) (m : ℕ) (q : ℂ → Y) (x : ℕ → ℂ) (K : Set ℂ) : Prop where
  isCompact : IsCompact K
  isConnected : IsConnected K
  mem : ∀ i ≤ m, x i ∈ K
  exists_isStep : ∀ v ∈ K, ∃ i ≤ m, IsStep γ r ρ q w (x i) v
  exists_path : ∀ i ≤ m, ∀ j ≤ m, ¬ AreApart m i j → ∃ δ : Path (x i) (x j), (∀ t, δ t ∈ K) ∧
    ∀ t u, dist (q (δ t)) (q (δ u)) < 5 * r

/-- **Closed chains of steps have rings.** -/
theorem exists_isRing (hr : 0 < r) (hw : w ≤ 1) (hx : ∀ i < m, IsStep γ r ρ q w (x i) (x (i + 1)))
    (h : IsStep γ r ρ q w (x m) (x 0)) : ∃ K, IsRing γ r ρ w m q x K := by
  have hx' : ∀ i ≤ m, IsStep γ r ρ q w (x i) (if i < m then x (i + 1) else x 0) := fun i hi => by
    split_ifs with h'
    · exact hx i h'
    · rwa [le_antisymm hi (not_lt.1 h')]
  choose! C hC using fun i (hi : i ≤ m) => show ∃ C : Set ℂ,
    ∃ δ : Path (x i) (if i < m then x (i + 1) else x 0), C = range δ ∧
      (∀ t u, dist (q (δ t)) (q (δ u)) < r) ∧ ∀ t, IsStep γ r ρ q w (x i) (δ t) by
    obtain ⟨v, hv, δ, hδ⟩ := hx' i hi
    exact ⟨_, δ, rfl, fun t u => ((hδ t).1 u).trans_le
      (mul_le_of_le_one_left hr.le (hv.le.trans hw)), IsStep.of_path hδ hv⟩
  have hCK : ∀ i ≤ m, C i ⊆ ⋃ i ∈ Iic m, C i := fun i hi => subset_biUnion_of_mem (u := C) hi
  have hmem : ∀ i ≤ m, x i ∈ ⋃ i ∈ Iic m, C i := fun i hi => by
    obtain ⟨δ, hδ, -⟩ := hC i hi
    exact hCK i hi (hδ ▸ ⟨0, δ.source⟩)
  have hjoin : ∀ i ≤ m, JoinedIn (⋃ i ∈ Iic m, C i) (x 0) (x i) := fun i hi => by
    induction i with
    | zero => exact .refl (hmem 0 hi)
    | succ i ih =>
      obtain ⟨δ, hδ, -⟩ := hC i (by omega)
      refine (ih (by omega)).trans ⟨δ.cast rfl (by rw [if_pos (by omega)]), fun t => ?_⟩
      exact hCK i (by omega) (hδ ▸ mem_range_self t)
  -- neighbours are joined within the ring
  have hnear : ∀ i (hi : i < m), IsNear (fun z : (⋃ i ∈ Iic m, C i : Set ℂ) => q z) r
      ⟨x i, hmem i hi.le⟩ ⟨x (i + 1), hmem (i + 1) hi⟩ := fun i hi => by
    obtain ⟨δ, hδ, hd, -⟩ := hC i hi.le
    exact ⟨⟨⟨fun t => ⟨δ t, hCK i hi.le (hδ ▸ mem_range_self t)⟩, by fun_prop⟩, by simp,
      Subtype.ext (by simp [hi])⟩, hd⟩
  have hlast : IsNear (fun z : (⋃ i ∈ Iic m, C i : Set ℂ) => q z) r
      ⟨x m, hmem m le_rfl⟩ ⟨x 0, hmem 0 (Nat.zero_le m)⟩ := by
    obtain ⟨δ, hδ, hd, -⟩ := hC m le_rfl
    exact ⟨⟨⟨fun t => ⟨δ t, hCK m le_rfl (hδ ▸ mem_range_self t)⟩, by fun_prop⟩, by simp,
      Subtype.ext (by simp)⟩, hd⟩
  have hnear2 : ∀ i j (hij : i ≤ j) (hj : j ≤ m), j ≤ i + 2 →
      IsNear (fun z : (⋃ i ∈ Iic m, C i : Set ℂ) => q z) (2 * r)
        ⟨x i, hmem i (hij.trans hj)⟩ ⟨x j, hmem j hj⟩ := fun i j hij hj h2 => by
    obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by omega
    · exact .refl _ (by positivity) _
    · exact (hnear i hj).mono (by linarith)
    · exact ((hnear i (by omega)).trans (hnear (i + 1) hj)).mono (by linarith)
  have hnear5 : ∀ i j (hij : i ≤ j) (hj : j ≤ m), ¬ (i + 3 ≤ j ∧ j + 3 ≤ i + m) →
      IsNear (fun z : (⋃ i ∈ Iic m, C i : Set ℂ) => q z) (5 * r)
        ⟨x i, hmem i (hij.trans hj)⟩ ⟨x j, hmem j hj⟩ := fun i j hij hj h => by
    by_cases h2 : j ≤ i + 2
    · exact (hnear2 i j hij hj h2).mono (by linarith)
    · exact ((((hnear2 0 i (by omega) (by omega) (by omega)).symm).trans hlast.symm).trans
        (hnear2 j m hj le_rfl (by omega)).symm).mono (by linarith)
  refine ⟨⋃ i ∈ Iic m, C i, (finite_Iic m).isCompact_biUnion fun i hi => ?_, ?_, hmem,
    fun v hv => ?_, fun i hi j hj h => ?_⟩
  · obtain ⟨δ, hδ, -⟩ := hC i hi
    exact hδ ▸ isCompact_range δ.continuous
  · refine IsPathConnected.isConnected ⟨x 0, hmem 0 (Nat.zero_le m), fun {v} hv => ?_⟩
    obtain ⟨i, hi, hv⟩ := mem_iUnion₂.1 hv
    obtain ⟨δ, hδ, -⟩ := hC i hi
    obtain ⟨t, rfl⟩ := hδ ▸ hv
    exact (hjoin i hi).trans ⟨(δ.subpath 0 t).cast δ.source.symm rfl,
      fun u => hCK i hi (hδ ▸ mem_range_self _)⟩
  · obtain ⟨i, hi, hv⟩ := mem_iUnion₂.1 hv
    obtain ⟨δ, hδ, -, hs⟩ := hC i hi
    obtain ⟨t, rfl⟩ := hδ ▸ hv
    exact ⟨i, hi, hs t⟩
  · rw [AreApart, not_or] at h
    have key : IsNear (fun z : (⋃ i ∈ Iic m, C i : Set ℂ) => q z) (5 * r)
        ⟨x i, hmem i hi⟩ ⟨x j, hmem j hj⟩ := by
      rcases le_total i j with hij | hij
      · exact hnear5 i j hij hj h.1
      · exact (hnear5 j i hij hi h.2).symm
    obtain ⟨δ, hδ⟩ := key
    exact ⟨δ.map continuous_subtype_val, fun t => (δ t).2, hδ⟩

/-- **Neighbourhoods of filled rings.**  A filled ring has a bounded simply connected neighbourhood
whose other points are joined to the points of the chain by steps. -/
theorem IsRing.exists_nhds (hr : 0 < r) (hρ : 0 < ρ) (hq : Continuous q)
    (hK : IsRing γ r ρ w m q x K) :
    ∃ D, IsOpen D ∧ filled K ⊆ D ∧ Bornology.IsBounded D ∧ SimplyConnectedSpace D ∧
      ∀ a ∈ D, a ∈ filled K ∨ ∃ i ≤ m, IsStep γ r ρ q w (x i) a := by
  have hW : IsOpen {a | a ∈ filled K ∨ ∃ i ≤ m, IsStep γ r ρ q w (x i) a} := by
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    by_cases h : ∃ i ≤ m, IsStep γ r ρ q w (x i) a
    · obtain ⟨i, hi, h⟩ := h
      filter_upwards [h.eventually hr hρ hq] with b hb using .inr ⟨i, hi, hb⟩
    · have haK : a ∈ Kᶜ := fun haK => h (hK.exists_isStep a haK)
      filter_upwards [hK.isCompact.isClosed.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn haK)] with b hb
      refine .inl ?_
      rw [filled, mem_ofPred_eq, ← connectedComponentIn_eq hb]
      exact ha.resolve_right h
  obtain ⟨D, hD, hKD, hDW, hDb, hDs⟩ := exists_simplyConnected_nhds_filled hK.isCompact
    hK.isConnected hW fun a ha => .inl ha
  exact ⟨D, hD, hKD, hDb, hDs, hDW⟩

end FurtherProofs.GraphManifold
