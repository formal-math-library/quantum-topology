/-
Congruence filtrations of groups.
-/
import Canon.GroupTheory.Congruence.Filtration
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Congruence filtrations of groups

On a group the congruence filtrations are the congruences modulo the terms of the descending series
`G = K₀ ⊇ K₁ ⊇ ⋯` of normal subgroups with `[K_i, K_j] ⊆ K_{i + j}`.

## Main results

* `CongruenceFiltration.exists_rel_eq_iff`
-/

variable {G : Type*} [Group G]

/-- **Congruence filtrations of a group** are the congruences modulo the terms of a descending
series `G = K₀ ⊇ K₁ ⊇ ⋯` of normal subgroups with `[K_i, K_j] ⊆ K_{i + j}`. -/
theorem CongruenceFiltration.exists_rel_eq_iff {R : ℕ → Con G} :
    (∃ T : CongruenceFiltration G, T.rel = R) ↔ ∃ K : ℕ → Subgroup G, K 0 = ⊤ ∧ Antitone K ∧
      (∀ k, (K k).Normal) ∧ (∀ i j, ⁅K i, K j⁆ ≤ K (i + j)) ∧
        ∀ k x y, R k x y ↔ x⁻¹ * y ∈ K k := by
  constructor
  · rintro ⟨T, rfl⟩
    have h (k : ℕ) (x y : G) : T.rel k x y ↔ x⁻¹ * y ∈ (T.rel k).mk'.ker := by
      rw [← MonoidHom.eq_iff]
      exact ((T.rel k).eq).symm.trans eq_comm
    have h1 {k : ℕ} {x : G} : x ∈ (T.rel k).mk'.ker ↔ T.rel k x 1 := (T.rel k).eq
    refine ⟨fun k => (T.rel k).mk'.ker, ?_, fun i j hij x hx => ?_, fun k => inferInstance,
      fun i j => Subgroup.commutator_le.2 fun x hx y hy => ?_, h⟩
    · exact eq_top_iff.2 fun x _ => h1.2 (by rw [T.rel_zero]; trivial)
    · exact h1.2 (T.rel_antitone hij (h1.1 hx))
    · obtain _ | i := i
      · rw [zero_add]
        exact Subgroup.commutator_le_right _ _ (Subgroup.commutator_mem_commutator hx hy)
      obtain _ | j := j
      · exact Subgroup.commutator_le_left _ _ (Subgroup.commutator_mem_commutator hx hy)
      have h2 := (h _ _ _).1 (T.rel_mul_comm j i y⁻¹ x⁻¹ (h1.1 (inv_mem hy)) (h1.1 (inv_mem hx)))
      rw [show j + i + 2 = i + 1 + (j + 1) by omega] at h2
      simpa [commutatorElement_def, mul_assoc] using h2
  · rintro ⟨K, h0, ha, -, hK, hR⟩
    refine ⟨⟨R, eq_top_iff.2 fun x y _ => (hR 0 x y).2 (h0 ▸ Subgroup.mem_top _),
      fun i j hij x y h => (hR i x y).2 (ha hij ((hR j x y).1 h)), fun k x => Group.isUnit x,
      fun i j x y hx hy => (hR _ _ _).2 ?_⟩, rfl⟩
    have h1 := Subgroup.commutator_mem_commutator ((hR _ _ _).1 hy) ((hR _ _ _).1 hx)
    have h2 := hK _ _ h1
    rw [show j + 1 + (i + 1) = i + j + 2 by omega] at h2
    simpa [commutatorElement_def, mul_assoc] using h2
