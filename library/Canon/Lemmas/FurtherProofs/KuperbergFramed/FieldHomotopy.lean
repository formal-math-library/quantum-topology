/-
Extension of homotopies of vector fields without zeros.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-!
# Extension of homotopies of vector fields without zeros

A homotopy of vector fields without zeros which is given off an open set extends over this set, if
near its boundary and at the ends it never has the direction of a given field without zeros.

## Main results

* `FurtherProofs.KuperbergFramed.exists_field_homotopy`: the extension.
-/

open Set Filter
open scoped Topology

namespace FurtherProofs.KuperbergFramed

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The non-negative multiples of a vector are the vectors of the same direction. -/
theorem forall_ne_smul_iff {u v : E} (hv : v ≠ 0) :
    (∀ c : ℝ, 0 ≤ c → u ≠ c • v) ↔ ‖v‖ • u - ‖u‖ • v ≠ 0 := by
  have hv' := norm_pos_iff.2 hv
  rw [sub_ne_zero]
  constructor
  · intro h h1
    refine h (‖u‖ / ‖v‖) (by positivity) ?_
    rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ hv'.ne']
  · rintro h c hc rfl
    refine h ?_
    rw [norm_smul, Real.norm_of_nonneg hc, smul_smul, mul_comm]

/-- **Extension of a homotopy of vector fields without zeros** over an open set `U`, on which a
family `V` of vector fields without zeros is given: near the other points and at the ends the
homotopy is no non-negative multiple of `V`. -/
theorem exists_field_homotopy [CompactSpace M] [T2Space M] {U : Set M} (hU : IsOpen U)
    {b V : unitInterval × M → E} (hb : Continuous b) (hV : ContinuousOn V (univ ×ˢ U))
    (hV0 : ∀ t, ∀ p ∈ U, V (t, p) ≠ 0)
    (h0 : ∀ p ∈ U, ∀ c : ℝ, 0 ≤ c → b (0, p) ≠ c • V (0, p))
    (h1 : ∀ p ∈ U, ∀ c : ℝ, 0 ≤ c → b (1, p) ≠ c • V (1, p))
    (hZ : ∀ t, ∀ p ∉ U, b (t, p) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (t, p), q.2 ∈ U → ∀ c : ℝ, 0 ≤ c → b q ≠ c • V q) :
    ∃ b' : unitInterval × M → E, Continuous b' ∧ (∀ q, b' q ≠ 0) ∧
      (∀ p, b' (0, p) = b (0, p)) ∧ (∀ p, b' (1, p) = b (1, p)) ∧
      ∀ t, ∀ p ∉ U, b' (t, p) = b (t, p) := by
  let C : Set (unitInterval × M) := {z | z.2 ∉ U ∨ z.1 = 0 ∨ z.1 = 1}
  have hC : IsClosed C := (hU.isClosed_compl.preimage continuous_snd).union
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const))
  have hVc : ∀ z : unitInterval × M, z.2 ∈ U → ContinuousAt V z := fun z hz =>
    hV.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz⟩)
  have hG : ∀ᶠ z in 𝓝ˢ C, b z ≠ 0 ∧ (z.2 ∈ U → ∀ c : ℝ, 0 ≤ c → b z ≠ c • V z) := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨t, p⟩ hz
    by_cases hp : p ∈ U
    · have h2 : ∀ c : ℝ, 0 ≤ c → b (t, p) ≠ c • V (t, p) := by
        rcases hz with h | rfl | rfl
        exacts [(h hp).elim, h0 p hp, h1 p hp]
      have h3 := ((hVc (t, p) hp).norm.smul hb.continuousAt).sub
        (hb.norm.continuousAt.smul (hVc (t, p) hp))
      filter_upwards [h3.eventually_ne ((forall_ne_smul_iff (hV0 t p hp)).1 h2),
        (hU.preimage continuous_snd).mem_nhds hp] with w hw hwU
      have h4 := (forall_ne_smul_iff (hV0 w.1 w.2 hwU)).2 hw
      exact ⟨fun h => h4 0 le_rfl (by rw [h, zero_smul]), fun _ => h4⟩
    · exact (hb.continuousAt.eventually_ne (hZ t p hp).1).and (hZ t p hp).2
  obtain ⟨G, hGo, hCG, hG⟩ := eventually_nhdsSet_iff_exists.1 hG
  obtain ⟨O, hO, hCO, hOG⟩ := normal_exists_closure_subset hC hGo hCG
  obtain ⟨l, hl0, hl1, hl⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hGo.isClosed_compl (disjoint_compl_right_iff_subset.2 hOG)
  have hlO : ∀ z ∈ O, l z = 0 := fun z hz => hl0 (subset_closure hz)
  have heq : ∀ z ∈ O, (1 - l z) • b z - l z • V z = b z := fun z hz => by simp [hlO z hz]
  have hlU : ∀ z, l z ≠ 0 → z.2 ∈ U := fun z hz => by
    by_contra h
    exact hz (hlO z (hCO (.inl h)))
  refine ⟨fun z => (1 - l z) • b z - l z • V z, continuous_iff_continuousAt.2 fun z => ?_,
    fun z h => ?_, fun p => heq _ (hCO (.inr (.inl rfl))), fun p => heq _ (hCO (.inr (.inr rfl))),
    fun t p hp => heq _ (hCO (.inl hp))⟩
  · by_cases hz : z.2 ∈ U
    · exact ((continuous_const.sub l.continuous).smul hb).continuousAt.sub
        (l.continuous.continuousAt.smul (hVc z hz))
    · exact hb.continuousAt.congr (eventually_of_mem (hO.mem_nhds (hCO (.inl hz)))
        fun w hw => (heq w hw).symm)
  · beta_reduce at h
    rcases (hl z).2.eq_or_lt with h2 | h2
    · rw [h2, sub_self, zero_smul, zero_sub, one_smul, neg_eq_zero] at h
      exact hV0 z.1 z.2 (hlU z (h2 ▸ one_ne_zero)) h
    · have hz : z ∈ G := by
        by_contra hz
        exact h2.ne (hl1 hz)
      have h3 : b z = (l z / (1 - l z)) • V z := by
        rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h, inv_smul_smul₀ (sub_pos.2 h2).ne']
      by_cases hz0 : l z = 0
      · exact (hG z hz).1 (by rw [h3, hz0, zero_div, zero_smul])
      · exact (hG z hz).2 (hlU z hz0) _ (div_nonneg (hl z).1 (sub_pos.2 h2).le) h3

end FurtherProofs.KuperbergFramed
