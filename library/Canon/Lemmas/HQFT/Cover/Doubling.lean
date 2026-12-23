import Canon.Lemmas.HQFT.Cover.Lifts
import Canon.Lemmas.HQFT.Loop.WindCirc

/-!
# Lifts of the circle through its double cover

The map `θ ↦ n θ` of the circle `ℝ/ℤ` is a covering map with finite fibres for `n ≠ 0`. Through
the double cover `θ ↦ 2 θ` the map `θ ↦ m θ` has no lift when `m` is odd and exactly two lifts
when `m` is even.

## Main statements

* `HQFT.Model.isCoveringMap_windCirc`, `HQFT.Model.finite_fiber_windCirc`: the map `θ ↦ n θ` is a
  covering map with finite fibres.
* `HQFT.Model.isEmpty_lifts_windCirc_two`: no lift of `θ ↦ m θ` through `θ ↦ 2 θ` for `m` odd.
* `HQFT.Model.card_lifts_windCirc_two`: two lifts of `θ ↦ m θ` through `θ ↦ 2 θ` for `m` even.
-/

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus

/-- The map `θ ↦ n θ` of the circle `ℝ/ℤ` is a covering map for `n ≠ 0`. -/
theorem isCoveringMap_windCirc {n : ℤ} (hn : n ≠ 0) : IsCoveringMap (windCirc n) :=
  haveI : NeZero n := ⟨hn⟩
  (AddCircle.isAddQuotientCoveringMap_zsmul_of_ne_zero (1 : ℝ) n).isCoveringMap

/-- The fibres of the map `θ ↦ n θ` of the circle `ℝ/ℤ` are finite for `n ≠ 0`. -/
theorem finite_fiber_windCirc {n : ℤ} (hn : n ≠ 0) (y : Circ) : Finite (windCirc n ⁻¹' {y}) := by
  have : DiscreteTopology (windCirc n ⁻¹' {y}) :=
    (isCoveringMap_windCirc hn y).discreteTopology_fiber
  have : CompactSpace (windCirc n ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (windCirc n).continuous).isCompact
  exact finite_of_compact_of_discrete

/-- The points of the circle `ℝ/ℤ` killed by doubling are `0` and `1 / 2`. -/
theorem two_zsmul_eq_zero_iff {x : Circ} :
    (2 : ℤ) • x = 0 ↔ x = 0 ∨ x = (((1 / 2 : ℝ) : ℝ) : Circ) := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (2 : ℤ) • ((t : ℝ) : Circ) = 0 at h
    rw [← AddCircle.coe_zsmul, (AddCircle.coe_eq_zero_iff (1 : ℝ))] at h
    obtain ⟨j, hj⟩ := h
    have hj' : (j : ℝ) = 2 * t := by simpa using hj
    obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' j
    · left
      change ((t : ℝ) : Circ) = 0
      rw [(AddCircle.coe_eq_zero_iff (1 : ℝ))]
      exact ⟨i, by push_cast at hj' ⊢; simp; linarith⟩
    · right
      change ((t : ℝ) : Circ) = _
      have ht : t = (1 / 2 : ℝ) + (i : ℝ) := by push_cast at hj'; linarith
      rw [ht, AddCircle.coe_add]
      have hi : (((i : ℝ) : ℝ) : Circ) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨i, by simp⟩
      rw [hi, add_zero]
  · rintro (rfl | rfl)
    · simp
    · rw [← AddCircle.coe_zsmul, (AddCircle.coe_eq_zero_iff (1 : ℝ))]
      exact ⟨1, by simp⟩

/-- A continuous map of the circle with values killed by doubling is constant. -/
theorem eq_of_two_zsmul_eq_zero {d : Circ → Circ} (hd : Continuous d)
    (h : ∀ θ, (2 : ℤ) • d θ = 0) (θ θ' : Circ) : d θ = d θ' := by
  have hT : (Set.univ : Set Circ).MapsTo d {0, (((1 / 2 : ℝ) : ℝ) : Circ)} := fun θ _ => by
    simpa using two_zsmul_eq_zero_iff.1 (h θ)
  exact isPreconnected_univ.constant_of_mapsTo (Set.toFinite _).isDiscrete hd.continuousOn hT
    (Set.mem_univ θ) (Set.mem_univ θ')

/-- The map `θ ↦ m θ` of the circle with `m` odd has no lift through the double cover
`θ ↦ 2 θ`. -/
theorem isEmpty_lifts_windCirc_two {m : ℤ} (hm : Odd m) :
    IsEmpty (Lifts (windCirc 2) (windCirc m)) := by
  refine ⟨fun G => ?_⟩
  obtain ⟨k, rfl⟩ := hm
  -- the lift of `t ↦ (2 k + 1) t` along the line, against `t ↦ k t + t / 2`
  let d : ℝ → Circ := fun t => G.1 (t : Circ) - (((k : ℝ) * t + t / 2 : ℝ) : Circ)
  have hd : Continuous d :=
    (G.1.continuous.comp (AddCircle.continuous_mk' 1)).sub
      ((AddCircle.continuous_mk' 1).comp (by fun_prop))
  have h2 : ∀ t, (2 : ℤ) • d t = 0 := fun t => by
    have hG : (2 : ℤ) • G.1 (t : Circ) = (2 * k + 1) • ((t : ℝ) : Circ) := G.2 (t : Circ)
    simp only [d, smul_sub, hG, ← AddCircle.coe_zsmul]
    rw [sub_eq_zero]
    congr 1
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have hT : (Set.univ : Set ℝ).MapsTo d {0, (((1 / 2 : ℝ) : ℝ) : Circ)} := fun t _ => by
    simpa using two_zsmul_eq_zero_iff.1 (h2 t)
  have h01 : d 0 = d 1 :=
    isPreconnected_univ.constant_of_mapsTo (Set.toFinite _).isDiscrete hd.continuousOn hT
      (Set.mem_univ 0) (Set.mem_univ 1)
  have h1 : (((1 : ℝ) : ℝ) : Circ) = ((0 : ℝ) : Circ) := by
    rw [AddCircle.coe_zero]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, by simp⟩
  have hk : ((((k : ℝ) * 1 + 1 / 2 : ℝ) : ℝ) : Circ) = (((1 / 2 : ℝ) : ℝ) : Circ) := by
    rw [AddCircle.coe_add]
    have : ((((k : ℝ) * 1 : ℝ) : ℝ) : Circ) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    rw [this, zero_add]
  simp only [d] at h01
  rw [h1, hk] at h01
  have h0 : ((((k : ℝ) * 0 + 0 / 2 : ℝ) : ℝ) : Circ) = 0 := by simp
  rw [h0, sub_zero] at h01
  exact half_ne_zero (by simpa using h01.symm)

/-- The map `θ ↦ m θ` of the circle with `m` even has exactly two lifts through the double cover
`θ ↦ 2 θ`: the maps `θ ↦ (m / 2) θ` and `θ ↦ (m / 2) θ + 1 / 2`. -/
theorem card_lifts_windCirc_two {m : ℤ} (hm : Even m) :
    Nat.card (Lifts (windCirc 2) (windCirc m)) = 2 := by
  obtain ⟨k, rfl⟩ := hm
  let G₀ : Lifts (windCirc 2) (windCirc (k + k)) :=
    ⟨windCirc k, fun θ => by simp only [windCirc_apply, smul_smul]; congr 1; ring⟩
  let G₁ : Lifts (windCirc 2) (windCirc (k + k)) :=
    ⟨⟨fun θ => k • θ + (((1 / 2 : ℝ) : ℝ) : Circ), by fun_prop⟩, fun θ => by
      show (2 : ℤ) • (k • θ + (((1 / 2 : ℝ) : ℝ) : Circ)) = (k + k) • θ
      rw [smul_add, two_zsmul_eq_zero_iff.2 (Or.inr rfl), add_zero, smul_smul]
      congr 1
      ring⟩
  refine Nat.card_eq_two_iff.2 ⟨G₀, G₁, fun h => ?_, ?_⟩
  · have h0 := congrArg (fun G : Lifts (windCirc 2) (windCirc (k + k)) => G.1 0) h
    simp only [G₀, G₁, windCirc_apply, ContinuousMap.coe_mk, smul_zero, zero_add] at h0
    exact half_ne_zero h0.symm
  · refine Set.eq_univ_of_forall fun G => ?_
    have hd : Continuous fun θ : Circ => G.1 θ - k • θ := G.1.continuous.sub (continuous_zsmul k)
    have h2 : ∀ θ : Circ, (2 : ℤ) • (G.1 θ - k • θ) = 0 := fun θ => by
      have hG : (2 : ℤ) • G.1 θ = (k + k) • θ := G.2 θ
      rw [smul_sub, hG, smul_smul, sub_eq_zero]
      congr 1
      ring
    have hc := eq_of_two_zsmul_eq_zero hd h2
    rcases two_zsmul_eq_zero_iff.1 (h2 0) with h0 | h0
    · refine Or.inl (Lifts.ext fun θ => ?_)
      have := (hc θ 0).trans h0
      exact sub_eq_zero.1 this
    · refine Or.inr (Lifts.ext fun θ => ?_)
      have := (hc θ 0).trans h0
      show G.1 θ = k • θ + _
      rw [← this]
      abel

end HQFT.Model

end
