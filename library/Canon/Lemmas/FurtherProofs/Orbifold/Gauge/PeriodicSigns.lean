/-
Unit quaternions over a covering space which are given up to their signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitSigns

/-!
# Signs over covering spaces

Let unit quaternions be given up to their signs off a subset of a space which does not separate it,
such that near each point the signs can be chosen continuously.  Over a simply connected space over
the given one there is a continuous choice, and a deck transformation changes all signs or none.

## Main definition

* `FurtherProofs.Orbifold.IsSignedNear V O p r u x`: continuous choices of the signs near a point.

## Main result

* `FurtherProofs.Orbifold.exists_signs_of_deck`
-/

open scoped Quaternion
open Set Filter Topology

namespace FurtherProofs.Orbifold

variable {M κ : Type*} [TopologicalSpace M] {V : Set M} {O : κ → Set M} {p : κ → M → ℍ[ℝ]}
  {r u u' : M → ℍ[ℝ]} {x : M}

/-- At the points of `V` near `x` the quaternions `u` are `r` up to the sign, and they are
continuous with respect to the given ones. -/
def IsSignedNear (V : Set M) (O : κ → Set M) (p : κ → M → ℍ[ℝ]) (r u : M → ℍ[ℝ]) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ V → (u y = r y ∨ u y = -r y) ∧
    ∀ k, y ∈ O k → ContinuousAt (fun z => (p k z)⁻¹ * u z) y

variable (hV : IsOpen V) (hVO : V ⊆ ⋃ k, O k) (hp : ∀ k y, p k y ≠ 0) (hr : ∀ y, r y ≠ 0)
include hV hVO hp hr

/-- Two choices of the signs near a point are equal or opposite. -/
private theorem IsSignedNear.eq_or_eq_neg (h : IsSignedNear V O p r u x)
    (h' : IsSignedNear V O p r u' x)
    (hx : ∀ N ∈ 𝓝 x, ∃ N' ⊆ N, IsOpen N' ∧ x ∈ N' ∧ IsPreconnected (N' ∩ V)) :
    (∀ᶠ y in 𝓝 x, y ∈ V → u' y = u y) ∨ ∀ᶠ y in 𝓝 x, y ∈ V → u' y = -u y := by
  obtain ⟨N, hNu, hN, hxN, hc⟩ := hx _ (h.and h')
  have h0 {y} (hy : y ∈ N ∩ V) : u y ≠ 0 := by
    rcases ((hNu hy.1).1 hy.2).1 with h | h <;> simp [h, hr]
  have h1 {y} (hy : y ∈ N ∩ V) : (∀ᶠ z in 𝓝 y, u' z = u z) ∨ ∀ᶠ z in 𝓝 y, u' z = -u z := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hVO hy.2)
    have h2 (z : M) : (p k z)⁻¹ ≠ 0 := inv_ne_zero (hp k z)
    refine (eventually_eq_or_eq_neg (((hNu hy.1).1 hy.2).2 k hk) (((hNu hy.1).2 hy.2).2 k hk)
      (mul_ne_zero (h2 y) (h0 hy)) ?_).imp (fun h => h.mono fun z hz => mul_left_cancel₀ (h2 z) hz)
      fun h => h.mono fun z hz => mul_left_cancel₀ (h2 z) (by rw [hz, mul_neg])
    filter_upwards [(hN.inter hV).mem_nhds hy] with z hz
    rcases ((hNu hz.1).1 hz.2).1 with h | h <;> rcases ((hNu hz.1).2 hz.2).1 with h' | h' <;>
      simp [h, h']
  refine (isPreconnected_iff_subset_of_disjoint.1 hc _ _ isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds (fun y hy => h1 hy) ?_).imp (fun h => ?_) fun h => ?_
  · refine eq_empty_of_forall_notMem fun y hy => h0 hy.1 ?_
    have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
    exact self_eq_neg.1 (hy.2.1.self_of_nhds.symm.trans hy.2.2.self_of_nhds)
  · filter_upwards [hN.mem_nhds hxN] with y hy hyV using (h ⟨hy, hyV⟩).self_of_nhds
  · filter_upwards [hN.mem_nhds hxN] with y hy hyV using (h ⟨hy, hyV⟩).self_of_nhds

/-- **Signs over a simply connected space** `C` over `M`.  If the signs can be chosen continuously
near each point, then there is a continuous choice over `C`.  The transformation `τ` of `C` over `M`
changes all signs, or none. -/
theorem exists_signs_of_deck {C : Type*} [TopologicalSpace C] [SimplyConnectedSpace C]
    [LocallyPathConnectedSpace C] {β : C → M} (hβ : Continuous β) {τ : C → C} (hτ : Continuous τ)
    (hβτ : ∀ z, β (τ z) = β z) (hd : ∀ z, β z ∈ closure V)
    (hc : ∀ z, ∀ N ∈ 𝓝 (β z), ∃ N' ⊆ N, IsOpen N' ∧ β z ∈ N' ∧ IsPreconnected (N' ∩ V))
    (hu : ∀ z, ∃ u, IsSignedNear V O p r u (β z)) :
    ∃ (s : C → ℍ[ℝ]) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ z, s z = r (β z) ∨ s z = -r (β z)) ∧
      (∀ k z, β z ∈ V → β z ∈ O k → ContinuousAt (fun z => (p k (β z))⁻¹ * s z) z) ∧
      ∀ z, β z ∈ V → s (τ z) = σ • s z := by
  classical
  have hu' : ∀ y ∈ range β, ∃ u, IsSignedNear V O p r u y := by
    rintro _ ⟨z, rfl⟩
    exact hu z
  choose! u hu using hu'
  choose N hN hNo hiN using fun i => eventually_nhds_iff.1 (hu (β i) ⟨i, rfl⟩)
  have h0 {i y} (hy : y ∈ N i) (hyV : y ∈ V) : u (β i) y ≠ 0 := by
    rcases (hN i y hy hyV).1 with h | h <;> simp [h, hr]
  -- near each point two choices are equal or opposite
  have h1 {i j z} (hi : β z ∈ N i) (hj : β z ∈ N j) : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      ∀ᶠ y in 𝓝 (β z), y ∈ V → u (β j) y = c • u (β i) y := by
    rcases IsSignedNear.eq_or_eq_neg hV hVO hp hr (mem_of_superset ((hNo i).mem_nhds hi) (hN i))
      (mem_of_superset ((hNo j).mem_nhds hj) (hN j)) (hc z) with h | h
    · exact ⟨1, .inl rfl, h.mono fun y hy hyV => by rw [hy hyV, one_smul]⟩
    · exact ⟨-1, .inr rfl, h.mono fun y hy hyV => by rw [hy hyV, neg_one_smul]⟩
  have h2 {z} {a b : ℝ} (h : ∀ᶠ y in 𝓝 (β z), y ∈ V → a • u (β z) y = b • u (β z) y) : a = b := by
    obtain ⟨y, ⟨hy, hyN⟩, hyV⟩ := mem_closure_iff_nhds.1 (hd z) _
      (h.and ((hNo z).mem_nhds (hiN z)))
    exact smul_left_injective ℝ (h0 hyN hyV) (hy hyV)
  -- compare with the choice which belongs to the point
  have h3 (i z : C) : ∃ c : ℝ, β z ∈ N i → (c = 1 ∨ c = -1) ∧
      ∀ᶠ y in 𝓝 (β z), y ∈ V → u (β i) y = c • u (β z) y := by
    by_cases hi : β z ∈ N i
    · obtain ⟨c, hc⟩ := h1 (hiN z) hi
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose f hf using h3
  obtain ⟨ε, hε, hεc, hεf⟩ := exists_signs_of_simplyConnected (A := fun i => β ⁻¹' N i) (f := f)
    (fun i => (hNo i).preimage hβ) (fun z => ⟨z, hiN z⟩) fun i j z ⟨hi, hj⟩ => by
      obtain ⟨c, hc, h4⟩ := h1 hi hj
      have h5 : ∀ᶠ w in 𝓝 z, f j w = c * f i w := by
        filter_upwards [hβ.continuousAt.eventually h4.eventually_nhds,
          ((hNo i).preimage hβ).mem_nhds hi, ((hNo j).preimage hβ).mem_nhds hj] with w hw hwi hwj
        refine h2 (z := w) ?_
        filter_upwards [hw, (hf i w hwi).2, (hf j w hwj).2] with y hy hyi hyj hyV
        rw [← hyj hyV, hy hyV, hyi hyV, mul_smul]
      refine ⟨by rcases (hf i z hi).1 with h | h <;> simp [h], ?_⟩
      rcases hc with rfl | rfl
      · exact .inl (by simpa using h5)
      · exact .inr (by simpa using h5)
  have hff (z : C) : f z z = 1 := h2 ((hf z z (hiN z)).2.mono fun y hy hyV => by
    rw [← hy hyV, one_smul])
  have hεε {i z} (hi : β z ∈ N i) : ε z z = ε i z * f i z := by
    simpa [hff] using hεf z i z ⟨hiN z, hi⟩
  let s (z : C) : ℍ[ℝ] := ε z z • if β z ∈ V then u (β z) (β z) else r (β z)
  have hs {i z} (hi : β z ∈ N i) (hz : β z ∈ V) : s z = ε i z • u (β i) (β z) := by
    simp only [s, if_pos hz]
    rw [(hf i z hi).2.self_of_nhds hz, hεε hi, mul_smul]
  have hε2 (i z : C) : ε i z * ε i z = 1 := by rcases hε i z with h | h <;> simp [h]
  -- the signs after the transformation
  have hfτ {i z} (hi : β z ∈ N i) : f i (τ z) = f i z := h2 (z := z) (by
    have h4 := (hf i (τ z) (by rwa [hβτ])).2
    rw [hβτ] at h4
    filter_upwards [h4, (hf i z hi).2] with y hy hy' hyV
    rw [← hy hyV, hy' hyV])
  have hρ : IsLocallyConstant fun z => ε z (τ z) * ε z z := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    filter_upwards [((hNo z).preimage hβ).mem_nhds (hiN z), hεc z z (hiN z),
      hτ.continuousAt.eventually (hεc z (τ z) (by rw [mem_preimage, hβτ]; exact hiN z))]
      with w hw h4 h5
    have h6 := hεf w z (τ w) ⟨by rw [mem_preimage, hβτ]; exact hiN w, by rwa [mem_preimage, hβτ]⟩
    rw [hfτ (hiN w), hfτ hw, hff, smul_eq_mul, smul_eq_mul, mul_one] at h6
    have h7 : f z w * f z w = 1 := by rcases (hf z w hw).1 with h | h <;> simp [h]
    rw [h6, hεε hw, mul_mul_mul_comm, h7, mul_one, h4, h5]
  obtain ⟨z₀⟩ : Nonempty C := inferInstance
  refine ⟨s, ε z₀ (τ z₀) * ε z₀ z₀, ?_, fun z => ?_, fun k z hz hk => ?_, fun z hz => ?_⟩
  · rcases hε z₀ (τ z₀) with h | h <;> rcases hε z₀ z₀ with h' | h' <;> simp [h, h']
  · by_cases hz : β z ∈ V
    · rw [hs (hiN z) hz]
      rcases hε z z with h | h <;> rcases (hN z _ (hiN z) hz).1 with h' | h' <;> simp [h, h']
    · rcases hε z z with h | h <;> simp [s, hz, h]
  · refine ((((hN z _ (hiN z) hz).2 k hk).comp hβ.continuousAt).const_smul (ε z z)).congr ?_
    filter_upwards [((hNo z).preimage hβ).mem_nhds (hiN z), hεc z z (hiN z),
      (hV.preimage hβ).mem_nhds hz] with w hw h4 h5
    rw [hs hw h5, h4, mul_smul_comm]
    rfl
  · rw [hs (i := z) (z := τ z) (by rw [hβτ]; exact hiN z) (by rwa [hβτ]), hs (hiN z) hz, hβτ,
      hρ.apply_eq_of_preconnectedSpace z₀ z, smul_smul, mul_assoc, hε2, mul_one]

end FurtherProofs.Orbifold
