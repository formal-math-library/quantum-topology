/-
The exponentially narrow band of the lowest levels of perturbed models on tori.
-/
import Canon.Lemmas.Checks.EnergyLevel
import Canon.Lemmas.FurtherTheorems.TorusSplitting.ScalarBand
import Canon.Lemmas.FurtherTheorems.TorusSplitting.TorusGap

/-!
# The band of the lowest levels on tori

For commuting projections on a torus with topological order up to a length proportional to the size,
small exponentially decaying perturbations leave the lowest levels, as many as the dimension of the
ground space, in a band whose width is exponentially small in the size.

* `FurtherTheorems.TorusSplitting.exists_torus_band_le_exp`: the bound.
-/

open LatticeDynamics Finset Quantum Module Filter

namespace FurtherTheorems.TorusSplitting

/-- A Hamiltonian close to a scalar below a gap has its lowest levels close together. -/
theorem energyLevel_sub_le_of_norm_le {ι : Type*} [Fintype ι]
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH : IsSelfAdjoint H)
    {top i j : Fin (Fintype.card ι)} (hi : i ≤ top) (hj : j ≤ top) {e : ℂ} {δ : ℝ}
    (h : ‖H * gapProjection H (energyLevel H top) - e • gapProjection H (energyLevel H top)‖ ≤ δ) :
    energyLevel H j - energyLevel H i ≤ 2 * δ := by
  have key : ∀ i ≤ top, ‖(energyLevel H i : ℂ) - e‖ ≤ δ := fun i hi => by
    obtain ⟨v, hv1, hv⟩ := exists_eigenvector_energyLevel hH i
    have hp : gapProjection H (energyLevel H top) v = v := by
      rw [gapProjection, cfc_apply_eigenvector hH _ hv,
        Set.indicator_of_mem (Set.mem_Iic.2 (energyLevel_mono H hi))]
      simp
    have h1 := ((H * gapProjection H (energyLevel H top) -
      e • gapProjection H (energyLevel H top)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg v))
    rwa [sub_apply, mul_apply_eq_comp, smul_apply, hp, hv, ← sub_smul, norm_smul, hv1, mul_one,
      mul_one] at h1
  have h1 := norm_sub_le ((energyLevel H j : ℂ) - e) ((energyLevel H i : ℂ) - e)
  rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self (energyLevel H j - energyLevel H i), key i hi, key j hj]

/-- An exponential beats every power of the size. -/
theorem exists_pow_mul_exp_neg_le_one (C : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → C * (L + 2 : ℝ) ^ k * Real.exp (-(b * L)) ≤ 1 := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop (k := k) hb).bound
    (show 0 < (|C| + 1)⁻¹ * Real.exp (-(b * 2)) by positivity)
  have h2 : Tendsto (fun L : ℕ => (L + 2 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h2.eventually h1)
  refine ⟨L₀, fun L hL => ?_⟩
  have h3 := hL₀ L hL
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
    ← Real.exp_add, show -(b * 2) + b * (L + 2 : ℝ) = b * L by ring] at h3
  calc C * (L + 2 : ℝ) ^ k * Real.exp (-(b * L))
      ≤ (|C| + 1) * ((|C| + 1)⁻¹ * Real.exp (b * L)) * Real.exp (-(b * L)) := by
        gcongr
        linarith [le_abs_self C]
    _ = 1 := by
        rw [mul_inv_cancel_left₀ (by positivity), ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **The lowest levels lie in an exponentially narrow band.** -/
theorem exists_torus_band_le_exp (D r : ℕ) {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) :
    ∃ η > (0 : ℝ), η ≤ 1 ∧ ∃ κ > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L d : ℕ) [NeZero L], L₀ ≤ L →
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
      ∀ Lstar : ℝ, c * L ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
      ∀ w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
      (∀ u, ∀ n < L + 1, IsSelfAdjoint (w u n) ∧
        w u n ∈ operatorNet _ (fun _ => Fin d) (torusBall u n) ∧
        ‖w u n‖ ≤ η * Real.exp (-(μ * n))) →
      ∀ H, H = (∑ u, Q u) + ∑ u, ∑ n ∈ range (L + 1), w u n →
      ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
        (i : ℕ) < finrank ℂ (localGroundSpace (torusBall · r) Q univ) →
        (j : ℕ) < finrank ℂ (localGroundSpace (torusBall · r) Q univ) →
        energyLevel H j - energyLevel H i ≤ Real.exp (-(κ * L)) := by
  obtain ⟨η, hη0, hη1, hgap⟩ := exists_torus_gap D r hμ hc
  obtain ⟨C, κ, hC, hκ, hband⟩ :=
    exists_mul_gapProjection_sub_le (2 ^ D) (by positivity) D r hμ (one_half_pos (α := ℝ))
  obtain ⟨L₁, hL₁⟩ := exists_pow_mul_exp_neg_le_one (2 * (C * (1 + c) * Real.exp κ)) (4 * D + 3)
    (b := κ * c / 24) (by positivity)
  obtain ⟨L₂, hL₂⟩ := exists_nat_ge ((12 * (r : ℝ) + 12) / c)
  refine ⟨η, hη0, hη1, κ * c / 24, by positivity, max L₁ L₂, ?_⟩
  intro L d _ hL Q Lstar hLs hT w hw H hH i j hi hj
  have h := hT.1
  have hne := hT.2.1
  have hL1 := hL₁ L (le_trans (le_max_left _ _) hL)
  have hcL : 12 * (r : ℝ) + 12 ≤ c * L := by
    have h1 : (L₂ : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hL
    have h2 := hL₂.trans h1
    rw [div_le_iff₀ hc] at h2
    linarith
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases lt_or_ge d 2 with hd | hd
  · have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.2 (by omega)
    have h1 : Fintype.card ((Fin D → ZMod L) → Fin d) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2
      inferInstance
    rw [show j = i from Fin.ext (by omega), sub_self]
    exact (Real.exp_pos _).le
  have hkn := finrank_localGroundSpace_lt_card hd hT (le_trans (by linarith) hLs)
  set l := ⌊c * L / 12⌋₊ with hl
  have hl1 : (l : ℝ) ≤ c * L / 12 := Nat.floor_le (by positivity)
  have hl2 : c * L / 12 ≤ l + 1 := (Nat.lt_floor_add_one _).le
  have hrl : r ≤ l := Nat.le_floor (by linarith)
  set top : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)) :=
    ⟨finrank ℂ (localGroundSpace (torusBall · r) Q univ) - 1, by omega⟩ with htop
  have htop1 : (top : ℕ) + 1 = finrank ℂ (localGroundSpace (torusBall · r) Q univ) := by
    simp only [htop]
    omega
  have h₀ : IsSelfAdjoint (∑ u, Q u) :=
    isSelfAdjoint_sum_operator _ fun u _ => (h.isStarProjection u).isSelfAdjoint
  have hsa : ∀ w' : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d), (∀ u, ∀ n < L + 1, IsSelfAdjoint (w' u n)) →
      IsSelfAdjoint ((∑ u, Q u) + ∑ u, ∑ n ∈ range (L + 1), w' u n) := fun w' hw' =>
    IsSelfAdjoint.add (R := EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) h₀ (isSelfAdjoint_sum_operator _ fun u _ =>
        isSelfAdjoint_sum_operator _ fun n hn => hw' u n (mem_range.1 hn))
  obtain ⟨hHp, hgap₀⟩ := sum_mul_starProjection_localGroundSpace h
  have hp0 : gapProjection (∑ u, Q u) (energyLevel (∑ u, Q u) top) =
      (localGroundSpace (torusBall · r) Q univ).starProjection := by
    rw [energyLevel_eq_zero_of_lt_finrank h top (by omega)]
    exact gapProjection_eq_of_one_sub_le h₀ isStarProjection_starProjection hHp hgap₀
  obtain ⟨e, he⟩ := hband (torusGeometry D L) rfl rfl (isLocalNet_operatorNet _ (fun _ => Fin d))
    h.isStarProjection h.commute
    (fun u => mem_operatorNet_iff_support_subset.2 (h.support_subset u))
    (lev := fun a => energyLevel a top)
    (fun a b ha hb => Checks.EnergyLevel.abs_energyLevel_sub_le hb ha top) (L + 1)
    (fun n => η * Real.exp (-(μ * n)))
    (fun n => mul_le_of_le_one_left (Real.exp_pos _).le hη1)
    (fun w' hw' H' hH' => spectrum_inter_Ioo_eq_empty (hH' ▸ hsa w' fun u n hn => (hw' u n hn).1)
      htop1 fun i j hi hj => by
        rw [hH']
        exact hgap L d Q h hne hkn (by linarith) Lstar hLs hT (L + 1) w' hw' i j hi hj)
    (fun u => by
      rw [hp0, starProjection_localGroundSpace_univ h]
      exact mul_noncommProd_eq_zero h.isStarProjection h.commute (mem_univ u)) l hrl
    (fun x₀ a ha => by
      rw [hp0]
      refine (hT.2.2 (fun i => x₀ i - ((3 * l + 2 * r : ℕ) : ZMod L)) (2 * (3 * l + 2 * r) + 1)
        (Nat.le_add_left 1 _) (le_trans ?_ hLs)).1 a ?_
      · push_cast
        linarith
      · rw [← torusBall_eq_torusCube]
        exact mem_operatorNet_iff_support_subset.1 ha) w hw H hH
  have hHsa : IsSelfAdjoint H := hH ▸ hsa w fun u n hn => (hw u n hn).1
  refine (energyLevel_sub_le_of_norm_le hHsa (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))
    he).trans ?_
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hcard : (Fintype.card (Fin D → ZMod L) : ℝ) ^ 4 ≤ (L + 2 : ℝ) ^ (4 * D) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← pow_mul, mul_comm D 4]
    exact pow_le_pow_left₀ hL0 (by linarith) _
  have hl3 : (1 + l : ℝ) ≤ (1 + c) * (L + 2) := by nlinarith
  have hexp : Real.exp (-(κ * l)) ≤
      Real.exp κ * Real.exp (-(κ * c / 24 * L)) * Real.exp (-(κ * c / 24 * L)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hl2 hκ.le
    linarith
  calc 2 * (C * (Fintype.card (Fin D → ZMod L) ^ 4 * (1 + (L + 1 : ℕ)) ^ 2) * (1 + l) *
        Real.exp (-(κ * l)))
      ≤ 2 * (C * ((L + 2 : ℝ) ^ (4 * D) * (L + 2) ^ 2) * ((1 + c) * (L + 2)) *
        (Real.exp κ * Real.exp (-(κ * c / 24 * L)) * Real.exp (-(κ * c / 24 * L)))) := by
        rw [show (1 + ((L + 1 : ℕ) : ℝ)) = L + 2 by push_cast; ring]
        gcongr
    _ = 2 * (C * (1 + c) * Real.exp κ) * (L + 2 : ℝ) ^ (4 * D + 3) *
        Real.exp (-(κ * c / 24 * L)) * Real.exp (-(κ * c / 24 * L)) := by ring
    _ ≤ 1 * Real.exp (-(κ * c / 24 * L)) := mul_le_mul_of_nonneg_right hL1 (Real.exp_pos _).le
    _ = _ := one_mul _

end FurtherTheorems.TorusSplitting
