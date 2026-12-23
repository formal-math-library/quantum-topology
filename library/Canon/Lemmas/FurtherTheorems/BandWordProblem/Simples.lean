import Canon.Lemmas.Braid.DualSelfDuality
import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Cycles

/-!
# The permutations of the canonical factors

A canonical factor, that is, a simple element of the dual Garside structure of the braid group, is
stored by an algorithm as the table of its permutation. This file collects what the algorithm has
to know about these permutations.

## Main results

* `FurtherTheorems.BandWordProblem.isDescending_toPerm`: the permutation of a canonical factor
  runs through each of its cycles downwards.
* `FurtherTheorems.BandWordProblem.toPerm_injOn_simples`: a canonical factor is determined by its
  permutation.
* `FurtherTheorems.BandWordProblem.exists_meet`: the greatest common prefix of two canonical factors
  has the common refinement of their cycles as its cycles.
* `FurtherTheorems.BandWordProblem.dualGarside_mul_band_mul_inv`: conjugation of a band generator by
  `δ`.
-/

open Equiv

namespace FurtherTheorems.BandWordProblem

open Braid Braid.BraidGroup Braid.DualSimples

variable {n : ℕ}

/-- The permutation of a canonical factor runs through each of its cycles downwards: it sends a
strand `i` to the next smaller one of its cycle, and the least one to the greatest one. -/
theorem isDescending_toPerm {s : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    IsDescending (toPerm n s) := by
  intro i
  set j := toPerm n s i with hj
  have hij : (toPerm n s).SameCycle i j := ⟨1, by simp [hj]⟩
  by_cases hne : i = j
  · refine ⟨fun h => absurd h (by rw [← hne]; exact lt_irrefl i), fun _ k hk => ?_⟩
    have hfix : toPerm n s i = i := by rw [← hj, ← hne]
    have hki : k = i := by
      obtain ⟨m, hm⟩ := hk
      rw [← hm]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix m
    rw [hki, ← hne]
    exact ⟨le_rfl, le_rfl⟩
  have hle := (band_le_iff_sameCycle hs i j).2 hij
  have h1b : dualPrefixLE 1 (band i j) := one_le_iff.2 (band_mem_bandSubmonoid i j)
  have hs' := inv_mul_mem_simples hs h1b hle (dualPrefixLE_refl s)
  obtain ⟨hn, hmerge⟩ := sameCycle_band_mul_iff hne (one_le_iff.2 hs'.1)
    (by rwa [mul_inv_cancel_left])
  simp only [mul_inv_cancel_left] at hmerge
  have hfix : toPerm n ((band i j)⁻¹ * s) i = i := by
    rw [map_mul, map_inv, toPerm_band, Equiv.swap_inv, Equiv.Perm.mul_apply, ← hj,
      Equiv.swap_apply_right]
  have hsingle : ∀ k, (toPerm n ((band i j)⁻¹ * s)).SameCycle k i → k = i := by
    intro k hk
    obtain ⟨m, hm⟩ := hk.symm
    rw [← hm]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix m
  have hside : ∀ k, (toPerm n s).SameCycle i k → k ≠ i → k ≠ j →
      band i j * band j k ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
    intro k hk hki hkj
    have hjk : (toPerm n ((band i j)⁻¹ * s)).SameCycle j k := by
      rcases (hmerge i k).1 hk with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd (hsingle k h.symm) hki
      · exact h.symm
      · exact absurd h hn
    have hb := (band_le_iff_sameCycle hs' j k).2 hjk
    refine mem_simples_of_le hs
      (one_le_iff.2 (mul_mem (band_mem_bandSubmonoid i j) (band_mem_bandSubmonoid j k))) ?_
    rw [dualPrefixLE, mul_inv_rev, mul_assoc]
    exact hb
  refine ⟨fun hji k hk hki => ?_, fun hji k hk => ?_⟩
  · by_contra hlt
    have hkj : j < k := not_le.1 hlt
    have h := mem_Ioc_iff_of_mul_mem_simples hji (hside k hk hki.ne hkj.ne')
    exact lt_irrefl j (h.2 ⟨hkj, hki.le⟩).1
  · have hlt : i < j := lt_of_le_of_ne hji hne
    by_cases hki : k = i
    · subst hki
      exact ⟨le_rfl, hji⟩
    by_cases hkj : k = j
    · subst hkj
      exact ⟨hji, le_rfl⟩
    have h := hside k hk hki hkj
    rw [band_comm i j] at h
    obtain ⟨h1, h2⟩ := (mem_Ioc_iff_of_mul_mem_simples hlt h).1 ⟨hlt, le_rfl⟩
    exact ⟨h1.le, h2⟩

/-- A canonical factor is determined by its permutation. -/
theorem toPerm_injOn_simples :
    Set.InjOn (toPerm n) (Garside.simples (bandGenerators n) (dualGarside n)) := by
  intro s hs t ht h
  have h1 := (dualPrefixLE_iff_setoid_le hs ht).2 (by rw [h])
  have h2 := (dualPrefixLE_iff_setoid_le ht hs).2 (by rw [h])
  have h3 : (t⁻¹ * s)⁻¹ = s⁻¹ * t := by group
  exact (inv_mul_eq_one.1 (DualGarside.eq_one_of_mem_of_inv_mem h1 (by
    rw [← h3, inv_inv]; exact h2)))

/-- The greatest common prefix of two canonical factors: its cycles are the common refinement of
their cycles. -/
theorem exists_meet {a b : BraidGroup n}
    (ha : a ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hb : b ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    ∃ t ∈ Garside.simples (bandGenerators n) (dualGarside n),
      (∀ x y, (toPerm n t).SameCycle x y ↔
        (toPerm n a).SameCycle x y ∧ (toPerm n b).SameCycle x y) ∧
      dualPrefixLE t a ∧ dualPrefixLE t b ∧
        ∀ s ∈ Garside.simples (bandGenerators n) (dualGarside n),
          dualPrefixLE s a → dualPrefixLE s b → dualPrefixLE s t := by
  have hnc : (Perm.SameCycle.setoid (toPerm n a) ⊓
      Perm.SameCycle.setoid (toPerm n b)).IsNoncrossing := by
    intro w x y z h1 h2 h3 h4 h5
    exact ⟨isNoncrossing_setoid ha w x y z h1 h2 h3 h4.1 h5.1,
      isNoncrossing_setoid hb w x y z h1 h2 h3 h4.2 h5.2⟩
  obtain ⟨t, ht, he⟩ := exists_setoid_eq ⟨_, hnc⟩
  refine ⟨t, ht, fun x y => ?_, ?_, ?_, fun s hs hsa hsb => ?_⟩
  · exact Setoid.ext_iff.1 he x y
  · rw [dualPrefixLE_iff_setoid_le ht ha, he]
    exact inf_le_left
  · rw [dualPrefixLE_iff_setoid_le ht hb, he]
    exact inf_le_right
  · rw [dualPrefixLE_iff_setoid_le hs ht, he]
    exact le_inf ((dualPrefixLE_iff_setoid_le hs ha).1 hsa)
      ((dualPrefixLE_iff_setoid_le hs hb).1 hsb)

/-- Conjugation by `δ` sends the band generator of two strands to that of their images under the
permutation of `δ`. -/
theorem dualGarside_mul_band_mul_inv (t s : Fin n) :
    dualGarside n * band t s * (dualGarside n)⁻¹ =
      band (toPerm n (dualGarside n) t) (toPerm n (dualGarside n) s) := by
  rcases eq_or_ne t s with rfl | hts
  · rw [band_self, band_self, mul_one, mul_inv_cancel]
  refine toPerm_injOn_simples ?_ (band_mem_simples _ _) ?_
  · have hb := band_mem_simples t s
    refine ⟨DualGarside.dualGarside_conj_mem hb.1, ?_⟩
    have h := DualGarside.dualGarside_conj_mem hb.2
    have e : (dualGarside n * band t s * (dualGarside n)⁻¹)⁻¹ * dualGarside n =
        dualGarside n * ((band t s)⁻¹ * dualGarside n) * (dualGarside n)⁻¹ := by group
    rw [e]
    exact h
  · rw [map_mul, map_mul, map_inv, toPerm_band, toPerm_band]
    exact (Equiv.swap_apply_apply _ _ _).symm

/-- A band generator is moved across a power of `δ`. -/
theorem dualGarside_pow_mul_band (m : ℕ) (t s : Fin n) :
    dualGarside n ^ m * band t s = band ((toPerm n (dualGarside n) ^ m) t)
      ((toPerm n (dualGarside n) ^ m) s) * dualGarside n ^ m := by
  induction m generalizing t s with
  | zero => simp
  | succ m ih =>
    have h := dualGarside_mul_band_mul_inv t s
    rw [mul_inv_eq_iff_eq_mul] at h
    rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ, pow_succ (toPerm n _),
      Perm.mul_apply, Perm.mul_apply]

/-- The permutation of `δ` lowers the strands cyclically by one. -/
theorem toPerm_dualGarside_apply (i : Fin n) : (toPerm n (dualGarside n) i : ℕ) =
    if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1 := by
  split_ifs with h
  · have h0 : i = ⟨0, by omega⟩ := Fin.ext h
    rw [h0, toPerm_dualGarside_apply_zero]
  · rw [toPerm_dualGarside_apply_pos i (by omega)]

/-- The permutation of the power `δ ^ m` lowers the strands cyclically by `m`. -/
theorem toPerm_dualGarside_pow_apply {m : ℕ} (hm : m ≤ n) (t : Fin n) :
    ((toPerm n (dualGarside n) ^ m) t : ℕ) = if m ≤ (t : ℕ) then (t : ℕ) - m else t + n - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (by omega)
    have ht := t.isLt
    rw [pow_succ', Perm.mul_apply, toPerm_dualGarside_apply, h]
    split_ifs <;> omega

/-- The permutation of the power `δ ^ n` is the identity. -/
theorem toPerm_dualGarside_pow_self : toPerm n (dualGarside n) ^ n = 1 := by
  ext t
  have ht := t.isLt
  rw [toPerm_dualGarside_pow_apply le_rfl, if_neg (by omega), Perm.one_apply]
  omega

end FurtherTheorems.BandWordProblem
