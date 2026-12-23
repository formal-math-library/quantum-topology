import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.UnitInterval

/-!
# Factors along a line

Factors `v t x` are given for all `t` and all `x` near `t`, and `v t x = v t r * v r x` if `r` is
near `t`.  Then they are the quotients `h x / h t` of a function on the line.

## Main results

* `FurtherTheory.exists_primitive_of_periodic`: if the factors are periodic, then so is `h`, up to a
  constant factor.
-/

open Set Filter Topology

namespace FurtherTheory

variable {G : Type*} [CommGroup G] {v : ℝ → ℝ → G}
  (hv : ∀ t, ∀ᶠ r in 𝓝 t, ∀ᶠ x in 𝓝 r, v t x = v t r * v r x)

include hv

theorem exists_primitive_on_Icc {a b : ℝ} (hab : a ≤ b) :
    ∃ h : ℝ → G, ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝 t, h x = h t * v t x := by
  obtain ⟨t, ht₀, -, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i : ℝ => Subtype.val ⁻¹' interior {r | ∀ᶠ x in 𝓝 r, v i x = v i r * v r x})
    (fun i => isOpen_interior.preimage continuous_subtype_val)
    fun i _ => mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 (hv i)⟩
  have key (n : ℕ) : ∃ h : ℝ → G, ∀ s ∈ Icc a (t n : ℝ), ∀ᶠ x in 𝓝 s, h x = h s * v s x := by
    induction n with
    | zero =>
      refine ⟨v a, fun s hs => ?_⟩
      rw [ht₀, Icc_self, mem_singleton_iff] at hs
      exact hs ▸ (hv a).self_of_nhds
    | succ n ih =>
      obtain ⟨h, hh⟩ := ih
      obtain ⟨i, hi⟩ := ht n
      have hi' (s : ℝ) (h₁ : t n ≤ s) (h₂ : s ≤ t (n + 1)) : ∀ᶠ x in 𝓝 s, v i x = v i s * v s x :=
        interior_subset (s := {r | ∀ᶠ x in 𝓝 r, v i x = v i r * v r x})
          (hi (a := ⟨s, (t n).2.1.trans h₁, h₂.trans (t (n + 1)).2.2⟩) ⟨h₁, h₂⟩)
      refine ⟨fun x => if x ≤ t n then h x else h (t n) * (v i (t n))⁻¹ * v i x, fun s hs => ?_⟩
      rcases lt_trichotomy s (t n) with hst | rfl | hst
      · filter_upwards [gt_mem_nhds hst, hh s ⟨hs.1, hst.le⟩] with x hx hx'
        rw [if_pos hx.le, if_pos hst.le, hx']
      · filter_upwards [hh (t n) ⟨hs.1, le_rfl⟩, hi' (t n) le_rfl hs.2] with x hx hx'
        rw [if_pos le_rfl, hx, hx', mul_assoc, inv_mul_cancel_left, ite_self]
      · filter_upwards [lt_mem_nhds hst, hi' s hst.le hs.2] with x hx hx'
        rw [if_neg hx.not_ge, if_neg hst.not_ge, hx', mul_assoc _ (v i s)]
  obtain ⟨h, hh⟩ := key m
  rw [hm m le_rfl] at hh
  exact ⟨h, hh⟩

/-- Periodic factors along the line are the quotients of a function that is periodic up to a
constant factor. -/
theorem exists_primitive_of_periodic {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ t x, v (t + ℓ) (x + ℓ) = v t x) :
    ∃ (h : ℝ → G) (c : G), (∀ t, ∀ᶠ x in 𝓝 t, h x = h t * v t x) ∧ ∀ t, h (t + ℓ) = c * h t := by
  obtain ⟨h, hh⟩ := exists_primitive_on_Icc hv hℓ.le
  let c := h ℓ / h 0
  let H (x : ℝ) : G := c ^ toIcoDiv hℓ 0 x * h (toIcoMod hℓ 0 x)
  have hH (t : ℝ) : H (t + ℓ) = c * H t := by
    simp only [H]
    rw [toIcoDiv_add_right, toIcoMod_add_right, zpow_add_one, mul_comm _ c, mul_assoc]
  have hℓn (t : ℝ) : 𝓝 (t + ℓ) = map (· + ℓ) (𝓝 t) := ((Homeomorph.addRight ℓ).map_nhds_eq t).symm
  have hQ : Function.Periodic (fun t => ∀ᶠ x in 𝓝 t, H x = H t * v t x) ℓ := fun t => by
    simp only [hℓn, eventually_map, hH, hp, mul_assoc, mul_right_inj]
  refine ⟨H, c, fun t => ?_, hH⟩
  rw [← hQ.sub_zsmul_eq (toIcoDiv hℓ 0 t), self_sub_toIcoDiv_zsmul]
  have hs := toIcoMod_mem_Ico' hℓ t
  generalize toIcoMod hℓ 0 t = s at hs ⊢
  have hmem {x : ℝ} (hx : x ∈ Ico 0 ℓ) : H x = h x := by
    simp only [H]
    rw [toIcoDiv_eq_of_sub_zsmul_mem_Ico hℓ (n := 0) (by simpa using hx),
      (toIcoMod_eq_self hℓ).2 (by simpa using hx), zpow_zero, one_mul]
  rcases hs.1.eq_or_lt with rfl | hs₀
  · have h₁ := hh (0 + ℓ) (by simp [hℓ.le])
    rw [hℓn, eventually_map] at h₁
    filter_upwards [gt_mem_nhds hℓ, lt_mem_nhds (neg_lt_zero.2 hℓ), h₁, hh 0 ⟨le_rfl, hℓ.le⟩]
      with x hx hx' h₁ h₂
    rw [hmem hs]
    rcases le_or_gt 0 x with h0 | h0
    · rw [hmem ⟨h0, hx⟩, h₂]
    · rw [← mul_right_inj c, ← hH, hmem ⟨by linarith, by linarith⟩, h₁, hp, zero_add, ← mul_assoc,
        div_mul_cancel]
  · filter_upwards [lt_mem_nhds hs₀, gt_mem_nhds hs.2, hh s ⟨hs.1, hs.2.le⟩] with x h₁ h₂ h₃
    rw [hmem ⟨h₁.le, h₂⟩, hmem hs, h₃]

end FurtherTheory
