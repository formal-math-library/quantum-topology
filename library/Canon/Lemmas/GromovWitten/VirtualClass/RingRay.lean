/-
Rings with a ray in the complex plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.Connected

/-!
# Rings with a ray

A closed ring `r₁ ≤ |u| ^ m ≤ r₂` with the part of a ray that leads from a point near `0` to the
ring is compact and connected.  The radii and the rays can be chosen such that finitely many points
do not lie on them.

## Main definitions

* `GromovWitten.ringRay`: a ring with a part of a ray.

## Main results

* `GromovWitten.isPreconnected_ringRay`: it is connected.
* `GromovWitten.exists_ringRay`: rings and rays that avoid finite sets.
-/

open Filter Metric Set

namespace GromovWitten

/-- The ring `r₁ ≤ |u| ^ m ≤ r₂` and the part of the ray through `e` from the distance `s` to the
outer end of the ring. -/
def ringRay (m : ℕ) (r₁ r₂ : ℝ) (e : ℂ) (s : ℝ) : Set ℂ :=
  {u | ‖u‖ ^ m ∈ Icc r₁ r₂} ∪ (fun t : ℝ => (t : ℂ) * e) '' {t | s ≤ t ∧ t ^ m ≤ r₂}

variable {m : ℕ} {r₁ r₂ s : ℝ} {e : ℂ}

/-- A longer part of the ray. -/
theorem ringRay_subset {s' : ℝ} (h : s' ≤ s) : ringRay m r₁ r₂ e s ⊆ ringRay m r₁ r₂ e s' :=
  union_subset_union_right _ (image_mono fun _ ht => ⟨h.trans ht.1, ht.2⟩)

/-- Numbers with a bounded power are bounded. -/
theorem le_max_of_pow_le (hm : 0 < m) {t : ℝ} (h : t ^ m ≤ r₂) : t ≤ max 1 r₂ := by
  by_contra h'
  rw [not_le, max_lt_iff] at h'
  exact (h'.2.trans_le (le_self_pow₀ h'.1.le hm.ne')).not_ge h

/-- A closed ring is compact. -/
theorem isCompact_pow_mem_Icc (hm : 0 < m) (r₁ r₂ : ℝ) :
    IsCompact {u : ℂ | ‖u‖ ^ m ∈ Icc r₁ r₂} :=
  isCompact_of_isClosed_isBounded (isClosed_Icc.preimage (f := fun u : ℂ => ‖u‖ ^ m) (by fun_prop))
    (isBounded_iff_forall_norm_le.2 ⟨_, fun _ hu => le_max_of_pow_le hm hu.2⟩)

/-- A ring with a part of a ray is compact. -/
theorem isCompact_ringRay (hm : 0 < m) (hs : 0 ≤ s) : IsCompact (ringRay m r₁ r₂ e s) := by
  refine (isCompact_pow_mem_Icc hm _ _).union (.image (isCompact_of_isClosed_isBounded
    (isClosed_Ici.inter (isClosed_Iic.preimage (f := fun t : ℝ => t ^ m) (by fun_prop)))
      (isBounded_iff_forall_norm_le.2 ⟨max 1 r₂, fun t ht => ?_⟩)) (by fun_prop))
  rw [Real.norm_of_nonneg (hs.trans ht.1)]
  exact le_max_of_pow_le hm ht.2

variable (he : ‖e‖ = 1)
include he

/-- The absolute values are not larger than in the ring. -/
theorem norm_pow_le_of_mem_ringRay (hs : 0 ≤ s) {u : ℂ} (hu : u ∈ ringRay m r₁ r₂ e s) :
    ‖u‖ ^ m ≤ r₂ := by
  obtain hu | ⟨t, ht, rfl⟩ := hu
  · exact hu.2
  · simpa [he, abs_of_nonneg (hs.trans ht.1)] using ht.2

/-- A ray that does not begin at `0` does not contain it. -/
theorem zero_notMem_ringRay (hm : 0 < m) (hr₁ : 0 < r₁) (hs : 0 < s) :
    (0 : ℂ) ∉ ringRay m r₁ r₂ e s := by
  rintro (h | ⟨t, ht, h⟩)
  · simp only [mem_ofPred_eq, norm_zero, zero_pow hm.ne'] at h
    exact h.1.not_gt hr₁
  · obtain h | h := mul_eq_zero.1 h
    · exact (hs.trans_le ht.1).ne' (Complex.ofReal_eq_zero.1 h)
    · simp [h] at he

/-- A ring with a part of a ray is connected. -/
theorem isPreconnected_ringRay (hm : 0 < m) (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hsr : s ^ m ≤ r₂) : IsPreconnected (ringRay m r₁ r₂ e s) := by
  have hring : IsPreconnected {u : ℂ | ‖u‖ ^ m ∈ Icc r₁ r₂} := by
    have h1 : {u : ℂ | ‖u‖ ^ m ∈ Icc r₁ r₂} = (fun q : ℝ × ℂ => (q.1 : ℂ) * q.2) ''
        ({t : ℝ | 0 ≤ t ∧ t ^ m ∈ Icc r₁ r₂} ×ˢ sphere (0 : ℂ) 1) := by
      ext u
      constructor
      · intro hu
        have hu0 : u ≠ 0 := fun h => by
          simp only [h, norm_zero, zero_pow hm.ne', mem_ofPred_eq] at hu
          exact hu.1.not_gt hr₁
        refine ⟨(‖u‖, u / ‖u‖), ⟨⟨norm_nonneg _, hu⟩, ?_⟩, ?_⟩
        · simp [hu0]
        · exact mul_div_cancel₀ _ (by simpa using hu0)
      · rintro ⟨⟨t, v⟩, ⟨⟨ht0, ht⟩, hv⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hv
        simpa [hv, abs_of_nonneg ht0] using ht
    rw [h1]
    refine IsPreconnected.image (IsPreconnected.prod (OrdConnected.isPreconnected
      ⟨fun x hx y hy t ht => ?_⟩) (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _))
        _ (by fun_prop)
    have h0 : 0 ≤ t := hx.1.trans ht.1
    exact ⟨h0, hx.2.1.trans (pow_le_pow_left₀ hx.1 ht.1 m),
      (pow_le_pow_left₀ h0 ht.2 m).trans hy.2.2⟩
  -- the outer end of the ray
  have hr₂ : 0 ≤ r₂ := hr₁.le.trans hr
  set t := r₂ ^ ((m : ℝ)⁻¹)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr₂ _
  have htm : t ^ m = r₂ := Real.rpow_inv_natCast_pow hr₂ hm.ne'
  refine hring.union ((t : ℂ) * e) ?_ ⟨t, ⟨?_, htm.le⟩, rfl⟩ (.image (OrdConnected.isPreconnected
    ⟨fun x hx y hy c hc => ?_⟩) _ (by fun_prop))
  · simpa [he, abs_of_nonneg ht0, htm] using hr
  · exact le_of_pow_le_pow_left₀ hm.ne' ht0 (hsr.trans htm.ge)
  · exact ⟨hx.1.trans hc.1, (pow_le_pow_left₀ (hs.trans (hx.1.trans hc.1)) hc.2 m).trans hy.2⟩

omit he in
/-- **Rings and rays that avoid finite sets.** -/
theorem exists_ringRay {n : ℕ} (μ : Fin n → ℕ) {a b : ℝ} (hab : a < b) {B : Fin n → Set ℂ}
    (hB : ∀ k, (B k).Finite) : ∃ (r₁ r₂ : ℝ) (e : Fin n → ℂ), a < r₁ ∧ r₁ < r₂ ∧ r₂ < b ∧
      (∀ k, ‖e k‖ = 1) ∧ ∀ k, ∀ u ∈ B k, ‖u‖ ^ μ k ∉ Icc r₁ r₂ ∧
        (u ∈ ringRay (μ k) r₁ r₂ (e k) 0 → u = 0) := by
  -- the radii
  have hT : (⋃ k, (fun u => ‖u‖ ^ μ k) '' B k).Finite := finite_iUnion fun k => (hB k).image _
  obtain ⟨c, hc, hcT⟩ := ((Ioo_infinite hab).sdiff hT).nonempty
  obtain ⟨δ, hδ, hδc⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ioo_mem_nhds hc.1 hc.2)
    (hT.isClosed.isOpen_compl.mem_nhds hcT))
  have hsub : ∀ t, c - δ / 2 ≤ t → t ≤ c + δ / 2 → t ∈ Ioo a b ∩ _ := fun t h₁ h₂ => hδc <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- the rays
  have hray : ∀ k, ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ u ∈ B k, u / ‖u‖ ≠ e := fun k => by
    have h1 : (sphere (0 : ℂ) 1).Infinite :=
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).infinite_of_nontrivial
        ⟨1, by simp, -1, by simp, by norm_num⟩
    obtain ⟨e, he, heB⟩ := (h1.sdiff ((hB k).image fun u : ℂ => u / (‖u‖ : ℂ))).nonempty
    exact ⟨e, mem_sphere_zero_iff_norm.1 he, fun u hu h => heB ⟨u, hu, h⟩⟩
  choose e he hray using hray
  refine ⟨c - δ / 2, c + δ / 2, e, (hsub _ le_rfl (by linarith)).1.1, by linarith,
    (hsub _ (by linarith) le_rfl).1.2, he, fun k u hu => ?_⟩
  have hring : ‖u‖ ^ μ k ∉ Icc (c - δ / 2) (c + δ / 2) := fun h =>
    (hsub _ h.1 h.2).2 (mem_iUnion.2 ⟨k, u, hu, rfl⟩)
  refine ⟨hring, fun h => ?_⟩
  obtain h | ⟨t, ht, rfl⟩ := h
  · exact absurd h hring
  · by_contra h0
    refine hray k _ hu ?_
    have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul h0
    rw [norm_mul, he k, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1,
      mul_div_cancel_left₀ _ ht0]

end GromovWitten
