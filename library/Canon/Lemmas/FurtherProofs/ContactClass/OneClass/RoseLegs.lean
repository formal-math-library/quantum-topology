/-
Roses of loops with clear legs are leg systems.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopLegs
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Rose

/-!
# Legs of roses

Loops at a point of a page with clear legs are joined to one closed curve, a rose.  Its legs are
those of the loops, so it is a leg system, whose exceptional parameters are those at which the rose
rests.

## Main definitions

* `FurtherProofs.ContactClass.roseTime r m k`: the time of the loop number `k` of a rose.

## Main results

* `FurtherProofs.ContactClass.IsLoopLegs.isLegSystem_rose`: the leg system.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {V : (x : M) → TangentSpace (𝓡 3) x}
  {Φ : ℝ → M → M} {w : M}

/-- The time of the loop number `k` at a parameter of a rose with `m` loops. -/
def roseTime (r : ℝ) (m : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  restTime r (m * x / (2 * Real.pi) - k)

/-- The time of a loop is smooth. -/
theorem contDiff_roseTime {r : ℝ} {m : ℕ} {k : ℤ} : ContDiff ℝ ∞ (roseTime r m k) :=
  contDiff_restTime.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)

/-- **Roses of loops with clear legs are leg systems.** -/
theorem IsLoopLegs.isLegSystem_rose {κ : Type*} {q : κ → ℝ → M} {t : κ → ℝ → ℝ} {N : ℕ} {l : ℕ → ℝ}
    {δ r₀ s₀ : ℝ} (h : IsLoopLegs π T V Φ w q t N l δ r₀ s₀) {m : ℕ} [NeZero m] (a : ZMod m ≃ κ)
    {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱ' : ϱ ≤ 1 / 2) :
    IsLegSystem π T V Φ (rose ϱ fun i => q (a i)) (rose ϱ fun i => t (a i)) N l δ r₀ s₀
      (restSet ϱ m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hpi := Real.pi_pos
  -- near each parameter the rose is a loop
  have hloop : ∀ x, ∃ k : ℤ, m * x / (2 * Real.pi) - k ∈ Ico (0 : ℝ) 1 ∧
      (∀ᶠ y in 𝓝 x, rose ϱ (fun i => q (a i)) y = q (a k) (roseTime ϱ m k y)) ∧
      ∀ᶠ y in 𝓝 x, rose ϱ (fun i => t (a i)) y = t (a k) (roseTime ϱ m k y) := fun x => by
    obtain ⟨k, hk, h1⟩ := exists_eventually_rose_eq (m := m) hϱ hϱ' x
    exact ⟨k, hk, h1 (fun i => h.apply_zero (a i)) fun i => h.apply_one (a i),
      h1 (fun i => (h.height_ends (a i)).1) fun i => (h.height_ends (a i)).2⟩
  have hmem : ∀ k x, roseTime ϱ m k x ∈ Icc (0 : ℝ) 1 := fun k x => restTime_mem hϱ hϱ' _
  have hset : ∀ {x : ℝ} {k : ℤ}, m * x / (2 * Real.pi) - k ∈ Ico (0 : ℝ) 1 →
      (x ∈ restSet ϱ m ↔ m * x / (2 * Real.pi) - k ≤ ϱ / 2 ∨
        1 - ϱ / 2 ≤ m * x / (2 * Real.pi) - k) := fun {x k} hk => by
    rw [restSet, mem_ofPred_eq, Int.fract_eq_iff.2 ⟨hk.1, hk.2, k, by ring⟩]
  have hrest : ∀ {x : ℝ} {k : ℤ}, m * x / (2 * Real.pi) - k ∈ Ico (0 : ℝ) 1 →
      (x ∈ restSet ϱ m ↔ roseTime ϱ m k x = 0 ∨ roseTime ϱ m k x = 1) := fun hk =>
    (hset hk).trans (restTime_eq_zero_or_one_iff hϱ hϱ').symm
  have hderiv : ∀ {x : ℝ} {k : ℤ}, m * x / (2 * Real.pi) - k ∈ Ico (0 : ℝ) 1 → x ∉ restSet ϱ m →
      ∃ c > 0, HasDerivAt (roseTime ϱ m k) c x := fun {x k} hk hx => by
    rw [hset hk, not_or, not_le, not_le] at hx
    have h1 : HasDerivAt (fun x : ℝ => m * x / (2 * Real.pi) - k) (m / (2 * Real.pi)) x := by
      simpa using (((hasDerivAt_id x).const_mul (m : ℝ)).div_const (2 * Real.pi)).sub_const (k : ℝ)
    exact ⟨_, mul_pos (deriv_restTime_pos hϱ hϱ' ⟨hx.1, hx.2⟩) (by positivity),
      ((contDiff_restTime.differentiable (by simp) _).hasDerivAt).comp x h1⟩
  have hvel : ∀ {x c : ℝ} {k : ℤ},
      (∀ᶠ y in 𝓝 x, rose ϱ (fun i => q (a i)) y = q (a k) (roseTime ϱ m k y)) →
      HasDerivAt (roseTime ϱ m k) c x →
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (rose ϱ fun i => q (a i)) x (1 : ℝ)) =
      c • (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q (a k)) (roseTime ϱ m k x) (1 : ℝ)) := fun {x c k} h1 h2 => by
    have h3 := (((h.contMDiffAt (a k) _ (hmem k x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      h2.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h1
    refine (DFunLike.congr_fun h3.mfderiv (1 : ℝ)).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q (a k)) (roseTime ϱ m k x))
      (show (ContinuousLinearMap.toSpanSingleton ℝ c) (1 : ℝ) = c • (1 : ℝ) by simp)).trans ?_
    exact map_smul _ c (1 : ℝ)
  have hdt : ∀ {x c : ℝ} {k : ℤ},
      (∀ᶠ y in 𝓝 x, rose ϱ (fun i => t (a i)) y = t (a k) (roseTime ϱ m k y)) →
      HasDerivAt (roseTime ϱ m k) c x →
      deriv (rose ϱ fun i => t (a i)) x = deriv (t (a k)) (roseTime ϱ m k x) * c :=
    fun {x c k} h1 h2 => ((((h.contDiffAt_height (a k) _ (hmem k x)).differentiableAt
      (by simp)).hasDerivAt.comp x h2).congr_of_eventuallyEq h1).deriv
  have habs : ∀ i ≤ N, ∀ u ∈ restSet ϱ m, δ < |rose ϱ (fun i => t (a i)) u - l i| :=
    fun i hi u hu => by
      obtain ⟨k, hk, -, h1⟩ := hloop u
      rw [h1.self_of_nhds]
      have h2 : t (a k) (roseTime ϱ m k u) = 0 := ((hrest hk).1 hu).elim
        (fun h3 => by rw [h3, (h.height_ends _).1]) fun h3 => by rw [h3, (h.height_ends _).2]
      rw [h2, zero_sub, abs_neg]
      exact h.lt_abs i hi
  refine ⟨contMDiff_rose hϱ hϱ' (fun i => h.apply_zero (a i)) (fun i => h.apply_one (a i))
    fun i => h.contMDiffAt (a i), rose_add, fun u hu => ?_, fun u => ?_, fun u => ?_,
    contMDiff_iff_contDiff.1 (contMDiff_rose hϱ hϱ' (fun i => (h.height_ends (a i)).1)
      (fun i => (h.height_ends (a i)).2) fun i u hu =>
        (h.contDiffAt_height (a i) u hu).contMDiffAt),
    rose_add, h.lt, fun u => ?_, habs, fun i hi u hu => ?_, fun i hi u hu => ?_,
    fun i hi u u' s hu hu' hs hs' he => ?_, fun i hi b c hbc hδ => ?_⟩
  · obtain ⟨k, hk, h1, -⟩ := hloop u
    obtain ⟨c, hc, h2⟩ := hderiv hk hu
    intro h0
    refine h.mfderiv_ne_zero (a k) _ (hmem k u) (ContinuousLinearMap.ext_ring ?_)
    have h3 := hvel h1 h2
    rw [h0] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hc.ne'
  · obtain ⟨k, hk, h1, -⟩ := hloop u
    exact h1.self_of_nhds ▸ h.page _ _ (hmem k u)
  · obtain ⟨k, hk, h1, -⟩ := hloop u
    exact h1.self_of_nhds ▸ h.lt_norm _ _ (hmem k u)
  · obtain ⟨k, hk, -, h1⟩ := hloop u
    exact h1.self_of_nhds ▸ h.height_mem _ _ (hmem k u)
  · obtain ⟨k, hk, -, h1⟩ := hloop u
    obtain ⟨c, hc, h2⟩ := hderiv hk fun h3 => (habs i hi u h3).not_ge hu
    rw [hdt h1 h2]
    exact mul_ne_zero (h.deriv_ne_zero i hi _ _ (hmem k u) (h1.self_of_nhds ▸ hu)) hc.ne'
  · intro x y hxy
    obtain ⟨k, hk, h1, h3⟩ := hloop u
    obtain ⟨c, hc, h2⟩ := hderiv hk fun h3 => (habs i hi u h3).not_ge hu
    rw [hvel h1 h2, smul_smul, h1.self_of_nhds] at hxy
    obtain ⟨h4, h5⟩ := h.eq_zero i hi _ _ (hmem k u) (h3.self_of_nhds ▸ hu) _ _ hxy
    exact ⟨(mul_eq_zero.1 h4).resolve_right hc.ne', h5⟩
  · obtain ⟨k, hk, h1, h2⟩ := hloop u
    obtain ⟨k', hk', h1', h2'⟩ := hloop u'
    rw [h2.self_of_nhds] at hu hs'
    rw [h2'.self_of_nhds] at hu'
    rw [h1.self_of_nhds, h1'.self_of_nhds] at he
    obtain ⟨h3, h4⟩ := h.clear i hi _ _ _ (hmem k u) _ (hmem k' u') s hu hu' hs hs' he
    refine ⟨h3, ?_⟩
    rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · by_cases hu0 : u ∈ restSet ϱ m
      · exact .inr ⟨hu0, (hrest hk').2 (h5 ▸ (hrest hk).1 hu0)⟩
      have hu0' : u' ∉ restSet ϱ m := fun h6 => hu0 ((hrest hk).2 (h5 ▸ (hrest hk').1 h6))
      rw [hset hk, not_or, not_le, not_le] at hu0
      rw [hset hk', not_or, not_le, not_le] at hu0'
      have h6 := (strictMonoOn_restTime hϱ hϱ').injOn ⟨hu0.1.le, hu0.2.le⟩
        ⟨hu0'.1.le, hu0'.2.le⟩ h5
      obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k k' m).1 (a.injective h4)
      have h7 : (k' : ℝ) - k = m * j := by exact_mod_cast hj
      have h8 : m * ((u' - u) / (2 * Real.pi)) = m * j := by
        rw [sub_div, mul_sub, ← mul_div_assoc, ← mul_div_assoc]
        linarith
      refine .inl ⟨j, ?_⟩
      linarith [(div_eq_iff Real.two_pi_pos.ne').1 (mul_left_cancel₀ hm.ne' h8)]
    · exact .inr ⟨(hrest hk).2 h4, (hrest hk').2 h5⟩
  · -- a curve near a level stays in one loop
    set k := ⌊m * b / (2 * Real.pi)⌋ with hk
    have hI : ∀ u ∈ Icc b c, m * u / (2 * Real.pi) - k ∈ Ico (0 : ℝ) 1 := fun u hu => by
      have h1 : m * b / (2 * Real.pi) ≤ m * u / (2 * Real.pi) := by gcongr; exact hu.1
      refine ⟨sub_nonneg.2 ((Int.floor_le _).trans h1), ?_⟩
      by_contra! h2
      have h3 : m * (2 * Real.pi * (k + 1) / m) / (2 * Real.pi) = (k + 1 : ℤ) := by
        push_cast
        field_simp
      have h4 : 2 * Real.pi * (k + 1) / m ∈ Icc b c := by
        have h5 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (m * b / (2 * Real.pi)))
        have h6 := (le_div_iff₀ Real.two_pi_pos).1 (le_sub_iff_add_le.1 h2)
        exact ⟨(le_div_iff₀ hm).2 (by linarith), ((div_le_iff₀ hm).2 (by linarith)).trans hu.2⟩
      refine (habs i hi _ ?_).not_ge (hδ _ h4)
      rw [restSet, mem_ofPred_eq, h3, Int.fract_intCast]
      exact .inl (by positivity)
    have hO : ∀ u ∈ Icc b c, u ∉ restSet ϱ m := fun u hu h1 => (habs i hi u h1).not_ge (hδ u hu)
    have hmono : MonotoneOn (roseTime ϱ m k) (Icc b c) := fun u hu u' hu' hle => by
      have h1 := hO u hu
      have h2 := hO u' hu'
      rw [hset (hI u hu), not_or, not_le, not_le] at h1
      rw [hset (hI u' hu'), not_or, not_le, not_le] at h2
      exact (strictMonoOn_restTime hϱ hϱ').monotoneOn ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩
        (by gcongr)
    have hlp : ∀ u ∈ Icc b c,
        (∀ᶠ y in 𝓝 u, rose ϱ (fun i => q (a i)) y = q (a k) (roseTime ϱ m k y)) ∧
        ∀ᶠ y in 𝓝 u, rose ϱ (fun i => t (a i)) y = t (a k) (roseTime ϱ m k y) := fun u hu => by
      obtain ⟨k', hk', h1⟩ := hloop u
      have h2 : ∀ {j : ℤ}, m * u / (2 * Real.pi) - j ∈ Ico (0 : ℝ) 1 →
          ⌊m * u / (2 * Real.pi)⌋ = j := fun hj =>
        Int.floor_eq_iff.2 ⟨by linarith [hj.1], by linarith [hj.2]⟩
      obtain rfl : k' = k := (h2 hk').symm.trans (h2 (hI u hu))
      exact h1
    obtain ⟨m', E, R, hf⟩ := h.foot i hi (a k) (roseTime ϱ m k b) (roseTime ϱ m k c)
      (hmono (left_mem_Icc.2 hbc) (right_mem_Icc.2 hbc) hbc)
      (Icc_subset_Icc (hmem k b).1 (hmem k c).2) fun v hv => by
        obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hbc
          (contDiff_roseTime (m := m)).continuous.continuousOn hv
        exact (hlp u hu).2.self_of_nhds ▸ hδ u hu
    refine ⟨m', E ∘ roseTime ϱ m k, R ∘ roseTime ϱ m k, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hf _ ⟨hmono (left_mem_Icc.2 hbc) hu hu.1,
      hmono hu (right_mem_Icc.2 hbc) hu.2⟩
    obtain ⟨x, hx, h5⟩ := hderiv (hI u hu) (hO u hu)
    refine ⟨h1.comp u contDiff_roseTime.contDiffAt, h2.comp u contDiff_roseTime.contDiffAt, ?_, ?_⟩
    · rw [((h1.differentiableAt (by simp)).hasDerivAt.comp u h5).deriv, hdt (hlp u hu).2 h5]
      nlinarith [mul_pos hx hx]
    · filter_upwards [h5.continuousAt.eventually h4, (hlp u hu).1] with y h6 h7
      rw [h7]
      exact h6

end FurtherProofs.ContactClass
