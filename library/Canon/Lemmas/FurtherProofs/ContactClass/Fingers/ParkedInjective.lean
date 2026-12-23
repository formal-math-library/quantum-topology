/-
The curves of the isotopy that parks the fingers are simple.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FingeredKnot
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem

/-!
# Parked curves are simple

At all times of the isotopy that parks the fingers of a leg system, the curve has only the
exceptional double points.

## Main results

* `FurtherProofs.ContactClass.eq_of_parkedCurve_eq`: the curves are simple.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

namespace IsNodes

variable {t Θ W : ℝ → ℝ} {Z : Set ℝ} {m : ℕ} {b ρ : ℤ → ℝ} {a K u v : ℝ}

/-- Off the zones nothing is folded. -/
theorem fold_eq_self (hN : IsNodes t Z m b ρ Θ W) (hu : ∀ k, 4 * ρ k ≤ |u - b k|) :
    fingerFold b ρ u = u := by
  rw [fingerFold, foldProfile_eq_self (hN.le_abs_div (hu _)),
    mul_div_cancel₀ _ (hN.radius_pos _).ne', add_sub_cancel]

/-- Off the zones nothing rises. -/
theorem rise_eq_zero (hN : IsNodes t Z m b ρ Θ W) (hu : ∀ k, 4 * ρ k ≤ |u - b k|) :
    fingerRise b ρ u = 0 :=
  riseProfile_eq_zero (hN.le_abs_div (hu _))

/-- During the isotopy the places in a zone stay in it. -/
theorem abs_place_sub_lt (hN : IsNodes t Z m b ρ Θ W) (ha : a ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (hu : |u - b k| < 4 * ρ k) : |(1 - a) * u + a * fingerFold b ρ u - b k| < 4 * ρ k := by
  have h0 := hN.radius_pos k
  have h1 : |(u - b k) / ρ k| < 4 := by rwa [abs_div, abs_of_pos h0, div_lt_iff₀ h0]
  have h2 : |fingerFold b ρ u - b k| < 4 * ρ k := by
    rw [fingerFold, hN.nodeIndex_eq_of_abs_le (hu.le.trans (by linarith)), add_sub_cancel_left,
      abs_mul, abs_of_pos h0, mul_comm]
    exact mul_lt_mul_of_pos_right (abs_foldProfile_lt h1) h0
  have h3 := (convex_ball (b k) (4 * ρ k)) (mem_ball_iff_norm.2 hu) (mem_ball_iff_norm.2 h2)
    (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel 1 a)
  exact mem_ball_iff_norm.1 h3

/-- The places during the isotopy are near the parameters. -/
theorem isNear_place (hN : IsNodes t Z m b ρ Θ W) (ha : a ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    IsNear b ρ u ((1 - a) * u + a * fingerFold b ρ u) := by
  by_cases h : ∃ k, |u - b k| < 4 * ρ k
  · obtain ⟨k, hk⟩ := h
    exact Or.inr ⟨k, hk.le, (hN.abs_place_sub_lt ha hk).le⟩
  · push Not at h
    rw [hN.fold_eq_self h]
    exact Or.inl (by ring)

/-- If a point has left the curve, the place lies over the set of the nodes. -/
theorem place_mem (hN : IsNodes t Z m b ρ Θ W) (ha : a ∈ Icc (0 : ℝ) 1)
    (hu : W u + fingerRise b ρ u ≠ 0) : (1 - a) * u + a * fingerFold b ρ u ∈ Z := by
  by_cases h : ∃ k, |u - b k| < 4 * ρ k
  · obtain ⟨k, hk⟩ := h
    exact hN.mem k _ ((hN.abs_place_sub_lt ha hk).le.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (hN.radius_pos k).le))
  · push Not at h
    rw [hN.fold_eq_self h, ← _root_.add_mul, sub_add_cancel, one_mul]
    rw [hN.rise_eq_zero h, add_zero] at hu
    by_contra h1
    exact hu (hN.depth_eq_zero u h1).self_of_nhds

/-- **Points of the parked curve with the same coordinates are equal.** -/
theorem eq_of_place_eq (hN : IsNodes t Z m b ρ Θ W) (ht : Differentiable ℝ t)
    (ht0 : ∀ u ∈ Z, deriv t u ≠ 0) (hK : 0 < K) (ha : a ∈ Icc (0 : ℝ) 1)
    (h1 : (1 - a) * t u + a * Θ u = (1 - a) * t v + a * Θ v)
    (h2 : a * (K * (W u + fingerRise b ρ u)) = a * (K * (W v + fingerRise b ρ v)))
    (h3 : (1 - a) * u + a * fingerFold b ρ u = (1 - a) * v + a * fingerFold b ρ v) : u = v := by
  by_cases hu : ∃ k, |u - b k| < 4 * ρ k
  swap
  · push Not at hu
    by_cases hv : ∃ k, |v - b k| < 4 * ρ k
    · obtain ⟨k, hk⟩ := hv
      have h4 := hN.abs_place_sub_lt ha hk
      rw [← h3, hN.fold_eq_self hu, ← _root_.add_mul, sub_add_cancel, one_mul] at h4
      exact absurd h4 (hu k).not_gt
    · push Not at hv
      rwa [hN.fold_eq_self hu, hN.fold_eq_self hv, ← _root_.add_mul, ← _root_.add_mul,
        sub_add_cancel, one_mul, one_mul] at h3
  obtain ⟨k, hk⟩ := hu
  have h0 := hN.radius_pos k
  have hX := hN.abs_place_sub_lt ha hk
  obtain ⟨k', hk'⟩ : ∃ k, |v - b k| < 4 * ρ k := by
    by_contra! hv
    rw [h3, hN.fold_eq_self hv, ← _root_.add_mul, sub_add_cancel, one_mul] at hX
    exact absurd hX (hv k).not_gt
  obtain rfl : k' = k := by
    have h4 := hN.abs_place_sub_lt ha hk'
    rw [← h3] at h4
    exact (hN.nodeIndex_eq_of_abs_le (h4.le.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (hN.radius_pos k').le))).symm.trans
      (hN.nodeIndex_eq_of_abs_le (hX.le.trans (by linarith)))
  have hku := hN.nodeIndex_eq_of_abs_le (hk.le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) h0.le))
  have hkv := hN.nodeIndex_eq_of_abs_le (hk'.le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) h0.le))
  rcases ha.1.eq_or_lt with rfl | ha0
  · simpa using h3
  have h4 : fingerRise b ρ u = fingerRise b ρ v := by
    have h5 := mul_left_cancel₀ hK.ne' (mul_left_cancel₀ ha0.ne' h2)
    rwa [hN.depth_eq_depth (hk.le.trans (mul_le_mul_of_nonneg_right (by norm_num) h0.le)),
      hN.depth_eq_depth (hk'.le.trans (mul_le_mul_of_nonneg_right (by norm_num) h0.le)),
          add_left_cancel_iff] at h5
  rcases ha.2.eq_or_lt with rfl | ha1
  · -- the end of the isotopy: the two sides of a finger have different phases
    simp only [sub_self, zero_mul, zero_add, one_mul] at h1 h3
    rw [fingerRise, fingerRise, hku, hkv] at h4
    rw [fingerFold, fingerFold, hku, hkv, add_left_cancel_iff, mul_right_inj' h0.ne'] at h3
    have h5 : ∀ {u v : ℝ}, (u - b k') / ρ k' < -3 ∧ 3 < (v - b k') / ρ k' →
        |u - b k'| < 4 * ρ k' → |v - b k'| < 4 * ρ k' → Θ u ≠ Θ v :=
      fun {u v} h hu hv => by
        obtain ⟨h5, h6⟩ := h
        rw [div_lt_iff₀ h0] at h5
        rw [lt_div_iff₀ h0] at h6
        have h7 := hN.lt k'
        have h8 := hN.lt (k' - 1)
        have h9 := hN.radius_pos (k' + 1)
        have h10 := hN.radius_pos (k' - 1)
        rw [sub_add_cancel] at h8
        have h11 := (abs_lt.1 hu).1
        have h12 := (abs_lt.1 hv).2
        rw [hN.phase_eq_of_mem (k := k' - 1) (u := u) (v := b k' - ρ k')
            (by rw [sub_add_cancel]; constructor <;> linarith)
            (by rw [sub_add_cancel]; constructor <;> linarith),
          hN.phase_eq_of_mem (k := k') (u := v) (v := b k' + ρ k')
            (by constructor <;> linarith) (by constructor <;> linarith)]
        exact hN.phase_ne k'
    rcases eq_of_foldProfile_eq h3 h4 with h6 | h6 | h6
    · rwa [div_left_inj' h0.ne', sub_left_inj] at h6
    · exact absurd h1 (h5 h6 hk hk')
    · exact absurd h1.symm (h5 h6 hk' hk)
  · -- before it the angle is injective on the zone, which is one interval
    have hd : ∀ x, HasDerivAt (fun u => (1 - a) * t u + a * Θ u)
        ((1 - a) * deriv t x + a * deriv Θ x) x := fun x =>
      ((ht x).hasDerivAt.const_mul (1 - a)).add
        ((hN.contDiff_phase.differentiable (by simp) x).hasDerivAt.const_mul a)
    have key : ∀ {u v : ℝ}, |u - b k'| < 4 * ρ k' → |v - b k'| < 4 * ρ k' →
        (1 - a) * t u + a * Θ u = (1 - a) * t v + a * Θ v → ¬u < v := fun {u v} hu hv h huv => by
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero huv
        (fun x _ => (hd x).continuousAt.continuousWithinAt) h fun x _ => hd x
      have h5 := ht0 c (hN.mem k' c (abs_le.2 ⟨by linarith [(abs_lt.1 hu).1, hc.1],
        by linarith [(abs_lt.1 hv).2, hc.2]⟩))
      have h6 := congrArg (· * deriv t c) hc0
      simp only [zero_mul] at h6
      nlinarith [mul_pos (sub_pos.2 ha1) (mul_self_pos.2 h5),
        mul_nonneg ha0.le (hN.deriv_mul_nonneg c)]
    exact le_antisymm (not_lt.1 (key hk' hk h1.symm)) (not_lt.1 (key hk hk' h1))

end IsNodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {q : ℝ → M} {t Θ W : ℝ → ℝ}
  {O : Set ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ : ℝ}

/-- Points of the legs at the same place have the same angle, and the legs meet. -/
theorem IsLegFlow.flow_eq_of_legMap_eq (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) (hq : ∀ u, q u ∉ (⋃ i, range (L i)) ∧ π (q u) = -1)
    {p p' : ℝ × ℝ × ℝ} (hp : |p.1| < 1 / 4) (hp' : |p'.1| < 1 / 4)
    (hpp : legMap H Φ q p = legMap H Φ q p') :
    p.1 = p'.1 ∧ Φ (p.2.1 - p'.2.1) (q p.2.2) = q p'.2.2 := by
  have h1 := (hΦ.legMap_angle h hq p).2
  rw [hpp, (hΦ.legMap_angle h hq p').2, neg_inj] at h1
  have hπ := Real.pi_gt_three
  have h2 : p.1 = p'.1 := by
    have h3 := congrArg Complex.arg h1
    obtain ⟨h4, h5⟩ := abs_lt.1 hp
    obtain ⟨h6, h7⟩ := abs_lt.1 hp'
    rw [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨?_, ?_⟩,
      (toIocMod_eq_self _).2 ⟨?_, ?_⟩] at h3
    · exact h3.symm
    all_goals linarith
  refine ⟨h2, ?_⟩
  rw [legMap, legMap, h2] at hpp
  have h3 := congrArg (H (-p'.1)) hpp
  rw [← h.turn_add, ← h.turn_add, neg_add_cancel, h.turn_zero, h.turn_zero] at h3
  rw [sub_eq_neg_add, hΦ.add, h3, ← hΦ.add, neg_add_cancel, hΦ.zero]

/-- **The isotopy consists of simple curves.** -/
theorem eq_of_parkedCurve_eq (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (ht : ∀ u, |t u| < 1 / 4)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hslab : ∀ u u' x x', IsNear b ρ u x → IsNear b ρ u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
        ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ))
    (hK : 0 < K) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {u v : ℝ}
    (huv : parkedCurve H Φ q t Θ W b ρ K Ξ a (u, 0) =
      parkedCurve H Φ q t Θ W b ρ K Ξ a (v, 0)) :
    (∃ k : ℤ, u - v = k * (2 * Real.pi)) ∨ u ∈ O ∧ v ∈ O := by
  have hpl : ∀ u, parkedPlace t Θ W b ρ K Ξ a (u, 0) = ((1 - a) * t u + a * Θ u,
      a * (K * (W u + fingerRise b ρ u)), (1 - a) * u + a * fingerFold b ρ u) := fun u => by
    simp [parkedPlace]
  have hang : ∀ u, |(1 - a) * t u + a * Θ u| < 1 / 4 := fun u => by
    have h1 := (convex_ball (0 : ℝ) (1 / 4)) (mem_ball_zero_iff.2 (ht u))
      (mem_ball_zero_iff.2 (hN.abs_phase_lt u)) (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel 1 a)
    exact mem_ball_zero_iff.1 h1
  -- exceptional places do not move
  have hO : ∀ u, (1 - a) * u + a * fingerFold b ρ u ∈ O → u ∈ O := fun u hu => by
    by_cases h1 : ∃ k, |u - b k| < 4 * ρ k
    · obtain ⟨k, hk⟩ := h1
      obtain ⟨i, hi, h2⟩ := hN.mem k _ ((hN.abs_place_sub_lt ha hk).le.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (hN.radius_pos k).le))
      exact absurd h2 (hL.lt_abs i hi _ hu).not_ge
    · push Not at h1
      rwa [hN.fold_eq_self h1, ← add_mul, sub_add_cancel, one_mul] at hu
  -- the later point lies on the leg of the earlier one
  have key : ∀ {u v : ℝ}, a * (K * (W v + fingerRise b ρ v)) ≤ a * (K * (W u + fingerRise b ρ u)) →
      parkedCurve H Φ q t Θ W b ρ K Ξ a (u, 0) = parkedCurve H Φ q t Θ W b ρ K Ξ a (v, 0) →
        (∃ k : ℤ, v = u + k * (2 * Real.pi)) ∨ u ∈ O ∧ v ∈ O := fun {u v} hle huv => by
    rw [parkedCurve, parkedCurve, hpl, hpl] at huv
    obtain ⟨h1, h2⟩ := hΦ.flow_eq_of_legMap_eq h hL.page (hang u) (hang v) huv
    dsimp only at h1 h2
    obtain ⟨i, hi, h3, h4⟩ := hslab u v _ _ (hN.isNear_place ha u) (hN.isNear_place ha v) a ha h1
    have hleg : a * (K * (W u + fingerRise b ρ u)) - a * (K * (W v + fingerRise b ρ v)) ≠ 0 →
        ∃ i ≤ N, |t ((1 - a) * u + a * fingerFold b ρ u) - l i| ≤ δ := fun h7 => by
      refine hN.place_mem ha fun h8 => h7 ?_
      have h9 : 0 ≤ a * (K * (W v + fingerRise b ρ v)) :=
        mul_nonneg ha.1 (mul_nonneg hK.le (add_nonneg (hN.depth_mem v).1 (riseProfile_nonneg _)))
      rw [h8, mul_zero, mul_zero] at hle ⊢
      rw [le_antisymm hle h9, sub_zero]
    obtain ⟨h5, ⟨k, h6⟩ | ⟨h6, h7⟩⟩ := hL.clear i hi _ _ _ h3 h4 (sub_nonneg.2 hle) hleg h2
    swap
    · exact Or.inr ⟨hO u h6, hO v h7⟩
    refine Or.inl ⟨k, ?_⟩
    have hper : ∀ {f : ℝ → ℝ}, (∀ u, f (u + 2 * Real.pi) = f u) →
        f (v - k * (2 * Real.pi)) = f v := fun hf => Periodic.sub_eq (Periodic.int_mul hf k) v
    have h7 : fingerFold b ρ (v - k * (2 * Real.pi)) - (v - k * (2 * Real.pi)) =
        fingerFold b ρ v - v :=
      hper (f := fun u => fingerFold b ρ u - u) fun u => by rw [hN.fold_add]; ring
    rw [← sub_eq_iff_eq_add]
    refine (hN.eq_of_place_eq (hL.contDiff_height.differentiable (by simp)) (fun u hu => ?_) hK ha
      ?_ ?_ ?_).symm
    · obtain ⟨i, hi, hu⟩ := hu
      exact hL.deriv_ne_zero i hi u hu
    · rw [hper hL.height_add, hper hN.phase_add, h1]
    · rw [hper hN.depth_add, hper hN.rise_add]
      exact sub_eq_zero.1 h5
    · linear_combination -h6 - a * h7
  rcases le_total (a * (K * (W v + fingerRise b ρ v))) (a * (K * (W u + fingerRise b ρ u))) with
    h1 | h1
  · exact (key h1 huv).imp_left fun ⟨k, hk⟩ => ⟨-k, by rw [hk]; push_cast; ring⟩
  · exact (key h1 huv.symm).imp (fun ⟨k, hk⟩ => ⟨k, by rw [hk]; exact add_sub_cancel_left _ _⟩)
      And.symm

end FurtherProofs.ContactClass
