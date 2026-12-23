import Canon.Lemmas.GarsideBaxter.CATZero.Local
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Geodesics from approximate midpoints

In a metric space with compact closed balls approximate midpoints give midpoints. Halving again
and again gives, for each `n`, a map that is a geodesic up to an error of order `2 ^ (-n)`. The
sets of these maps are closed, decreasing and non-empty in a compact product of balls, and a map
in all of them is a geodesic.

* `GarsideBaxter.CATZero.exists_dist_le_half`: midpoints.
* `GarsideBaxter.CATZero.exists_isGeodesic_of_near_midpoint`: geodesics.
-/

open Set EMetric

namespace GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- Approximate midpoints give midpoints. -/
theorem exists_dist_le_half
    (hmid : ∀ x y : X, ∀ ε > 0, ∃ z, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε)
    (x y : X) : ∃ z, dist x z ≤ dist x y / 2 ∧ dist z y ≤ dist x y / 2 := by
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall x (dist x y / 2 + 1)).exists_isMinOn
    (Metric.nonempty_closedBall.2 (by positivity))
    (f := fun z => max (dist x z) (dist z y)) (Continuous.continuousOn (by fun_prop))
  refine ⟨z, ?_, ?_⟩ <;> refine le_of_forall_pos_le_add fun ε hε => ?_ <;>
    obtain ⟨w, hw₁, hw₂⟩ := hmid x y (min ε 1) (lt_min hε one_pos) <;>
    have h : max (dist x z) (dist z y) ≤ max (dist x w) (dist w y) := hz (show w ∈
      Metric.closedBall x (dist x y / 2 + 1) by
        rw [Metric.mem_closedBall, dist_comm]; linarith [min_le_right ε 1]) <;>
    have := h.trans (max_le hw₁ hw₂) <;>
    linarith [le_max_left (dist x z) (dist z y), le_max_right (dist x z) (dist z y),
      min_le_left ε 1]

/-- Halving gives chains of `2 ^ n` steps with no excess length. -/
private theorem exists_chain
    (hmid : ∀ x y : X, ∀ ε > 0, ∃ z, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε)
    (n : ℕ) : ∀ x y : X, ∃ c : ℕ → X, c 0 = x ∧ c (2 ^ n) = y ∧
      ∀ i < 2 ^ n, dist (c i) (c (i + 1)) ≤ dist x y / 2 ^ n := by
  induction n with
  | zero => exact fun x y => ⟨fun i => if i = 0 then x else y, by simp⟩
  | succ n ih =>
    intro x y
    obtain ⟨m, h₁, h₂⟩ := exists_dist_le_half hmid x y
    obtain ⟨c, hc0, hc1, hc⟩ := ih x m
    obtain ⟨d, hd0, hd1, hd⟩ := ih m y
    refine ⟨fun i => if i < 2 ^ n then c i else d (i - 2 ^ n), by simp [hc0], ?_, fun i hi => ?_⟩
    · simp [pow_succ, Nat.mul_two, hd1]
    have hh : ∀ r : ℝ, r ≤ dist x y / 2 → r / 2 ^ n ≤ dist x y / 2 ^ (n + 1) := fun r hr => by
      rw [pow_succ', ← div_div]
      exact div_le_div_of_nonneg_right hr (by positivity)
    dsimp only
    rcases lt_trichotomy (i + 1) (2 ^ n) with h | h | h
    · rw [if_pos (by omega), if_pos h]
      exact (hc i (by omega)).trans (hh _ h₁)
    · rw [if_pos (by omega), if_neg (by omega), h, Nat.sub_self, hd0, ← hc1, ← h]
      exact (hc i (by omega)).trans (hh _ h₁)
    · rw [if_neg (by omega), if_neg (by omega),
        show i + 1 - 2 ^ n = i - 2 ^ n + 1 by omega]
      exact (hd _ (by rw [pow_succ] at hi; omega)).trans (hh _ h₂)

/-- **Compact balls and approximate midpoints give geodesics.** -/
theorem exists_isGeodesic_of_near_midpoint
    (hmid : ∀ x y : X, ∀ ε > 0, ∃ z, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε)
    (x y : X) : ∃ γ, IsGeodesic γ (dist x y) x y := by
  set L := dist x y with hL
  set K : Set (ℝ → X) := univ.pi fun _ => Metric.closedBall x (3 * L)
  let S : ℕ → Set (ℝ → X) := fun n => {γ | γ 0 = x ∧ γ L = y ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → dist (γ s) (γ t) ≤ t - s + L / 2 ^ n}
  have hclosed : ∀ n, IsClosed (K ∩ S n) := fun n => by
    refine (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).inter ?_
    simp only [S, ofPred_and, ofPred_forall]
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply L) continuous_const).inter
        (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_iInter fun _ => isClosed_iInter fun _ =>
            isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const))
  have hL0 : 0 ≤ L := dist_nonneg
  have hne : ∀ n, (K ∩ S n).Nonempty := fun n => by
    obtain ⟨c, hc0, hc1, hc⟩ := exists_chain hmid n x y
    set δ := L / 2 ^ n with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hδL : δ ≤ L := div_le_self hL0 (one_le_pow₀ one_le_two)
    have hdist : ∀ i j, i ≤ j → j ≤ 2 ^ n → dist (c i) (c j) ≤ ((j : ℝ) - i) * δ := by
      intro i j hij hj
      have := dist_le_Ico_sum_of_dist_le (f := c) hij (d := fun _ => δ)
        fun {k} _ hk => hc k (by omega)
      simpa [Nat.cast_sub hij] using this
    rcases hL0.eq_or_lt with h0 | hpos
    · refine ⟨fun _ => x, mem_univ_pi.2 fun _ => ?_, rfl, dist_eq_zero.1 h0.symm,
        fun s t hs hst ht => ?_⟩
      · simp [← h0]
      · rw [dist_self]
        positivity
    have hδpos : 0 < δ := by positivity
    let γ : ℝ → X := fun s => c (min (2 ^ n) ⌊s / δ⌋₊)
    refine ⟨γ, mem_univ_pi.2 fun s => ?_, by simp [γ, hc0], ?_, fun s t hs hst ht => ?_⟩
    · have := hdist 0 (min (2 ^ n) ⌊s / δ⌋₊) (Nat.zero_le _) (min_le_left _ _)
      rw [hc0] at this
      rw [Metric.mem_closedBall, dist_comm]
      refine this.trans ?_
      have : ((min (2 ^ n) ⌊s / δ⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast min_le_left _ _
      rw [Nat.cast_zero, sub_zero]
      refine (mul_le_mul_of_nonneg_right this hδ0).trans ?_
      rw [hδ, mul_div_cancel₀ _ (by positivity)]
      linarith
    · have : L / δ = ((2 ^ n : ℕ) : ℝ) := by
        rw [hδ, div_div_cancel₀ hpos.ne']
        norm_num
      simp only [γ, this, Nat.floor_natCast, min_self, hc1]
    · have hfloor : ⌊s / δ⌋₊ ≤ ⌊t / δ⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hst hδ0)
      refine (hdist _ _ (min_le_min le_rfl hfloor) (min_le_left _ _)).trans ?_
      have htop : ⌊t / δ⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by
        rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ hδpos, hδ, mul_div_cancel₀ _ (by positivity)]
        exact ht)
      rw [min_eq_right htop, min_eq_right (hfloor.trans htop)]
      have h₁ := Nat.floor_le (div_nonneg (hs.trans hst) hδ0)
      have h₂ := (Nat.lt_floor_add_one (s / δ)).le
      rw [le_div_iff₀ hδpos] at h₁
      rw [div_le_iff₀ hδpos] at h₂
      linarith
  have hmono : ∀ n, K ∩ S (n + 1) ⊆ K ∩ S n := fun n γ ⟨hK, h0, h1, h⟩ =>
    ⟨hK, h0, h1, fun s t hs hst ht => (h s t hs hst ht).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left hL0 (by positivity) (pow_le_pow_right₀ one_le_two n.le_succ)))⟩
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => K ∩ S n) hmono hne
    ((isCompact_univ_pi fun _ => isCompact_closedBall x (3 * L)).of_isClosed_subset (hclosed 0)
      inter_subset_left) hclosed
  rw [mem_iInter] at hγ
  refine ⟨γ, isGeodesic_of_dist_le hL0 (hγ 0).2.1 (hγ 0).2.2.1 (fun s t hs hst ht => ?_) le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / ε) (one_lt_two (α := ℝ))
  refine ((hγ n).2.2.2 s t hs hst ht).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  linarith

end GarsideBaxter.CATZero
