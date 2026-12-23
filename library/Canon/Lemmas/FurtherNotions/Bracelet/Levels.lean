/-
The levels of a bracelet.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.Chain
import Canon.Lemmas.FurtherNotions.Bracelet.Level

/-!
# A bracelet is a chain of touching curves

Let `h` be the profile of a `k`-th bracelet, `k = N + 1`.  Over a point `exp (2 π i x)` of the
circle the bracelet has the `k` heights `h x, h (x + 1), …, h (x + N)`, for `x` in `[0, 1]`.  All
but the last one increase with `x` and with their number; the last one runs down from the top to
the bottom.  Put in order, the heights give `k` continuous functions on the circle, the *levels* of
the bracelet.  The level curves form a chain: two neighbours touch where the descending strand
crosses from one to the other.

* `FurtherNotions.Bracelet.levelFun h N i`: the `i`-th height in order.
* `FurtherNotions.Bracelet.exists_isChain`: the bracelet as a chain.
-/

open Set Topology Jordan MarkedSurface Filter
open scoped Real

namespace FurtherNotions.Bracelet

/-- A continuous function on `[0, 1]` with equal values at the ends is a continuous function on the
circle. -/
theorem exists_circleFun {f : ℝ → ℝ} (hf : Continuous f) (h01 : f 0 = f 1) :
    ∃ G : Circle → ℝ, Continuous G ∧ ∀ x ∈ Icc (0 : ℝ) 1, G (Circle.exp (2 * π * x)) = f x := by
  have hF : Continuous (f ∘ Int.fract) := hf.continuousOn.comp_fract'' h01
  set G : Circle → ℝ := fun u => f (Int.fract (Function.surjInv Circle.exp_surjective u / (2 * π)))
  have hG : ∀ x, G (Circle.exp (2 * π * x)) = f (Int.fract x) := fun x => by
    have h1 := Function.surjInv_eq Circle.exp_surjective (Circle.exp (2 * π * x))
    set t := Function.surjInv Circle.exp_surjective (Circle.exp (2 * π * x)) with ht
    obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1 (show Circle.exp (2 * π * (t / (2 * π))) =
      Circle.exp (2 * π * x) by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', h1])
    change f (Int.fract (t / (2 * π))) = _
    rw [hn, Int.fract_add_intCast]
  refine ⟨G, ?_, fun x hx => ?_⟩
  · rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    have h2 : G ∘ Circle.exp = (f ∘ Int.fract) ∘ fun t => t / (2 * π) := funext fun t => by
      have h3 := hG (t / (2 * π))
      rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h3
    rw [h2]
    exact hF.comp (by fun_prop)
  · rw [hG]
    rcases hx.2.lt_or_eq with h | rfl
    · rw [Int.fract_eq_self.2 ⟨hx.1, h⟩]
    · rw [Int.fract_one, h01]

/-- The `i`-th height in order of a bracelet with the profile `h` that has `N + 1` strands: the
middle one of the heights of the `(i - 1)`-th strand, of the last strand and of the `i`-th
strand. -/
noncomputable def levelFun (h : ℝ → ℝ) (N : ℕ) : ℕ → ℝ → ℝ
  | 0, x => min (h (x + N)) (h x)
  | i + 1, x => max (h (x + i)) (min (h (x + N)) (h (x + (i + 1 : ℕ))))

section Profile

variable {h : ℝ → ℝ} {N : ℕ}

/-- The levels are continuous. -/
theorem continuous_levelFun (hc : Continuous h) (i : ℕ) : Continuous (levelFun h N i) := by
  cases i <;> unfold levelFun <;> fun_prop

/-- The levels are heights of the bracelet. -/
theorem levelFun_mem (h : ℝ → ℝ) (N i : ℕ) (x : ℝ) : ∃ j : ℕ, levelFun h N i x = h (x + j) := by
  cases i with
  | zero =>
    rcases min_choice (h (x + N)) (h x) with h1 | h1
    · exact ⟨N, h1⟩
    · exact ⟨0, by rw [Nat.cast_zero, add_zero]; exact h1⟩
  | succ i =>
    rcases max_choice (h (x + i)) (min (h (x + N)) (h (x + (i + 1 : ℕ)))) with h1 | h1
    · exact ⟨i, h1⟩
    · rcases min_choice (h (x + N)) (h (x + (i + 1 : ℕ))) with h2 | h2
      · exact ⟨N, h1.trans h2⟩
      · exact ⟨i + 1, h1.trans h2⟩

/-- The `i`-th level is the lower one of the last strand and the `i`-th strand, if the strand below
them is lower. -/
theorem levelFun_eq_min {x : ℝ} {i : ℕ} (hi : ∀ j, i = j + 1 → h (x + j) ≤ h (x + N) ∧
    h (x + j) ≤ h (x + i)) : levelFun h N i x = min (h (x + N)) (h (x + i)) := by
  cases i with
  | zero => rw [Nat.cast_zero, add_zero, levelFun]
  | succ i => exact max_eq_right (le_min (hi i rfl).1 (hi i rfl).2)

variable (hmono : StrictMonoOn h (Icc (0 : ℝ) (N + 1 / 2)))

include hmono

/-- The strands but the last one are in order. -/
theorem strand_lt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i j : ℕ} (hij : i < j) (hj : j < N) :
    h (x + i) < h (x + j) := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h2 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have h3 : (0 : ℝ) ≤ i := i.cast_nonneg
  exact hmono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (by linarith)

/-- The `i`-th level does not lie above the `i`-th strand. -/
theorem levelFun_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : i < N) :
    levelFun h N i x ≤ h (x + i) := by
  cases i with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact min_le_right _ _
  | succ i => exact max_le (strand_lt hmono hx i.lt_succ_self hi).le (min_le_right _ _)

/-- The `i`-th level is the `i`-th strand where the last strand lies above it. -/
theorem levelFun_eq_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : i < N) :
    levelFun h N i x = h (x + i) ↔ h (x + i) ≤ h (x + N) := by
  cases i with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact min_eq_right_iff
  | succ i =>
    have h1 := strand_lt hmono hx i.lt_succ_self hi
    change max (h (x + i)) (min (h (x + N)) (h (x + (i + 1 : ℕ)))) = _ ↔ _
    constructor <;> intro h2
    · by_contra h3
      rw [min_eq_left (not_le.1 h3).le] at h2
      rcases max_choice (h (x + i)) (h (x + N)) with h4 | h4 <;> rw [h4] at h2
      · exact h1.ne h2
      · exact h3 h2.ge
    · rw [min_eq_right h2, max_eq_right h1.le]

/-- The `(i + 1)`-th level is the `i`-th strand where the last strand lies below it. -/
theorem levelFun_succ_eq_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : i < N) :
    levelFun h N (i + 1) x = h (x + i) ↔ h (x + N) ≤ h (x + i) := by
  unfold levelFun
  rw [max_eq_left_iff, min_le_iff, or_iff_left_of_imp fun h1 => ?_]
  rcases (Nat.succ_le_of_lt hi).lt_or_eq with h2 | h2
  · exact absurd h1 (strand_lt hmono hx i.lt_succ_self h2).not_ge
  · rwa [← h2]

/-- Two neighbouring levels agree only where the last strand crosses from one to the other. -/
theorem levelFun_eq_succ_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : i < N) :
    levelFun h N i x = levelFun h N (i + 1) x ↔ h (x + i) = h (x + N) := by
  have h1 := levelFun_le hmono hx hi
  have h2 : h (x + i) ≤ levelFun h N (i + 1) x := le_max_left _ _
  constructor <;> intro h3
  · exact le_antisymm ((levelFun_eq_iff hmono hx hi).1 (by linarith))
      ((levelFun_succ_eq_iff hmono hx hi).1 (by linarith))
  · rw [(levelFun_eq_iff hmono hx hi).2 h3.le, (levelFun_succ_eq_iff hmono hx hi).2 h3.ge]

/-- Levels that are not neighbours do not meet. -/
theorem levelFun_lt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {i j : ℕ} (hji : j < i) (hi : i < N) :
    levelFun h N j x < levelFun h N (i + 1) x :=
  (levelFun_le hmono hx (hji.trans hi)).trans_lt
    ((strand_lt hmono hx hji hi).trans_le (le_max_left _ _))

/-- The levels close up. -/
theorem levelFun_zero_eq_one (hper : Function.Periodic h (N + 1)) {i : ℕ} (hi : i ≤ N) :
    levelFun h N i 0 = levelFun h N i 1 := by
  have h1 : h (1 + N) = h 0 := by
    rw [add_comm, ← zero_add ((N : ℝ) + 1)]
    exact hper 0
  have h2 : ∀ a b : ℕ, a ≤ b → b ≤ N → h a ≤ h b := fun a b hab hb => by
    have h3 : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h4 : (b : ℝ) ≤ N := by exact_mod_cast hb
    exact hmono.monotoneOn ⟨a.cast_nonneg, by linarith⟩ ⟨b.cast_nonneg, by linarith⟩ h3
  cases i with
  | zero =>
    change min (h (0 + N)) (h 0) = min (h (1 + N)) (h 1)
    have h3 := h2 0 N N.zero_le le_rfl
    rw [Nat.cast_zero] at h3
    rw [zero_add, h1, min_eq_right h3, min_eq_left]
    rcases N.eq_zero_or_pos with rfl | hN
    · rw [← h1, Nat.cast_zero, add_zero]
    · have h4 := h2 0 1 zero_le_one hN
      rwa [Nat.cast_zero, Nat.cast_one] at h4
  | succ i =>
    change max (h (0 + i)) (min (h (0 + N)) (h (0 + (i + 1 : ℕ)))) =
      max (h (1 + i)) (min (h (1 + N)) (h (1 + (i + 1 : ℕ))))
    have h3 := h2 0 (i + 1) (Nat.zero_le _) hi
    have h4 : (1 : ℝ) + i = (i + 1 : ℕ) := by push_cast; ring
    rw [Nat.cast_zero] at h3
    rw [zero_add, zero_add, zero_add, h1, min_eq_right (h2 _ _ hi le_rfl),
      max_eq_right (h2 _ _ i.le_succ hi), h4, max_eq_left ((min_le_left _ _).trans h3)]

/-- The levels are all the heights. -/
theorem exists_levelFun_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {j : ℕ} (hj : j ≤ N) :
    ∃ i ≤ N, levelFun h N i x = h (x + j) := by
  rcases hj.lt_or_eq with hj | rfl
  · rcases le_total (h (x + j)) (h (x + N)) with h1 | h1
    · exact ⟨j, hj.le, (levelFun_eq_iff hmono hx hj).2 h1⟩
    · exact ⟨j + 1, hj, (levelFun_succ_eq_iff hmono hx hj).2 h1⟩
  · classical
    have hex : ∃ i : ℕ, h (x + j) ≤ h (x + i) := ⟨j, le_rfl⟩
    have hle : Nat.find hex ≤ j := Nat.find_min' hex le_rfl
    refine ⟨Nat.find hex, hle, ?_⟩
    rw [levelFun_eq_min fun m hm => ?_, min_eq_left (Nat.find_spec hex)]
    have h1 := not_le.1 (Nat.find_min hex (m := m) (by omega))
    exact ⟨h1.le, h1.le.trans (Nat.find_spec hex)⟩

end Profile

/-- The curve in the plane with the height `h t` at the angle `2 π t`. -/
def profileCurve (h : ℝ → ℝ) : Set ℂ := range fun t : ℝ => polar (Circle.exp (2 * π * t), h t)

/-- **A bracelet is a chain.** The curve with the profile of a `(N + 1)`-th bracelet is the union of
a chain of `N + 1` touching curves around the origin. -/
theorem exists_isChain {N : ℕ} {h : ℝ → ℝ} (hh : IsBraceletProfile (N + 1) h) :
    ∃ K J, IsChain N K J ∧ (0 : ℂ) ∈ inside J ∧ K ∪ J = profileCurve h := by
  obtain ⟨hs, hper, hI, hpos, hneg⟩ := hh
  have hc := hs.continuous
  have hk : ((N + 1 : ℕ) : ℝ) - 1 / 2 = N + 1 / 2 := by push_cast; ring
  have hmono : StrictMonoOn h (Icc (0 : ℝ) (N + 1 / 2)) := hk ▸ strictMonoOn_profile hc hpos
  have hper' : Function.Periodic h (N + 1) := by exact_mod_cast hper
  -- the levels, on the circle
  have hG : ∀ i, ∃ G : Circle → ℝ, i ≤ N → Continuous G ∧
      ∀ x ∈ Icc (0 : ℝ) 1, G (Circle.exp (2 * π * x)) = levelFun h N i x := fun i => by
    by_cases hi : i ≤ N
    · obtain ⟨G, hG⟩ := exists_circleFun (continuous_levelFun hc i)
        (levelFun_zero_eq_one hmono hper' hi)
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose G hG using hG
  have hex : ∀ u : Circle, ∃ x ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * x) = u := fun u => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    refine ⟨Int.fract (t / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have h1 := exp_two_pi_add_int (Int.fract (t / (2 * π))) ⌊t / (2 * π)⌋
    rw [Int.fract_add_floor, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
    exact h1.symm
  have hGI : ∀ i ≤ N, ∀ u, G i u ∈ Ioo (-1 : ℝ) 1 := fun i hi u => by
    obtain ⟨x, hx, rfl⟩ := hex u
    obtain ⟨j, hj⟩ := levelFun_mem h N i x
    rw [(hG i hi).2 x (Ico_subset_Icc_self hx), hj]
    exact hI _
  -- a common point of two level curves
  have hmeet : ∀ i j, i ≤ N → j ≤ N → ∀ z ∈ level (G i), z ∈ level (G j) →
      ∃ x ∈ Ico (0 : ℝ) 1, levelFun h N i x = levelFun h N j x ∧
        z = polar (Circle.exp (2 * π * x), levelFun h N i x) := by
    rintro i j hi hj _ ⟨u, rfl⟩ hz
    obtain ⟨x, hx, rfl⟩ := hex u
    have h0 : -2 < G i (Circle.exp (2 * π * x)) := by
      linarith [(hGI i hi (Circle.exp (2 * π * x))).1]
    have h1 : G i (Circle.exp (2 * π * x)) = G j (Circle.exp (2 * π * x)) :=
      (polar_mem_level_iff (hGI j hj) (q := (Circle.exp (2 * π * x), _)) h0).1 hz
    have hx' := Ico_subset_Icc_self hx
    rw [(hG i hi).2 x hx', (hG j hj).2 x hx'] at h1
    exact ⟨x, hx, h1, by rw [← (hG i hi).2 x hx']⟩
  have key : ∀ i ≤ N, IsChain i (⋃ j < i, level (G j)) (level (G i)) := fun i => by
    induction i with
    | zero =>
      intro hi
      have h1 := IsChain.single (isJordanCurve_level (hG 0 hi).1 (hGI 0 hi))
        (level_subset_ring (hGI 0 hi))
      simpa using h1
    | succ i ih =>
      intro hi
      have hi' := (Nat.le_succ i).trans hi
      rw [biUnion_lt_succ]
      obtain ⟨τ, ⟨hτ, hτe⟩, hτu⟩ := exists_unique_profile_meet hc hper hpos hneg
        (Nat.succ_lt_succ hi)
      have hN : ((N + 1 : ℕ) : ℝ) - 1 = N := by push_cast; ring
      rw [hN] at hτe
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2.le⟩
      refine (ih hi').snoc (zero_mem_inside_level (hG i hi').1 (hGI i hi'))
        (isJordanCurve_level (hG _ hi).1 (hGI _ hi)) (level_subset_ring (hGI _ hi))
        (p := polar (Circle.exp (2 * π * τ), h (τ + N))) ?_ ?_ ?_
      · refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ?_)
        · obtain ⟨x, hx, hxe, rfl⟩ := hmeet i (i + 1) hi' hi z hz.1 hz.2
          have hx' := Ico_subset_Icc_self hx
          have h1 := (levelFun_eq_succ_iff hmono hx' hi).1 hxe
          have h2 : x ∈ Ioo (1 / 2 : ℝ) 1 := by
            refine ⟨not_le.1 fun h3 => ?_, hx.2⟩
            have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
            have h5 : (0 : ℝ) ≤ i := i.cast_nonneg
            exact (hmono ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hx.1], by linarith⟩
              (show x + i < x + N by linarith)).ne h1
          obtain rfl := hτu x ⟨h2, by rwa [hN]⟩
          rw [(levelFun_eq_iff hmono hx' hi).2 h1.le, h1]
          exact mem_singleton _
        · have h0 : (-2 : ℝ) < h (τ + N) := by linarith [(hI (τ + N)).1]
          rw [mem_inter_iff, polar_mem_level_iff (hGI i hi') h0, polar_mem_level_iff (hGI _ hi) h0]
          change h (τ + N) = G i (Circle.exp (2 * π * τ)) ∧
            h (τ + N) = G (i + 1) (Circle.exp (2 * π * τ))
          rw [(hG i hi').2 τ hτ', (hG _ hi).2 τ hτ', (levelFun_eq_iff hmono hτ' hi).2 hτe.le,
            (levelFun_succ_eq_iff hmono hτ' hi).2 hτe.ge]
          exact ⟨hτe.symm, hτe.symm⟩
      · have hd : ∀ a : ℕ, HasStrictDerivAt (fun x => h (x + a)) (deriv h (τ + a)) τ := fun a => by
          rw [← deriv_comp_add_const]
          exact (hs.comp (contDiff_id.add contDiff_const)).contDiffAt.hasStrictDerivAt (by simp)
        have hτn : ∀ᶠ x in 𝓝 τ, x ∈ Icc (0 : ℝ) 1 :=
          Icc_mem_nhds (by linarith [hτ.1]) hτ.2
        have hlt : ∀ a b : ℕ, h (τ + a) < h (τ + b) → ∀ᶠ x in 𝓝 τ, h (x + a) < h (x + b) :=
          fun a b => (by fun_prop : Continuous fun x => h (x + a)).continuousAt.eventually_lt
            (by fun_prop : Continuous fun x => h (x + b)).continuousAt
        refine touchAt_level (hGI i hi') (hGI _ hi) (u := fun x => h (x + N))
          (v := fun x => h (x + i)) (by fun_prop) ?_ ((hd N).sub (hd i)) hτe.symm ?_ ?_
        · have h1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
          have h2 : (0 : ℝ) ≤ i := i.cast_nonneg
          have h3 := hpos (τ + i) ⟨by linarith [hτ.1], by rw [hk]; linarith [hτ.2]⟩
          have h4 := hneg (τ + N) ⟨by rw [hk]; linarith [hτ.1], by push_cast; linarith [hτ.2]⟩
          exact (h4.trans h3).ne ∘ sub_eq_zero.1
        · have h1 : ∀ᶠ x in 𝓝 τ, ∀ j, i = j + 1 →
              h (x + j) ≤ h (x + N) ∧ h (x + j) ≤ h (x + i) := by
            rcases i with _ | j
            · exact .of_forall fun x j hj => by omega
            · have h2 := strand_lt hmono hτ' j.lt_succ_self hi
              filter_upwards [hlt j N (h2.trans_eq hτe), hlt j (j + 1) h2] with x h3 h4 m hm
              obtain rfl : j = m := by omega
              exact ⟨h3.le, h4.le⟩
          filter_upwards [hτn, h1] with x hx h2
          rw [(hG i hi').2 x hx, levelFun_eq_min h2]
        · have h1 : ∀ᶠ x in 𝓝 τ, h (x + N) ≤ h (x + (i + 1 : ℕ)) := by
            rcases hi.lt_or_eq with h2 | rfl
            · have h3 := strand_lt hmono hτ' i.lt_succ_self h2
              filter_upwards [hlt N (i + 1) (hτe.symm.trans_lt h3)] with x h4
              exact h4.le
            · exact .of_forall fun x => le_rfl
          filter_upwards [hτn, h1] with x hx h2
          rw [(hG _ hi).2 x hx, levelFun, min_eq_left h2, max_comm]
      · rw [disjoint_left]
        intro z hz hz'
        obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
        obtain ⟨x, hx, hxe, -⟩ := hmeet j (i + 1) (hj.le.trans hi') hi z hzj hz'
        exact (levelFun_lt hmono (Ico_subset_Icc_self hx) hj hi).ne hxe
  refine ⟨_, _, key N le_rfl, zero_mem_inside_level (hG N le_rfl).1 (hGI N le_rfl), ?_⟩
  rw [← biUnion_lt_succ fun j => level (G j)]
  ext z
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨i, hi, u, rfl⟩
    have hi' := Nat.le_of_lt_succ hi
    obtain ⟨x, hx, rfl⟩ := hex u
    obtain ⟨j, hj⟩ := levelFun_mem h N i x
    refine ⟨x + j, ?_⟩
    have h1 := exp_two_pi_add_int x j
    rw [Int.cast_natCast] at h1
    beta_reduce
    rw [(hG i hi').2 x (Ico_subset_Icc_self hx), hj, h1]
  · rintro ⟨t, rfl⟩
    obtain ⟨j, hj, q, hq⟩ := exists_lt_add_mul (Nat.succ_pos N) ⌊t⌋
    have hx : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    obtain ⟨i, hi, hij⟩ := exists_levelFun_eq hmono hx (Nat.le_of_lt_succ hj)
    refine ⟨i, Nat.lt_succ_of_le hi, Circle.exp (2 * π * Int.fract t), ?_⟩
    have h1 := exp_two_pi_add_int (Int.fract t) ⌊t⌋
    have h2 : h (Int.fract t + ⌊t⌋) = h (Int.fract t + (j : ℤ)) :=
      eq_of_dvd_sub hper ⟨q, by rw [hq]; ring⟩ _
    rw [Int.fract_add_floor] at h1 h2
    beta_reduce
    rw [(hG i hi).2 _ hx, hij, h1, h2, Int.cast_natCast]

end FurtherNotions.Bracelet
