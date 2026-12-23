/-
The drawing of a framed link is moved into standard position.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Clearing
import Canon.Lemmas.FurtherNotions.KirbyFullness.Narrow

/-!
# The drawing of a framed link in standard position

The drawing of the cores of a framed link leaves the feet in fans.  An isotopy of the slab which
rests on the feet bends the fans into legs and moves the rest of the drawing into a box.

## Main definitions

* `FurtherNotions.RelativeHandlebody.bend`: the map which bends the fan at a foot.
* `FurtherNotions.RelativeHandlebody.turnOver`: the reflection which exchanges floor and ceiling.

## Main results

* `FurtherNotions.RelativeHandlebody.IsRadial.exists_isRising`: the isotopy.
-/

open Set Function Metric Topology Filter Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The fans at the feet -/

/-- The map which bends the fan at the foot number `j` at the height `c`. -/
def bend (σ : ℝ → ℝ) (j : ℕ) (c : ℝ) (p : Space) : Space :=
  !₂[j + 1 / 2 + breadth σ c (p 2) / (p 2 - c) * (p 0 - (j + 1 / 2)),
    breadth σ c (p 2) / (p 2 - c) * p 1, rise σ c (p 2)]

variable {N : ℕ} {c : ℕ → ℝ} {σ : ℝ → ℝ} {ε : ℝ} {K : Set Space}

/-- At the end of the lift the fan over a foot is bent. -/
theorem liftMap_one_of_mem {j : ℕ} (hj : j < N) {p : Space} (hp : p ∈ footColumn j (c j)) :
    liftMap N c σ 1 p = bend σ j (c j) p := by
  rw [liftMap_of_mem hj hp, bend, liftFactor]
  ext i
  fin_cases i <;> simp

/-- From the height `3 / 10` above the foot on the map only changes the height. -/
theorem IsLift.bend_of_ge (h : IsLift ε σ) (hε : ε ≤ 1 / 5) {j : ℕ} {z : ℝ} (hz : 0 ≤ z) {p : Space}
    (hp : z + 3 / 10 ≤ p 2) : bend σ j z p = !₂[p 0, p 1, σ (p 2)] := by
  rw [bend, rise_of_ge σ hp, h.breadth_of_ge (by linarith) hp, div_self (by linarith)]
  ext i
  fin_cases i <;> simp

/-- Near a foot the lift bends the fan. -/
theorem IsFanned.eventually_liftMap_eq (hK : IsFanned N c K) (h : IsLift ε σ) (hε : ε ≤ 1 / 5)
    (hc : ∀ j, 0 ≤ c j) {p : Space} (hp : p ∈ K) {j : ℕ} (hj : j < N)
    (hpj : distSq j (c j) p < 17 / 100) : ∀ᶠ q in 𝓝 p, liftMap N c σ 1 q = bend σ j (c j) q := by
  by_cases hpn : p ∈ columns N c
  · obtain ⟨i, hi, hpi⟩ := hpn
    obtain rfl : i = j := eq_of_abs_sub_middle_lt (hpi.1.trans (by norm_num))
      (abs_sub_lt_of_distSq_le hpj.le (by norm_num))
    filter_upwards [(isOpen_footColumn i (c i)).mem_nhds hpi] with q hq
    exact liftMap_one_of_mem hi hq
  · have h1 : c j + 31 / 100 < p 2 := not_le.1 fun h1 =>
      hpn ⟨j, hj, hK.mem_footColumn hp hj hpj h1⟩
    have h2 : Continuous fun p : Space => p 2 := by fun_prop
    filter_upwards [(isOpen_free N c).mem_nhds (hK.mem_free hp hpn),
      (isOpen_lt continuous_const h2).mem_nhds h1] with q hq (hq' : c j + 31 / 100 < q 2)
    rw [h.bend_of_ge hε (hc j) (by linarith), liftMap, h.liftShift_of_mem_free hε hc hq]
    ext i
    fin_cases i <;> simp

/-- The box over a foot is near the middle of the foot. -/
theorem distSq_lt_of_mem_footColumn {j : ℕ} {z : ℝ} {p : Space} (hp : p ∈ footColumn j z) :
    distSq j z p < 17 / 100 := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have h4 := pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
  have h5 := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  rw [sq_abs] at h4 h5
  rw [distSq]
  nlinarith

/-- Near a foot the drawing lies above the middle of the foot. -/
theorem IsRadial.lt_of_distSq_lt {r : ℝ} (hK : IsRadial r N c K) {p : Space} (hp : p ∈ K) {j : ℕ}
    (hj : j < N) (hpj : distSq j (c j) p < r) : c j < p 2 := by
  obtain ⟨h0, h1⟩ := hK.fan p hp j hj hpj
  have h2 := hK.outside p hp j hj
  have h3 : 0 ≤ p 2 - c j := by linarith [abs_nonneg (p 1)]
  refine sub_pos.1 (lt_of_le_of_ne h3 fun h4 => ?_)
  rw [← h4, zero_div, abs_nonpos_iff] at h0 h1
  rw [distSq, h0, h1, ← h4] at h2
  norm_num at h2

/-- **The lift above the floor.**  An isotopy which rests on the feet bends the fans at the feet
into legs and carries the rest of the drawing above the height `6 / 5`. -/
theorem IsRadial.exists_lower {n : ℕ} (hK : IsRadial (49 / 256) N (footHeight n) K)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1 / 100)
    (hoff : ∀ p ∈ K, ∀ j, n ≤ j → j < N → planar p - footPoint j ≠ v) :
    ∃ (Θ : ℝ → Space → Space) (σ : ℝ → ℝ), IsSupportedFamily {p | 0 < p 2 ∧ p 2 < 2} Θ ∧
      (∃ ε ≤ 1 / 5, IsLift ε σ ∧ ∀ p ∈ K, ε ≤ p 2) ∧
      (∀ t, ∀ p ∈ footBalls N (footHeight n), Θ t p = p) ∧
      (∀ p ∈ K, ∀ j < N, distSq j (footHeight n j) p < 17 / 100 →
        ∀ᶠ q in 𝓝 p, Θ 1 q = bend σ j (footHeight n j) q) ∧
      ∀ p ∈ K, (∀ j < N, 17 / 100 ≤ distSq j (footHeight n j) p) → 6 / 5 ≤ Θ 1 p 2 := by
  have hpi : Continuous fun p : Space => p 2 := by fun_prop
  have hx : Continuous fun p : Space => p 0 := by fun_prop
  -- a tube round the vertical line
  have hS : IsClosed (⋃ j ∈ Ico n N, (fun p => planar p - footPoint j) '' K) :=
    (finite_Ico n N).isClosed_biUnion fun j _ =>
      (hK.isCompact.image (contDiff_planar.continuous.sub continuous_const)).isClosed
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hS.isOpen_compl v fun hvS => by
    obtain ⟨j, hj, p, hp, e⟩ := mem_iUnion₂.1 hvS
    exact hoff p hp j hj.1 hj.2 e
  obtain ⟨Ψ, hΨ, hΨfix, hF⟩ := hK.exists_isFanned hv hρ fun p hp _ j hj hjN => by
    rw [← dist_eq_norm]
    exact not_lt.1 fun hlt => hρS hlt (mem_biUnion (x := j) ⟨hj, hjN⟩ (mem_image_of_mem _ hp))
  -- the lowest height
  obtain ⟨ε₀, hε₀, hε₀K⟩ := (hK.isCompact.union hF.isCompact).exists_forall_le' (a := 0)
    hpi.continuousOn fun p hp => hp.elim (hK.pos p) (hF.pos p)
  obtain ⟨σ, hσ⟩ := exists_isLift (lt_min hε₀ (by norm_num : (0 : ℝ) < 1 / 5))
  have hεK : ∀ p ∈ Ψ 1 '' K, min ε₀ (1 / 5) ≤ p 2 := fun p hp =>
    (min_le_left _ _).trans (hε₀K p (Or.inr hp))
  have hc0 : ∀ j, 0 ≤ footHeight n j := fun j => by
    rw [footHeight]
    split_ifs <;> norm_num
  have hc1 : ∀ j, footHeight n j ≤ 1 / 2 := fun j => by
    rw [footHeight]
    split_ifs <;> norm_num
  obtain ⟨Θ, hΘ, hΘfix, hΘF⟩ := hF.exists_isSupportedFamily hσ (min_le_right _ _) hεK hc0 hc1
  have hunder : (⋃ j : Ico n N, under j) ⊆ {p : Space | 0 < p 2 ∧ p 2 < 2} :=
    iUnion_subset fun j p hp => ⟨hp.2.1, hp.2.2.trans (by norm_num)⟩
  -- the clearing rests above the feet
  have hstay : ∀ (p : Space) (j : ℕ), |p 0 - (j + 1 / 2)| < 1 / 2 → footHeight n j < p 2 →
      ∀ᶠ q in 𝓝 p, Ψ 1 q = q := by
    intro p j h0 h2
    filter_upwards [(isOpen_lt (hx.sub continuous_const).abs continuous_const).mem_nhds h0,
      (isOpen_lt continuous_const hpi).mem_nhds h2]
      with q (h0' : |q 0 - (j + 1 / 2)| < 1 / 2) (h2' : footHeight n j < q 2)
    refine hΨ.eq_of_notMem 1 fun hq => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain rfl : (i : ℕ) = j := eq_of_abs_sub_middle_lt hi.1 h0'
    rw [footHeight, if_neg (not_lt.2 i.2.1)] at h2'
    exact h2'.not_gt hi.2.2
  refine ⟨fun t p => Θ t (Ψ t p), σ, hΘ.comp (hΨ.mono hunder), ⟨_, min_le_right _ _, hσ,
    fun p hp => (min_le_left _ _).trans (hε₀K p (Or.inl hp))⟩, fun t p hp => ?_,
    fun p hp j hj hpj => ?_, fun p hp hpj => ?_⟩
  · show Θ t (Ψ t p) = p
    rw [hΨfix t p hp, hΘfix t p hp]
  · have h1 := hstay p j (abs_sub_lt_of_distSq_le hpj.le (by norm_num))
      (hK.lt_of_distSq_lt hp hj (hpj.trans (by norm_num)))
    have hp1 : p ∈ Ψ 1 '' K := ⟨p, hp, h1.self_of_nhds⟩
    filter_upwards [h1, hΘF.filter_mono (nhds_le_nhdsSet hp1),
      hF.eventually_liftMap_eq hσ (min_le_right _ _) hc0 hp1 hj hpj] with q e1 e2 e3
    rw [e1, e2, e3]
  · have hp1 : Ψ 1 p ∈ Ψ 1 '' K := mem_image_of_mem _ hp
    show 6 / 5 ≤ Θ 1 (Ψ 1 p) 2
    have hcol : Ψ 1 p ∉ columns N (footHeight n) := by
      rintro ⟨j, hj, hpj'⟩
      have h1 := (hstay (Ψ 1 p) j (hpj'.1.trans (by norm_num))
        (by linarith [hpj'.2.2.1])).self_of_nhds
      rw [(hΨ.bijective 1).1 h1] at hpj'
      exact (hpj j hj).not_gt (distSq_lt_of_mem_footColumn hpj')
    rw [hΘF.self_of_nhdsSet _ hp1, liftMap_of_notMem hcol]
    have h2 := hσ.le_apply _ (hεK _ hp1)
    simpa using h2

/-- A bent fan lies close to the axis of the foot. -/
theorem IsRadial.abs_bend_lt {r : ℝ} (hK : IsRadial r N c K) (hr : 17 / 100 ≤ r) (h : IsLift ε σ)
    (hε : ε ≤ 1 / 5) (hc : ∀ j, 0 ≤ c j) (hc' : ∀ j, c j ≤ 1 / 2) {p : Space} (hp : p ∈ K)
    (hpε : ε ≤ p 2) {j : ℕ} (hj : j < N) (hpj : distSq j (c j) p < 17 / 100) :
    |bend σ j (c j) p 0 - (j + 1 / 2)| < 2 / 5 ∧ |bend σ j (c j) p 1| < 9 / 20 := by
  obtain ⟨h0, h1⟩ := hK.fan p hp j hj (hpj.trans_le hr)
  have h2 := sub_pos.2 (hK.lt_of_distSq_lt hp hj (hpj.trans_le hr))
  rcases le_total (p 2) (c j + 3 / 10) with h3 | h3
  · have h4 := h.breadth_pos (c := c j) hpε (by linarith [hc' j]) (sub_pos.1 h2)
    have h5 := breadth_le (σ := σ) (c := c j) (z := p 2) (by linarith)
    have h6 := div_pos h4 h2
    have h7 : breadth σ (c j) (p 2) / (p 2 - c j) * (p 2 - c j) = breadth σ (c j) (p 2) :=
      div_mul_cancel₀ _ h2.ne'
    constructor
    · show |(j + 1 / 2 + _) - ((j : ℝ) + 1 / 2)| < _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos h6]
      nlinarith [mul_le_mul_of_nonneg_left h0 h6.le]
    · show |breadth σ (c j) (p 2) / (p 2 - c j) * p 1| < _
      rw [abs_mul, abs_of_pos h6]
      nlinarith [mul_le_mul_of_nonneg_left h1 h6.le]
  · rw [h.bend_of_ge hε (hc j) h3]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    rw [sq_abs] at h4
    rw [distSq] at hpj
    constructor
    · exact abs_lt_of_sq_lt_sq (by
        show (p 0 - _) ^ 2 < _
        nlinarith [sq_nonneg (p 1)]) (by norm_num)
    · exact abs_lt_of_sq_lt_sq (by
        show p 1 ^ 2 < _
        nlinarith [sq_nonneg (p 0 - (j + 1 / 2)), sq_nonneg (p 2 - c j)]) (by norm_num)

/-! ### Floor and ceiling -/

/-- The reflection which exchanges the floor and the ceiling of the slab of height `h`. -/
def turnOver (h : ℝ) (p : Space) : Space :=
  !₂[p 0, p 1, h - p 2]

/-- The reflection is an involution. -/
theorem turnOver_turnOver (h : ℝ) (p : Space) : turnOver h (turnOver h p) = p := by
  ext i
  fin_cases i <;> simp [turnOver]

/-- The reflection is smooth. -/
theorem contDiff_turnOver (h : ℝ) : ContDiff ℝ ∞ (turnOver h) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i => by fun_prop
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [hc 0, hc 1, contDiff_const.sub (hc 2)]

/-- The reflection conjugates families of diffeomorphisms with compact support into such families.
-/
theorem isSupportedFamily_turnOver {O : Set Space} {Θ : ℝ → Space → Space}
    (hΘ : IsSupportedFamily O Θ) (h : ℝ) :
    IsSupportedFamily (turnOver h ⁻¹' O) fun t p => turnOver h (Θ t (turnOver h p)) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩ := hΘ
  have hs : ∀ {F : ℝ → Space → Space}, ContDiff ℝ ∞ (uncurry F) →
      ContDiff ℝ ∞ (uncurry fun t p => turnOver h (F t (turnOver h p))) := fun hF =>
    (contDiff_turnOver h).comp (hF.comp (contDiff_fst.prodMk
      ((contDiff_turnOver h).comp contDiff_snd)))
  refine ⟨hs h1, fun p => ?_, ⟨_, hs h3, fun t p => ?_⟩, turnOver h '' C,
    hC.image (contDiff_turnOver h).continuous, ?_, fun t p hp => ?_⟩
  · show turnOver h (Θ 0 (turnOver h p)) = p
    rw [h2, turnOver_turnOver]
  · simp only [turnOver_turnOver, (h4 t _).1, (h4 t _).2, and_self]
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, turnOver_turnOver]
    exact hCO hp
  · show turnOver h (Θ t (turnOver h p)) = p
    rw [hid t _ fun hC => hp ⟨_, hC, turnOver_turnOver h p⟩, turnOver_turnOver]

/-- The map `g` of the slab of height `h` moves the set `K` into standard position.  It bends the
fans at the feet with the numbers less than `N`, at the heights `c`, and at the first `N'` feet on
the ceiling, and it moves the other points of `K` away from floor and ceiling. -/
structure IsRising (N N' : ℕ) (c : ℕ → ℝ) (h : ℝ) (σ σ' : ℝ → ℝ) (r : ℝ) (K : Set Space)
    (g : Space → Space) : Prop where
  lower : ∀ p ∈ K, ∀ j < N, distSq j (c j) p < 17 / 100 → ∀ᶠ q in 𝓝 p, g q = bend σ j (c j) q
  upper : ∀ p ∈ K, ∀ j < N', distSq j 0 (turnOver h p) < 17 / 100 →
    ∀ᶠ q in 𝓝 p, g q = turnOver h (bend σ' j 0 (turnOver h q))
  mem_box : ∀ p ∈ K, 0 < g p 0 ∧ g p 0 < r ∧ |g p 1| < 1
  le_height : ∀ p ∈ K, (∀ j < N, 17 / 100 ≤ distSq j (c j) p) → 6 / 5 ≤ g p 2
  height_le : ∀ p ∈ K, (∀ j < N', 17 / 100 ≤ distSq j 0 (turnOver h p)) → g p 2 ≤ h - 6 / 5

/-- The points of a foot have coordinates near those of its middle. -/
theorem abs_le_of_distSq_le {j : ℕ} {z : ℝ} {p : Space} (h : distSq j z p ≤ 1 / 16) :
    |p 0 - (j + 1 / 2)| ≤ 1 / 4 ∧ |p 1| ≤ 1 / 4 ∧ |p 2 - z| ≤ 1 / 4 := by
  rw [distSq] at h
  refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num),
    abs_le_of_sq_le_sq ?_ (by norm_num)⟩ <;>
  nlinarith [sq_nonneg (p 0 - (j + 1 / 2)), sq_nonneg (p 1), sq_nonneg (p 2 - z)]

/-- **The drawing is moved into standard position.** -/
theorem IsRadial.exists_isRising {n N' : ℕ} {h : ℝ} (hh : 4 ≤ h)
    (hK : IsRadial (49 / 256) N (footHeight n) K)
    (hK' : IsRadial (49 / 256) N' (footHeight N') (turnOver h '' K))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1 / 100)
    (hoff : ∀ p ∈ K, ∀ j, n ≤ j → j < N → planar p - footPoint j ≠ v) :
    ∃ (Θ : ℝ → Space → Space) (σ σ' : ℝ → ℝ) (r : ℝ),
      IsSupportedFamily {p | 0 < p 2 ∧ p 2 < h} Θ ∧
      (∃ ε ≤ 1 / 5, IsLift ε σ ∧ ∀ p ∈ K, ε ≤ p 2) ∧
      (∃ ε ≤ 1 / 5, IsLift ε σ' ∧ ∀ p ∈ K, ε ≤ h - p 2) ∧
      (∀ t, ∀ p ∈ footBalls N (footHeight n), Θ t p = p) ∧
      (∀ t p, turnOver h p ∈ footBalls N' (footHeight N') → Θ t p = p) ∧
      IsRising N N' (footHeight n) h σ σ' r K (Θ 1) := by
  obtain ⟨Θ₁, σ, hΘ₁, ⟨ε, hε, hσ, hεK⟩, hfix₁, hbend₁, hhigh₁⟩ := hK.exists_lower hv hoff
  obtain ⟨Θ₂, σ', hΘ₂, ⟨ε', hε', hσ', hεK'⟩, hfix₂, hbend₂, hhigh₂⟩ := hK'.exists_lower (v := 0)
    (by simp) fun _ _ j hj hj' => absurd hj' (not_lt.2 hj)
  have hc : ∀ i : Fin 3, Continuous fun p : Space => p i := fun i => by fun_prop
  have hc0 : ∀ m j, 0 ≤ footHeight m j := fun m j => by
    rw [footHeight]
    split_ifs <;> norm_num
  have hc1 : ∀ m j, footHeight m j ≤ 1 / 2 := fun m j => by
    rw [footHeight]
    split_ifs <;> norm_num
  have hKh : ∀ p ∈ K, p 2 < h := fun p hp => sub_pos.1 (hK'.pos _ (mem_image_of_mem _ hp))
  have hΨ := isSupportedFamily_turnOver hΘ₂ h
  set Ψ : ℝ → Space → Space := fun t p => turnOver h (Θ₂ t (turnOver h p)) with hΨdef
  have hlow : ∀ t p, 0 < p 2 → p 2 < 2 → Θ₁ t p 2 < 2 := fun t p h0 h2 => (hΘ₁.mapsTo t ⟨h0, h2⟩).2
  have hmid₁ : ∀ t p, 2 ≤ p 2 → Θ₁ t p = p := fun t p h2 =>
    hΘ₁.eq_of_notMem t fun hp => h2.not_gt hp.2
  have hmid₂ : ∀ t p, p 2 ≤ h - 2 → Ψ t p = p := fun t p h2 => hΨ.eq_of_notMem t fun hp => by
    have h3 : h - p 2 < 2 := hp.2
    linarith
  have hO₁ : {p : Space | 0 < p 2 ∧ p 2 < 2} ⊆ {p : Space | 0 < p 2 ∧ p 2 < h} := fun p hp =>
    ⟨hp.1, by linarith [hp.2]⟩
  have hO₂ : turnOver h ⁻¹' {p : Space | 0 < p 2 ∧ p 2 < 2} ⊆ {p : Space | 0 < p 2 ∧ p 2 < h} := by
    intro p hp
    have h0 : 0 < h - p 2 := hp.1
    have h3 : h - p 2 < 2 := hp.2
    exact ⟨by linarith, by linarith⟩
  have hΘ₁₂ := (hΨ.mono hO₂).comp (hΘ₁.mono hO₁)
  obtain ⟨Θ₃, r, hΘ₃, hfix₃, hbox⟩ := exists_narrowing
    (hK.isCompact.image (hΘ₁₂.contDiff 1).continuous) (h := h) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hΘ₁₂.mapsTo 1 ⟨hK.pos p hp, hKh p hp⟩)
  refine ⟨fun t p => Θ₃ t (Ψ t (Θ₁ t p)), σ, σ', r, hΘ₃.comp hΘ₁₂, ⟨ε, hε, hσ, hεK⟩,
    ⟨ε', hε', hσ', fun p hp => hεK' _ (mem_image_of_mem _ hp)⟩, ?_, ?_, ?_⟩
  · rintro t p ⟨j, hj, hpj⟩
    obtain ⟨h0, h1, h2⟩ := abs_le_of_distSq_le hpj
    rw [abs_le] at h0 h2
    show Θ₃ t (Ψ t (Θ₁ t p)) = p
    rw [hfix₁ t p ⟨j, hj, hpj⟩, hmid₂ t p (by linarith [hc1 n j]),
      hfix₃ t p (by linarith [j.cast_nonneg (α := ℝ)]) (h1.trans (by norm_num))]
  · rintro t p ⟨j, hj, hpj⟩
    obtain ⟨h0, h1, h2⟩ := abs_le_of_distSq_le hpj
    rw [footHeight, if_pos hj, abs_le] at h2
    rw [abs_le] at h0
    have h3 : h - p 2 - 0 ≤ 1 / 4 := h2.2
    have h4 : -(1 / 4) ≤ p 0 - (j + 1 / 2) := h0.1
    show Θ₃ t (turnOver h (Θ₂ t (turnOver h (Θ₁ t p)))) = p
    rw [hmid₁ t p (by linarith), hfix₂ t _ ⟨j, hj, hpj⟩, turnOver_turnOver,
      hfix₃ t p (by linarith [j.cast_nonneg (α := ℝ)]) (h1.trans (by norm_num))]
  · have hrest : ∀ (X : Space → Space) (p : Space) (j : ℕ), Continuous X →
        |X p 0 - (j + 1 / 2)| < 2 / 5 → |X p 1| < 9 / 20 → ∀ᶠ q in 𝓝 p, Θ₃ 1 (X q) = X q := by
      intro X p j hX h0 h1
      filter_upwards
        [(isOpen_lt (((hc 0).comp hX).sub continuous_const).abs continuous_const).mem_nhds h0,
          (isOpen_lt ((hc 1).comp hX).abs continuous_const).mem_nhds h1]
        with q (h0' : |X q 0 - (j + 1 / 2)| < 2 / 5) (h1' : |X q 1| < 9 / 20)
      rw [abs_lt] at h0'
      exact hfix₃ 1 _ (by linarith [j.cast_nonneg (α := ℝ)]) h1'.le
    have hnear : ∀ (p : Space) (j : ℕ) (z : ℝ), distSq j z p < 17 / 100 → |p 2 - z| < 1 / 2 :=
      fun p j z hpj => abs_lt_of_sq_lt_sq (by
        rw [distSq] at hpj
        nlinarith [sq_nonneg (p 0 - (j + 1 / 2)), sq_nonneg (p 1)]) (by norm_num)
    refine ⟨fun p hp j hj hpj => ?_, fun p hp j hj hpj => ?_, fun p hp => ?_, fun p hp hpj => ?_,
      fun p hp hpj => ?_⟩
    · have e1 := hbend₁ p hp j hj hpj
      have h3 := hK.abs_bend_lt (by norm_num) hσ hε (hc0 n) (hc1 n) hp (hεK p hp) hj hpj
      rw [← e1.self_of_nhds] at h3
      have h4 := abs_lt.1 (hnear p j _ hpj)
      filter_upwards [e1, hrest (Θ₁ 1) p j (hΘ₁.contDiff 1).continuous h3.1 h3.2,
        (isOpen_lt continuous_const (hc 2)).mem_nhds (hK.pos p hp),
        (isOpen_lt (hc 2) continuous_const).mem_nhds (show p 2 < 2 by linarith [hc1 n j])]
        with q a b (h5 : 0 < q 2) (h6 : q 2 < 2)
      rw [hmid₂ 1 _ (by linarith [hlow 1 q h5 h6]), b, a]
    · have hpj' : distSq j (footHeight N' j) (turnOver h p) < 17 / 100 := by
        rwa [footHeight, if_pos hj]
      have hp' : turnOver h p ∈ turnOver h '' K := mem_image_of_mem _ hp
      have e1 := (contDiff_turnOver h).continuous.continuousAt.eventually
        (hbend₂ _ hp' j hj hpj')
      have h3 := hK'.abs_bend_lt (by norm_num) hσ' hε' (hc0 N') (hc1 N') hp' (hεK' _ hp') hj hpj'
      rw [← e1.self_of_nhds] at h3
      have h4 := abs_lt.1 (hnear _ j _ hpj)
      have h5 : h - p 2 - 0 < 1 / 2 := h4.2
      filter_upwards [e1, hrest (Ψ 1) p j (hΨ.contDiff 1).continuous h3.1 h3.2,
        (isOpen_lt continuous_const (hc 2)).mem_nhds (show 2 < p 2 by linarith)]
        with q a b (h6 : 2 < q 2)
      rw [hmid₁ 1 q h6.le, b]
      show turnOver h (Θ₂ 1 (turnOver h q)) = _
      rw [a, footHeight, if_pos hj]
    · exact (hbox _ (mem_image_of_mem _ hp)).2
    · show 6 / 5 ≤ Θ₃ 1 (Ψ 1 (Θ₁ 1 p)) 2
      rw [(hbox _ (mem_image_of_mem _ hp)).1]
      show 6 / 5 ≤ Ψ 1 (Θ₁ 1 p) 2
      rcases lt_or_ge (p 2) 2 with h2 | h2
      · rw [hmid₂ 1 _ (by linarith [hlow 1 p (hK.pos p hp) h2])]
        exact hhigh₁ p hp hpj
      rw [hmid₁ 1 p h2]
      rcases le_or_gt (p 2) (h - 2) with h3 | h3
      · rw [hmid₂ 1 p h3]
        linarith
      · have h4 : h - Ψ 1 p 2 < 2 := (hΨ.mapsTo 1 (x := p) ⟨sub_pos.2 (hKh p hp), by
          show h - p 2 < 2
          linarith⟩).2
        linarith
    · show Θ₃ 1 (Ψ 1 (Θ₁ 1 p)) 2 ≤ h - 6 / 5
      rw [(hbox _ (mem_image_of_mem _ hp)).1]
      show Ψ 1 (Θ₁ 1 p) 2 ≤ h - 6 / 5
      rcases le_or_gt (p 2) (h - 2) with h3 | h3
      · have h4 : Θ₁ 1 p 2 ≤ h - 2 := by
          rcases lt_or_ge (p 2) 2 with h2 | h2
          · linarith [hlow 1 p (hK.pos p hp) h2]
          · rwa [hmid₁ 1 p h2]
        rw [hmid₂ 1 _ h4]
        linarith
      · rw [hmid₁ 1 p (by linarith)]
        show h - Θ₂ 1 (turnOver h p) 2 ≤ h - 6 / 5
        have h4 := hhigh₂ _ (mem_image_of_mem _ hp) fun j hj => by
          rw [footHeight, if_pos hj]
          exact hpj j hj
        linarith

end FurtherNotions.RelativeHandlebody

end
