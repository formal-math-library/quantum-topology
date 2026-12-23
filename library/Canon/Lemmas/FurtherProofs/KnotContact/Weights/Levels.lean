/-
The words of the levels of a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CylinderWords

/-!
# The words of the levels of a building

Discs that converge to a building are near one of its discs on a part of the half plane that lies
between half discs about the punctures.  If larger half discs about these punctures carry words, so
do larger half discs about the whole part: the word of the disc with the other words put in.

## Main definition

* `KnotContact.LinkCoordinates.CarriesNear`: the words near a sequence of half discs.

## Main results

* `KnotContact.LinkCoordinates.carriesNear_letter`: letters.
* `KnotContact.LinkCoordinates.HasClasses.carriesNear`: one level of a building.
* `KnotContact.LinkCoordinates.CarriesNear.carries`: the first level.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact.LinkCoordinates

open Compactness (TendstoDisc)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type}

variable (S) in
/-- About the half discs with the centres `q n` and the radii `ρ n` the maps `u n` have the words
`v` with `Q κ letter v`: a larger half disc carries them if it contains only punctures in `J` and
the map is near the chord `c` on what it has more. -/
def CarriesNear (u : ℕ → ℂ → Phase) (y : ℕ → ι → ℝ) (e : ι → S.FramedChord) (c : S.FramedChord)
    (q ρ : ℕ → ℝ) (J : Set ι)
    (Q : ∀ {W : Type} [Monoid W], (Multiplicative (Fin 3 → ℤ) →* W) → (ι → W) → W → Prop) : Prop :=
  ∃ η > 0, ∀ᶠ n in atTop, ∀ m r : ℝ, |m - q n| + ρ n < r → (∀ j ∉ J, r < |y n j - m|) →
    (∀ z ∈ upperHalf, ρ n < ‖z - q n‖ → ‖z - m‖ ≤ r →
      dist (unitCovector (u n z)) (c.curve (z - q n).arg) ≤ η) →
    ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : ι → W) (v : W),
      Q κ letter v → S.Carries κ (u n) (y n) e letter m r c v

variable {u : ℕ → ℂ → Phase} {y : ℕ → ι → ℝ} {e : ι → S.FramedChord} {c : S.FramedChord}

/-- About a puncture there is its letter. -/
theorem carriesNear_letter {c₀ : S.FramedChord} (hu : ∀ n, S.IsFramedDisc (u n) (y n) e c₀) {j : ι}
    (hj : e j = c)
    {Q : ∀ {W : Type} [Monoid W], (Multiplicative (Fin 3 → ℤ) →* W) → (ι → W) → W → Prop}
    (hQ : ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : ι → W) (v : W),
      Q κ letter v → v = letter j) : S.CarriesNear u y e c (fun n => y n j) 0 {j} Q := by
  obtain ⟨η, hη, H⟩ := c.exists_carries
  refine ⟨η, hη, Eventually.of_forall fun n m r hm hr hd W _ κ letter v hv => ?_⟩
  rw [hQ κ letter v hv]
  refine H κ (u n) (y n) e letter j m r hj ?_ hr (hu n).boundary fun z hz hzm hzj =>
    hd z hz (norm_pos_iff.2 (sub_ne_zero.2 hzj)) hzm
  rwa [Pi.zero_apply, add_zero, abs_sub_comm] at hm

/-- Punctures may be renamed. -/
theorem IsFramedDisc.reindex {u : ℂ → Phase} {ι ι' : Type*} {x : ι → ℝ} {e : ι → S.FramedChord}
    {c : S.FramedChord} (h : S.IsFramedDisc u x e c) (σ : ι' ≃ ι) :
    S.IsFramedDisc u (fun i => x (σ i)) (fun i => e (σ i)) c where
  continuousOn := by simpa only [σ.forall_congr_left, σ.apply_symm_apply] using h.continuousOn
  fibre_ne_zero z hz hx := h.fibre_ne_zero z hz ((σ.forall_congr_right (q := (z ≠ x ·))).1 hx)
  boundary t ht := h.boundary t ((σ.forall_congr_right (q := (t ≠ x ·))).1 ht)
  tendsto_top := h.tendsto_top
  tendsto i := h.tendsto (σ i)

/-- Far away a disc is near its framed chord. -/
theorem IsFramedDisc.exists_dist_le {w : ℂ → Phase} {κ₀ : Type*} {x : κ₀ → ℝ}
    {f : κ₀ → S.FramedChord} (hw : S.IsFramedDisc w x f c) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → dist (unitCovector (w z)) (c.curve z.arg) ≤ η := by
  have h₁ := eventually_inf_principal.1 (hw.tendsto_top.eventually (ge_mem_nhds hη))
  rw [← cobounded_eq_cocompact] at h₁
  obtain ⟨R, -, h₂⟩ := hasBasis_cobounded_norm.eventually_iff.1 h₁
  exact ⟨R, fun z hz hR => h₂ hR hz⟩

section

variable {c₀ : S.FramedChord} {κ₀ : Type} {x : κ₀ → ℝ} {f : κ₀ → S.FramedChord}
  {w : ℂ → Phase} {q t s ρ : ℕ → ℝ} {D : ℕ → Set ℂ} {q' : κ₀ → ℕ → ℝ}

/-- **The words of a level.** In the coordinate with the origin `q n` and the unit `t n` let the
maps `u n` tend to a disc between half discs about its punctures and a large one, the radius of
which is `ρ n`. -/
theorem HasClasses.carriesNear [Finite ι] (hu : ∀ n, S.IsFramedDisc (u n) (y n) e c₀)
    (hw : S.IsFramedDisc w x f c) {N : ℕ} (σ : Fin N ≃ κ₀) (hx : StrictMono fun i => x (σ i))
    {A : Fin (N + 1) → Fin 3 → ℤ} (hA : S.HasClasses w (fun i => x (σ i)) (fun i => f (σ i)) c A)
    {J : Set ι} {ρ' : κ₀ → ℕ → ℝ} {J' : κ₀ → Set ι}
    {Q : κ₀ → ∀ {W : Type} [Monoid W], (Multiplicative (Fin 3 → ℤ) →* W) → (ι → W) → W → Prop}
    {Q₀ : ∀ {W : Type} [Monoid W], (Multiplicative (Fin 3 → ℤ) →* W) → (ι → W) → W → Prop}
    (hpos : ∀ n, 0 < t n ∧ 0 < s n) (h : TendstoDisc D (fun n i => (q' i n - q n) / t n)
      (fun n z => scaleFibre (s n) (u n (q n + t n * z))) x w)
    (hD : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, t n * ‖z‖ ≤ ρ n →
      (∀ i, ρ' i n < ‖q n + t n * z - q' i n‖) → (∀ j ∉ J, q n + t n * z ≠ y n j) → z ∈ D n)
    (hρ : Tendsto (fun n => ρ n / t n) atTop atTop)
    (hρ₀ : ∀ i n, 0 ≤ ρ' i n) (hρ' : ∀ i, Tendsto (fun n => ρ' i n / t n) atTop (𝓝 0))
    (hJ : ∀ j ∈ J, ∃ i, j ∈ J' i)
    (hJ' : ∀ i, ∀ j ∈ J' i, ∀ᶠ n in atTop, |y n j - q' i n| ≤ ρ' i n)
    (H : ∀ i, S.CarriesNear u y e (f i) (q' i) (ρ' i) (J' i) (Q i))
    (hQ : ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : ι → W) (v : W),
      Q₀ κ letter v → ∃ v' : κ₀ → W, (∀ i, Q i κ letter (v' i)) ∧
        v = arcWord κ A fun i => v' (σ i)) :
    S.CarriesNear u y e c q ρ J Q₀ := by
  have : Finite κ₀ := Finite.of_equiv _ σ
  obtain ⟨η, hη, s₀, hs₀, R₀, H₀⟩ := hA.exists_carries hx (hw.reindex σ)
  choose η' hη' H' using H
  obtain ⟨t₀, ht₀, h₀⟩ := h.near_point
  have h₁ (i) : ∃ τ > 0, ∀ z ∈ upperHalf, z ≠ x i → ‖z - x i‖ < τ →
      dist (unitCovector (w z)) ((f i).curve (z - x i).arg) < η' i / 2 := by
    obtain ⟨τ, hτ, h₁⟩ := Metric.mem_nhdsWithin_iff.1
      ((hw.tendsto i).eventually_lt_const (half_pos (hη' i)))
    exact ⟨τ, hτ, fun z hz hzx hzτ => h₁ ⟨mem_ball_iff_norm.2 hzτ, hz, hzx⟩⟩
  choose τ₁ hτ₁ h₁ using h₁
  obtain ⟨R₁, hR₁⟩ := hw.exists_dist_le (half_pos hη)
  -- the radius of the half discs about the punctures
  obtain ⟨τ, hτ, hτs, hτt, hτ₂, hτ₃⟩ : ∃ τ > 0, τ ≤ s₀ ∧ 2 * τ ≤ t₀ ∧ (∀ i, 2 * τ ≤ τ₁ i) ∧
      ∀ i i', i' ≠ i → 3 * τ < |x i' - x i| := by
    have h₂ {a : ℝ} (ha : 0 < a) : ∀ᶠ s : ℝ in 𝓝 0, 3 * s < a :=
      (eventually_lt_nhds (div_pos ha three_pos)).mono fun s hs => by linarith
    have h₃ : ∀ᶠ s : ℝ in 𝓝 0, ∀ i i', i' ≠ i → 3 * s < |x i' - x i| :=
      eventually_all.2 fun i => eventually_all.2 fun i' => by
        by_cases hi : i' = i
        · exact Eventually.of_forall fun s h => absurd hi h
        · refine (h₂ (abs_pos.2 (sub_ne_zero.2 fun h => hi ?_))).mono fun s hs _ => hs
          exact σ.symm.injective (hx.injective (by simpa using h))
    obtain ⟨s, ⟨h₄, h₅, h₆, h₇⟩, hs⟩ := (((h₂ hs₀).and ((h₂ ht₀).and ((eventually_all.2 fun i =>
      h₂ (hτ₁ i)).and h₃))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hs' : 0 < s := hs
    exact ⟨s, hs, by linarith, by linarith, fun i => by linarith [h₆ i], h₇⟩
  refine ⟨η / 2, half_pos hη, ?_⟩
  have h₂ (i) : ∀ᶠ n in atTop, |(q' i n - q n) / t n - x i| + ρ' i n / t n < τ := by
    have h₃ := ((h.tendsto_point i).sub_const (x i)).abs.add (hρ' i)
    rw [sub_self, abs_zero, add_zero] at h₃
    exact h₃.eventually_lt_const hτ
  filter_upwards [hD, eventually_all.2 fun i => hρ.eventually_gt_atTop (|x i| + τ),
    hρ.eventually_ge_atTop R₀, hρ.eventually_ge_atTop R₁, eventually_all.2 h₂,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 (hJ' i j),
    h.near τ hτ (η / 2) (half_pos hη), eventually_all.2 fun i =>
      h₀ (η' i / 4) (div_pos (hη' i) four_pos), eventually_all.2 H']
    with n a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ m r hm hy hd W _ κ letter v hv
  obtain ⟨v', hv', rfl⟩ := hQ κ letter v hv
  obtain ⟨ht, hs⟩ := hpos n
  have b₀ (a b : ℝ) : ‖(a : ℂ) - b‖ = |a - b| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hm' : |(m - q n) / t n| + ρ n / t n < r / t n := by
    rwa [abs_div, abs_of_pos ht, ← add_div, div_lt_div_iff_of_pos_right ht]
  have hy' (j) (hj : j ∉ J) : r / t n < |(y n j - q n) / t n - (m - q n) / t n| := by
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht,
      div_lt_div_iff_of_pos_right ht]
    exact hy j hj
  -- what hangs at the puncture `i` is near it
  have b₁ (i) (z : ℂ) (hz : ‖q n + t n * z - q' i n‖ ≤ ρ' i n) : ‖z - x i‖ < τ := by
    have h₃ := norm_sub_affine ht z (q' i n) (q n)
    have h₄ := norm_sub_le_norm_sub_add_norm_sub z ((q' i n - q n) / t n : ℝ) (x i)
    rw [b₀, h₃] at h₄
    linarith [a₅ i, div_le_div_of_nonneg_right hz ht.le]
  have b₂ (i) (j) (hj : j ∈ J' i) : |(y n j - q n) / t n - x i| < τ := by
    rw [← b₀]
    refine b₁ i _ ?_
    have := Complex.ofReal_ne_zero.2 ht.ne'
    rw [Complex.ofReal_div, Complex.ofReal_sub, mul_div_cancel₀ _ this, add_sub_cancel, b₀]
    exact a₆ i j hj
  have b₃ {z : ℂ} {a : ℝ} (h : q n + t n * z = a) : z = ((a - q n) / t n : ℝ) := by
    have := Complex.ofReal_ne_zero.2 ht.ne'
    rw [Complex.ofReal_div, Complex.ofReal_sub, ← h, add_sub_cancel_left,
      mul_div_cancel_left₀ _ this]
  have b₄ {z : ℂ} : q n + t n * z ∈ upperHalf ↔ z ∈ upperHalf := by
    simp [upperHalf, ht]
  rw [← carries_affine (s := q n) ht hs]
  refine H₀ κ _ _ e letter (fun _ => τ) (fun i => v' (σ i)) _ _ (fun _ => ⟨hτ, hτs⟩) ?_
    ((isFramedDisc_affine ht hs).2 (hu n)).boundary (fun j hj => ?_) (fun z hz hzm hzx => ?_)
      fun i => ?_
  · linarith
  · obtain ⟨i, hi⟩ := hJ j (by_contra fun h => (hy' j h).not_ge hj)
    exact ⟨σ.symm i, by simpa using b₂ i j hi⟩
  · have hzx' (i) : τ ≤ ‖z - x i‖ := by simpa using hzx (σ.symm i)
    obtain h₃ | h₃ := le_or_gt (t n * ‖z‖) (ρ n)
    · refine (dist_unitCovector_le_relDist (hw.fibre_ne_zero z hz fun i hi => ?_)).trans
        ((mul_le_mul_of_nonneg_left (a₇ z (a₁ z hz h₃ (fun i => ?_) fun j hj hzj => ?_) hzx')
          zero_le_two).trans_eq (mul_div_cancel₀ η two_ne_zero))
      · have h₄ := hzx' i
        rw [hi, sub_self, norm_zero] at h₄
        exact h₄.not_gt hτ
      · exact lt_of_not_ge fun h => (b₁ i z h).not_ge (hzx' i)
      · rw [b₃ hzj, b₀] at hzm
        exact hzm.not_gt (hy' j hj)
    · have h₄ := hd (q n + t n * z) (b₄.2 hz) ?_ ?_
      · rw [add_sub_cancel_left, Complex.arg_real_mul _ ht, ← unitCovector_scaleFibre hs] at h₄
        exact (dist_triangle_right _ _ (c.curve z.arg)).trans ((add_le_add h₄ (hR₁ z hz
          (a₄.trans ((div_le_iff₀' ht).2 h₃.le)))).trans (add_halves η).le)
      · rwa [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      · rwa [norm_sub_affine ht, div_le_div_iff_of_pos_right ht] at hzm
  · generalize σ i = i
    have h₃ : S.Carries κ (u n) (y n) e letter (q n + t n * x i) (t n * τ) (f i) (v' i) := by
      refine a₉ i _ _ ?_ (fun j hj => ?_) (fun z₀ hz₀ hz₁ hzx => ?_) κ letter _ (hv' i)
      · have h₄ := a₅ i
        rwa [div_sub' ht.ne', abs_div, abs_of_pos ht, ← add_div, div_lt_iff₀' ht, sub_sub,
          abs_sub_comm] at h₄
      · have h₄ : τ < |(y n j - q n) / t n - x i| := by
          by_cases hjJ : j ∈ J
          · obtain ⟨i', hi'⟩ := hJ j hjJ
            have h₆ := hτ₃ i i' fun h => hj (h ▸ hi')
            have h₇ := b₂ i' j hi'
            have h₈ := abs_sub_le (x i') ((y n j - q n) / t n) (x i)
            rw [abs_sub_comm (x i') (_ / _)] at h₈
            linarith
          · have h₆ := hy' j hjJ
            have h₈ := abs_sub_abs_le_abs_sub ((y n j - q n) / t n) (x i)
            have h₉ := abs_sub ((y n j - q n) / t n) ((m - q n) / t n)
            linarith [a₂ i]
        rwa [div_sub' ht.ne', abs_div, abs_of_pos ht, lt_div_iff₀' ht, sub_sub] at h₄
      · obtain ⟨z, rfl⟩ : ∃ z : ℂ, q n + t n * z = z₀ := ⟨(z₀ - q n) / t n, by
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne'), add_sub_cancel]⟩
        rw [b₄] at hz₀
        have h₅ : ‖z - x i‖ ≤ τ := by
          have h₆ := norm_sub_affine ht z (q n + t n * x i) (q n)
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ht.ne'] at h₆
          rwa [h₆, div_le_iff₀' ht]
        have h₆ := norm_le_norm_sub_add z (x i : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h₆
        have h₇ : z ∈ D n := by
          refine a₁ z hz₀ ((le_div_iff₀' ht).1 (by linarith [a₂ i])) (fun i' => ?_)
            fun j hj hzj => ?_
          · obtain rfl | h₈ := eq_or_ne i' i
            · exact hz₁
            · refine lt_of_not_ge fun h => ?_
              have h₇ := norm_sub_le_norm_sub_add_norm_sub (x i' : ℂ) z (x i)
              rw [b₀, norm_sub_rev _ z] at h₇
              linarith [hτ₃ i i' h₈, b₁ i' z h]
          · have h₇ := hy' j hj
            have h₈ : ‖z‖ = |(y n j - q n) / t n| := by
              rw [b₃ hzj, Complex.norm_real, Real.norm_eq_abs]
            linarith [a₂ i, abs_sub ((y n j - q n) / t n) ((m - q n) / t n)]
        have e₁ : (q n + t n * z - q' i n : ℂ) = t n * (z - ((q' i n - q n) / t n : ℝ)) := by
          have := Complex.ofReal_ne_zero.2 ht.ne'
          push_cast
          field_simp
          ring
        have h₈ := a₅ i
        have h₉ := a₈ i i z h₇
        have h₁₀ := div_nonneg (hρ₀ i n) ht.le
        rw [e₁, Complex.arg_real_mul _ ht, ← unitCovector_scaleFibre hs]
        generalize (q' i n - q n) / t n = a at e₁ h₈ h₉ ⊢
        have h₁₀ : ‖z - a‖ < 2 * τ := by
          have h₁₀ := norm_sub_le_norm_sub_add_norm_sub z (x i : ℂ) a
          rw [b₀, abs_sub_comm] at h₁₀
          linarith
        have e₂ : z - a + x i - x i = z - a := add_sub_cancel_right _ _
        have h₁₁ : z - a + x i ≠ x i := fun h => by
          rw [e₁, add_eq_right.1 h, mul_zero, norm_zero] at hz₁
          exact hz₁.not_ge (hρ₀ i n)
        have h₁₂ : z - a + x i ∈ upperHalf := by simpa [upperHalf] using hz₀
        have h₁₃ := h₁ i _ h₁₂ h₁₁ (by rw [e₂]; exact h₁₀.trans_le (hτ₂ i))
        rw [e₂] at h₁₃
        refine (dist_triangle _ _ _).trans (add_le_add ((dist_unitCovector_le_relDist
          (hw.fibre_ne_zero _ h₁₂ fun i' hi' => ?_)).trans (mul_le_mul_of_nonneg_left
            (h₉ (h₁₀.le.trans hτt)) zero_le_two)) h₁₃.le |>.trans (by linarith))
        obtain rfl | h₁₄ := eq_or_ne i' i
        · exact h₁₁ hi'
        · have h₁₅ := hτ₃ i i' h₁₄
          rw [← b₀, ← hi', e₂] at h₁₅
          linarith
    rw [← carries_affine (s := q n) ht hs] at h₃
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ ht.ne'] at h₃

/-- **The words of the first level**, where no half disc bounds the part that tends to the disc. -/
theorem CarriesNear.carries (hw : S.IsFramedDisc w x f c) [Finite κ₀]
    (hpos : ∀ n, 0 < t n ∧ 0 < s n) (h : TendstoDisc D (fun n i => (q' i n - q n) / t n)
      (fun n z => scaleFibre (s n) (u n (q n + t n * z))) x w)
    (hD : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, ρ n < t n * ‖z‖ → z ∈ D n)
    (hρ : Tendsto (fun n => ρ n / t n) atTop atTop)
    {Q : ∀ {W : Type} [Monoid W], (Multiplicative (Fin 3 → ℤ) →* W) → (ι → W) → W → Prop}
    {J : Set ι} (hJ : ∀ j, j ∈ J) (H : S.CarriesNear u y e c q ρ J Q) :
    ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ {W : Type} [Monoid W]
      (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : ι → W) (v : W),
        Q κ letter v → S.Carries κ (u n) (y n) e letter 0 r c v := by
  obtain ⟨η, hη, H⟩ := H
  obtain ⟨R₁, hR₁⟩ := hw.exists_dist_le (half_pos hη)
  filter_upwards [H, hD, hρ.eventually_ge_atTop R₁,
    eventually_all.2 fun i => hρ.eventually_ge_atTop (|x i| + 1),
    h.near 1 one_pos (η / 4) (div_pos hη four_pos)] with n a₁ a₂ a₃ a₄ a₅
  obtain ⟨ht, hs⟩ := hpos n
  filter_upwards [eventually_gt_atTop (|q n| + ρ n)] with r hr
  refine a₁ 0 r (by simpa using hr) (fun j hj => absurd (hJ j) hj) fun z₀ hz₀ h₁ _ => ?_
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, q n + t n * z = z₀ := ⟨(z₀ - q n) / t n, by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne'), add_sub_cancel]⟩
  have hz : z ∈ upperHalf := by simpa [upperHalf, ht] using hz₀
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at h₁
  have h₂ := (div_lt_iff₀' ht).2 h₁
  have h₃ (i) : 1 ≤ ‖z - x i‖ := by
    have h₃ := norm_le_norm_sub_add z (x i : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h₃
    linarith [a₄ i]
  rw [add_sub_cancel_left, Complex.arg_real_mul _ ht, ← unitCovector_scaleFibre hs]
  refine (dist_triangle _ _ _).trans (add_le_add ((dist_unitCovector_le_relDist
    (hw.fibre_ne_zero z hz fun i hi => ?_)).trans (mul_le_mul_of_nonneg_left
      (a₅ z (a₂ z hz h₁) h₃) zero_le_two)) (hR₁ z hz (a₃.trans h₂.le)) |>.trans (by linarith))
  have h₄ := h₃ i
  rw [hi, sub_self, norm_zero] at h₄
  exact h₄.not_gt one_pos

end

end KnotContact.LinkCoordinates
