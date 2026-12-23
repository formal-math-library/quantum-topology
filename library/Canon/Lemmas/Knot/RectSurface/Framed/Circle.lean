/-
One circle at a time.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Ends

/-!
# One circle at a time

The windows of the circle `k` are the times near the multiples of `π` at which it passes its
vertices (`windowAngle`).  Each of the one or two arcs between them has a joint, so the normal
field may be made to cross all lines of the circle (`exists_circle_framed`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ}

/-- Half the length of a window of the circle `k`. -/
def windowAngle (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) : ℝ := Real.arccos (1 - δ / rad a k)

theorem windowAngle_spec (hr : IsRoots g a) (hδ : IsWindow g a δ) (hk : k < 2 * g) :
    0 < windowAngle a δ k ∧ windowAngle a δ k < π / 2 ∧
      (∀ θ : ℝ, |(loopX a k θ).re - a (k + 1)| ≤ δ ↔
        Real.cos θ ≤ -Real.cos (windowAngle a δ k)) ∧
      ∀ θ : ℝ, |(loopX a k θ).re - a k| ≤ δ ↔ Real.cos (windowAngle a δ k) ≤ Real.cos θ := by
  have hrad := rad_pos hr hk
  have h2 := hδ.2 k hk
  have hq : 0 < δ / rad a k ∧ δ / rad a k < 1 :=
    ⟨div_pos hδ.1 hrad, (div_lt_one hrad).2 (by simp only [rad]; linarith)⟩
  have hc : Real.cos (windowAngle a δ k) = 1 - δ / rad a k :=
    Real.cos_arccos (by linarith) (by linarith)
  refine ⟨Real.arccos_pos.2 (by linarith), Real.arccos_lt_pi_div_two.2 (by linarith),
    fun θ => ?_, fun θ => ?_⟩
  · rw [loopX_ofReal, Complex.ofReal_re, show mid a k - rad a k * Real.cos θ - a (k + 1) =
      -(rad a k * (1 + Real.cos θ)) by simp only [mid, rad]; ring, abs_neg,
      abs_of_nonneg (mul_nonneg hrad.le (by linarith [Real.neg_one_le_cos θ])), ← le_div_iff₀' hrad,
      hc]
    constructor <;> intro h' <;> linarith
  · rw [loopX_ofReal, Complex.ofReal_re, show mid a k - rad a k * Real.cos θ - a k =
      rad a k * (1 - Real.cos θ) by simp only [mid, rad]; ring,
      abs_of_nonneg (mul_nonneg hrad.le (by linarith [Real.cos_le_one θ])), ← le_div_iff₀' hrad,
      hc]
    constructor <;> intro h' <;> linarith

/-- Between times inside different intervals lies a joint. -/
theorem exists_joint {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hr : (r k).IsRailOf c) {i j : ℤ}
    {x y : ℝ} (hx : x ∈ Ioo ((r k).τ i) ((r k).τ (i + 1)))
    (hy : y ∈ Ioo ((r k).τ j) ((r k).τ (j + 1))) (hxy : x < y) (hij : i ≠ j) :
    ∃ l, (r k).τ l ∈ Ioo x y := by
  have h1 : i < j + 1 := hr.strictMono.lt_iff_lt.1 (hx.1.trans (hxy.trans hy.2))
  exact ⟨i + 1, hx.2, (hr.strictMono.monotone (show i + 1 ≤ j by omega)).trans_lt hy.1⟩

/-- **The normal field may be made to cross all lines of one circle.** -/
theorem exists_circle_framed (hr : IsRoots g a) (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hl : IsLevelled g a d r) (he : IsEmbedded g a d)
    (hk : k < 2 * g) :
    ∃ d' r', IsFramingStep g a δ k univ d r d' r' ∧ ∀ θ, FramedAt d' r' k θ := by
  obtain ⟨hα, hα', efst, esnd⟩ := windowAngle_spec hr hδ hk
  set α := windowAngle a δ k
  have hπ := Real.pi_pos
  have hrl := h.rail k hk
  have hwin : ∀ θ : ℝ, InWindow g a δ k θ ↔ k + 1 < 2 * g ∧ Real.cos θ ≤ -Real.cos α ∨
      0 < k ∧ Real.cos α ≤ Real.cos θ := fun θ => by
    simp only [InWindow, efst, esnd]
    exact or_congr Iff.rfl ⟨fun ⟨j, hj, _, h'⟩ => ⟨by omega, h'⟩,
      fun ⟨_, h'⟩ => ⟨k - 1, by omega, hk, h'⟩⟩
  have hcπ : ∀ θ : ℝ, |θ - π| ≤ windowAngle a δ k → Real.cos θ ≤ -Real.cos α := fun θ h' => by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ - π))
      (by linarith [Real.pi_pos]) h'
    rw [Real.cos_abs, Real.cos_sub_pi] at h1
    linarith
  have habs : ∀ x : ℝ, |x| ≤ α → Real.cos α ≤ Real.cos x := fun x hx => by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) hx
  -- the windows
  have wsnd : ∀ θ : ℝ, 0 < k → -α ≤ θ → θ ≤ α → InWindow g a δ k θ := fun θ hk0 h1 h2 =>
    (hwin θ).2 (Or.inr ⟨hk0, habs θ (abs_le.2 ⟨h1, h2⟩)⟩)
  have wsnd' : ∀ θ : ℝ, 0 < k → 2 * π - α ≤ θ → θ ≤ 2 * π + α → InWindow g a δ k θ :=
    fun θ hk0 h1 h2 => (hwin θ).2 (Or.inr ⟨hk0, by
      rw [← Real.cos_sub_two_pi θ]
      exact habs _ (abs_le.2 ⟨by linarith, by linarith⟩)⟩)
  have wfst : ∀ θ : ℝ, k + 1 < 2 * g → π - α ≤ θ → θ ≤ π + α → InWindow g a δ k θ :=
    fun θ hk1 h1 h2 => (hwin θ).2 (Or.inl ⟨hk1, by
      rw [← neg_neg (Real.cos θ), ← Real.cos_sub_pi θ, neg_le_neg_iff]
      exact habs _ (abs_le.2 ⟨by linarith, by linarith⟩)⟩)
  have wfst' : ∀ θ : ℝ, k + 1 < 2 * g → 3 * π - α ≤ θ → θ ≤ 3 * π + α → InWindow g a δ k θ :=
    fun θ hk1 h1 h2 => by
      have := (inWindow_add_int (g := g) (a := a) (δ := δ) (k := k) (θ - 2 * π) 1).2
        (wfst (θ - 2 * π) hk1 (by linarith) (by linarith))
      simpa using this
  have hfin : ∀ {d' : SpineData} {r' : ℕ → Rail}, IsFramingStep g a δ k univ d r d' r' → ∀ b,
      (∀ θ ∈ Ico b (b + 2 * π), FramedAt d' r' k θ) → ∀ θ, FramedAt d' r' k θ := by
    intro d' r' S b hb θ
    have h1 := hb _ (toIcoMod_mem_Ico Real.two_pi_pos b θ)
    have h2 := framedAt_add_int (S.rect.rail k hk) (S.rect.data.periodic_ν k) h1
      (toIcoDiv Real.two_pi_pos b θ)
    rwa [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul] at h2
  have weaken : ∀ {d' : SpineData} {r' : ℕ → Rail} {S : Set ℝ},
      IsFramingStep g a δ k S d r d' r' → IsFramingStep g a δ k univ d r d' r' := fun S₁ =>
    { S₁ with
      keep := fun θ hθ => absurd (mem_univ _) (hθ 0)
      framed := fun θ hθ => absurd (mem_univ _) (hθ 0) }
  by_cases hk0 : 0 < k
  swap
  · -- one window, at `π`
    have hk1 : k + 1 < 2 * g := by omega
    have hx := wfst (π + α) hk1 (by linarith) le_rfl
    have hno : ∀ θ ∈ Ioo (π + α) (3 * π - α), ¬ InWindow g a δ k θ := fun θ hθ hw => by
      rcases (hwin θ).1 hw with ⟨-, h'⟩ | ⟨h', -⟩
      swap
      · exact hk0 h'
      rw [← Real.cos_sub_two_pi θ, ← Real.cos_abs, ← Real.cos_pi_sub] at h'
      refine absurd h' (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        ?_))
      rw [abs_lt]
      constructor <;> linarith [hθ.1, hθ.2]
    obtain ⟨q, hq⟩ := h.window_fst k hk1 (π + α) (by
      rcases hx with h' | ⟨j, hj, -⟩
      exacts [h'.2, absurd hj (by omega)])
    have hj : ((r k).τ (2 * q + 2)) ∈ Ioo (π + α) (3 * π - α) := by
      refine ⟨hq.2, not_le.1 fun hge => ?_⟩
      have hper : (r k).τ (2 * q + 2) < (r k).τ (2 * q + 1) + 2 * π := by
        rw [← hrl.period]
        refine hrl.strictMono ?_
        have := hrl.pos
        omega
      rcases wfst' _ hk1 hge (by linarith [hq.1]) with h' | ⟨j, hj, -⟩
      · obtain ⟨q', hq'⟩ := h.window_fst k hk1 _ h'.2
        have h1 := hrl.strictMono.lt_iff_lt.1 hq'.1
        have h2 := hrl.strictMono.lt_iff_lt.1 hq'.2
        omega
      · omega
    obtain ⟨d', r', S, F⟩ := exists_between_windows hr hδ h hl he hk (by linarith) hx
      (wfst' (3 * π - α) hk1 le_rfl (by linarith)) hno hj
    refine ⟨d', r', weaken S, hfin (weaken S) (π - α) fun θ hθ => ?_⟩
    by_cases hm : θ ≤ π + α
    · exact (wfst θ hk1 hθ.1 hm).framedAt hr S.rect S.embedded hk
    · exact F θ ⟨not_le.1 hm, by linarith [hθ.2]⟩
  have hx := wsnd α hk0 (by linarith) le_rfl
  have hcos : ∀ θ, α < θ → θ ≤ π → Real.cos θ < Real.cos α := fun θ h1 h2 =>
    Real.cos_lt_cos_of_nonneg_of_le_pi hα.le h2 h1
  have hα2 : ∀ θ, α < θ → θ < 2 * π - α → Real.cos θ < Real.cos α := fun θ h1 h2 => by
    rcases le_or_gt θ π with h3 | h3
    · exact hcos θ h1 h3
    · rw [← Real.cos_two_pi_sub]
      exact hcos _ (by linarith) (by linarith)
  have hsnd : ∀ {d' : SpineData} {r' : ℕ → Rail}, IsRectilinear g a δ d' r' → ∀ θ : ℝ,
      |(loopX a k θ).re - a k| ≤ δ →
        ∃ q, θ ∈ Ioo ((r' k).τ (2 * q)) ((r' k).τ (2 * q + 1)) := fun hR θ h' => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact hR.window_snd j hk θ h'
  obtain ⟨qV, hqV⟩ := hsnd h α ((esnd α).2 le_rfl)
  by_cases hk1 : k + 1 < 2 * g
  swap
  · -- one window, at `0`
    have hno : ∀ θ ∈ Ioo α (2 * π - α), ¬ InWindow g a δ k θ := fun θ hθ hw => by
      rcases (hwin θ).1 hw with ⟨h', -⟩ | ⟨-, h'⟩
      · exact hk1 h'
      · linarith [hα2 θ hθ.1 hθ.2]
    have hj : (r k).τ (2 * qV + 1) ∈ Ioo α (2 * π - α) := by
      refine ⟨hqV.2, not_le.1 fun hge => ?_⟩
      have hper : (r k).τ (2 * qV + 1) < (r k).τ (2 * qV) + 2 * π := by
        rw [← hrl.period]
        exact hrl.strictMono (by have := hrl.pos; omega)
      rcases wsnd' _ hk0 hge (by linarith [hqV.1]) with h' | ⟨i, hi, -, h'⟩
      · exact hk1 h'.1
      · obtain ⟨q', hq'⟩ := hsnd h _ h'
        have h1 := hrl.strictMono.lt_iff_lt.1 hq'.1
        have h2 := hrl.strictMono.lt_iff_lt.1 hq'.2
        omega
    obtain ⟨d', r', S, F⟩ := exists_between_windows hr hδ h hl he hk (by linarith) hx
      (wsnd' (2 * π - α) hk0 le_rfl (by linarith)) hno hj
    refine ⟨d', r', weaken S, hfin (weaken S) (-α) fun θ hθ => ?_⟩
    by_cases hm : θ ≤ α
    · exact (wsnd θ hk0 hθ.1 hm).framedAt hr S.rect S.embedded hk
    · exact F θ ⟨not_le.1 hm, by linarith [hθ.2]⟩
  -- two windows
  have hno₁ : ∀ θ ∈ Ioo α (π - α), ¬ InWindow g a δ k θ := fun θ hθ hw => by
    rcases (hwin θ).1 hw with ⟨-, h'⟩ | ⟨-, h'⟩
    · have := hcos (π - θ) (by linarith [hθ.2]) (by linarith [hθ.1])
      rw [Real.cos_pi_sub] at this
      linarith
    · linarith [hcos θ hθ.1 (by linarith [hθ.2])]
  have hno₂ : ∀ θ ∈ Ioo (π + α) (2 * π - α), ¬ InWindow g a δ k θ := fun θ hθ hw => by
    rcases (hwin θ).1 hw with ⟨-, h'⟩ | ⟨-, h'⟩
    · have := hcos (θ - π) (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [Real.cos_sub_pi] at this
      linarith
    · linarith [hα2 θ (by linarith [hθ.1]) hθ.2]
  obtain ⟨qH, hqH⟩ := h.window_fst k hk1 (π - α)
    ((efst _).2 (hcπ _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hα])))
  obtain ⟨l, hjl⟩ := exists_joint hrl (i := 2 * qV) (j := 2 * qH + 1) hqV
    (by rw [show 2 * qH + 1 + 1 = 2 * qH + 2 by ring]; exact hqH) (by linarith) (by omega)
  obtain ⟨d₁, r₁, S₁, F₁⟩ := exists_between_windows hr hδ h hl he hk (by linarith) hx
    (wfst (π - α) hk1 le_rfl (by linarith)) hno₁ hjl
  obtain ⟨q₁, hq₁⟩ := S₁.rect.window_fst k hk1 (π + α)
    ((efst _).2 (hcπ _ (by rw [add_sub_cancel_left, abs_of_pos hα])))
  obtain ⟨q₂, hq₂⟩ := hsnd S₁.rect (2 * π - α)
    ((esnd _).2 (by rw [Real.cos_two_pi_sub]))
  obtain ⟨l', hjl'⟩ := exists_joint (S₁.rect.rail k hk) (i := 2 * q₁ + 1) (j := 2 * q₂)
    (by rw [show 2 * q₁ + 1 + 1 = 2 * q₁ + 2 by ring]; exact hq₁) hq₂ (by linarith) (by omega)
  obtain ⟨d₂, r₂, S₂, F₂⟩ := exists_between_windows hr hδ S₁.rect S₁.levelled S₁.embedded hk
    (by linarith) (wfst (π + α) hk1 (by linarith) le_rfl) (wsnd' (2 * π - α) hk0 le_rfl
      (by linarith)) hno₂ hjl'
  have S := S₁.trans S₂ (subset_univ _) (subset_univ _)
  refine ⟨d₂, r₂, S, hfin S (-α) fun θ hθ => ?_⟩
  by_cases h1 : θ ≤ α
  · exact (wsnd θ hk0 hθ.1 h1).framedAt hr S.rect S.embedded hk
  by_cases h2 : θ < π - α
  · refine S₂.framed θ (not_mem_Icc_of_window (e₀ := α) (e₁ := 2 * π - α) (by linarith)
      ⟨(not_le.1 h1).le, by linarith⟩ ?_ fun hm => by linarith [hm.1]) (F₁ θ ⟨not_le.1 h1, h2⟩)
    exact fun x hx' => ⟨by linarith [hx'.1], hx'.2.le⟩
  by_cases h3 : θ ≤ π + α
  · exact (wfst θ hk1 (not_lt.1 h2) h3).framedAt hr S.rect S.embedded hk
  · exact F₂ θ ⟨not_le.1 h3, by linarith [hθ.2]⟩

end Knot.SpineModel.Framing

end
