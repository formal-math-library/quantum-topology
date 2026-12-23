/-
Anchors next to the windows.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Gap
import Canon.Lemmas.Knot.RectSurface.Ordered.Marks

/-!
# Anchors next to the windows

In the windows the normal field crosses the lines (`InWindow.crosses`).  Near such a time it may
be turned into `±(1, 1, 0)` on an interval (`exists_anchor`), so between two windows it may be
made to cross all lines (`exists_between_windows`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ}

/-- In a window the circle is inside an interval and the normal field crosses its line. -/
theorem InWindow.crosses {θ : ℝ} (hw : InWindow g a δ k θ) (hr : IsRoots g a)
    (h : IsRectilinear g a δ d r) (he : IsEmbedded g a d) (hk : k < 2 * g) :
    (∃ q, θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) ∧ d.ν k θ 0 ≠ 0) ∨
      ∃ q, θ ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2)) ∧ d.ν k θ 1 ≠ 0 := by
  have hne : d.ν k θ ≠ 0 := fun h0 => by
    refine normalCoord_ne_zero (isAcross_deriv h hk θ) (he.independent k hk θ) ?_
    rw [h0, ← zero_smul ℝ (d.ν k θ), normalCoord_smul, Complex.ofReal_zero, zero_mul]
  rcases hw with ⟨h1, h2⟩ | ⟨j, rfl, h1, h2⟩
  · obtain ⟨q, hq⟩ := h.window_fst k h1 θ h2
    obtain ⟨e0, e2⟩ := h.normal_fst_window hr h1 h2
    exact Or.inr ⟨q, hq, fun e1 => hne (ext_coord e0 e1 e2)⟩
  · obtain ⟨q, hq⟩ := h.window_snd j h1 θ h2
    obtain ⟨e1, e2⟩ := h.normal_snd_window hr h1 h2
    exact Or.inl ⟨q, hq, fun e0 => hne (ext_coord e0 e1 e2)⟩

theorem framedAt_horI {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hr : (r k).IsRailOf c) {q : ℤ}
    {θ : ℝ} (hθ : θ ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2))) (hν : d.ν k θ 1 ≠ 0) :
    FramedAt d r k θ := by
  refine ⟨fun i hi => ?_, fun _ _ => hν⟩
  have h1 := hr.strictMono.lt_iff_lt.1 (hi.1.trans_lt hθ.2)
  have h2 := hr.strictMono.lt_iff_lt.1 (hθ.1.trans_le hi.2)
  omega

/-- The normal field crosses the lines in the windows. -/
theorem InWindow.framedAt {θ : ℝ} (hw : InWindow g a δ k θ) (hr : IsRoots g a)
    (h : IsRectilinear g a δ d r) (he : IsEmbedded g a d) (hk : k < 2 * g) :
    FramedAt d r k θ := by
  rcases hw.crosses hr h he hk with ⟨q, hq, hν⟩ | ⟨q, hq, hν⟩
  exacts [framedAt_vertI (h.rail k hk) hq hν, framedAt_horI (h.rail k hk) hq hν]

/-- **An anchor**: where the normal field crosses a line it may be turned into `±(1, 1, 0)`. -/
theorem exists_anchor (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (he : IsEmbedded g a d) (hk : k < 2 * g) {A B : ℝ} (hAB : A < B)
    (hlen : B < A + 2 * π) (hw : ∀ θ ∈ Ioo A B, ¬ InWindow g a δ k θ)
    (hI : (∃ q, Icc A B ⊆ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) ∧
        ∀ θ ∈ Icc A B, d.ν k θ 0 ≠ 0) ∨
      ∃ q, Icc A B ⊆ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2)) ∧
        ∀ θ ∈ Icc A B, d.ν k θ 1 ≠ 0) :
    ∃ d' p p₁, ∃ n : ℤ, A < p ∧ p < p₁ ∧ p₁ < B ∧ IsFramingStep g a δ k (Ioo A B) d r d' r ∧
      (∀ θ ∈ Icc p p₁, d'.ν k θ = vec (Real.cos (n * π)) (Real.cos (n * π)) 0) ∧
      ∀ θ ∈ Ioo A B, FramedAt d' r k θ := by
  obtain ⟨i, hv, hν, hF⟩ : ∃ i : Fin 3, (∀ θ ∈ Icc A B, deriv (d.c k) θ i = 0 ∧ i ≠ 2) ∧
      (∀ θ ∈ Icc A B, d.ν k θ i ≠ 0) ∧
      ∀ d' : SpineData, ∀ θ ∈ Ioo A B, d'.ν k θ i ≠ 0 → FramedAt d' r k θ := by
    rcases hI with ⟨q, hq, hν⟩ | ⟨q, hq, hν⟩
    · exact ⟨0, fun θ hθ => ⟨deriv_vertI h hk (Ioo_subset_Icc_self (hq hθ)), by decide⟩, hν,
        fun d' θ hθ => framedAt_vertI (h.rail k hk) (hq (Ioo_subset_Icc_self hθ))⟩
    · exact ⟨1, fun θ hθ => ⟨deriv_horI h hk (Ioo_subset_Icc_self (hq hθ)), by decide⟩, hν,
        fun d' θ hθ => framedAt_horI (h.rail k hk) (hq (Ioo_subset_Icc_self hθ))⟩
  have hνc : Continuous fun θ => d.ν k θ i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (h.data.smooth_ν k).continuous
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ θ ∈ Icc A B, 0 < Real.cos (n * π) * d.ν k θ i := by
    have hsign : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, 0 < d.ν k x i → 0 < d.ν k y i := by
      intro x hx y hy hp
      by_contra hn
      obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hνc.continuousOn
        (show (0 : ℝ) ∈ uIcc (d.ν k x i) (d.ν k y i) from mem_uIcc_of_ge (not_lt.1 hn) hp.le)
      exact hν t (uIcc_subset_Icc hx hy ht) h0
    by_cases hp : 0 < d.ν k A i
    · exact ⟨0, fun θ hθ => by simpa using hsign A (left_mem_Icc.2 hAB.le) θ hθ hp⟩
    · refine ⟨1, fun θ hθ => ?_⟩
      simpa using lt_of_le_of_ne
        (not_lt.1 fun h' => hp (hsign θ hθ A (left_mem_Icc.2 hAB.le) h')) (hν θ hθ)
  set c := Real.cos (n * π)
  set u := (B - A) / 5 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hB : B = A + 5 * u := by rw [hu]; ring
  set μ := plateau (A + u) (A + 2 * u) (A + 3 * u) (A + 4 * u) with hμ
  set D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t θ => (t * μ θ) • (vec c c 0 - d.ν k θ)
    with hD
  have hDs : ContDiff ℝ ∞ (uncurry D) :=
    (contDiff_fst.mul ((contDiff_plateau _ _ _ _).comp contDiff_snd)).smul
      (contDiff_const.sub ((h.data.smooth_ν k).comp contDiff_snd))
  have hsupp : ∀ t θ, θ ∉ Ioo A B → D t θ = 0 := fun t θ hθ => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
    simp only [hD, hμ, plateau_eq_zero (show A + u < A + 2 * u by linarith)
      (show A + 3 * u < A + 4 * u by linarith)
      (hθ.imp (fun h => show θ ≤ A + u by linarith) fun h => show A + 4 * u ≤ θ by linarith),
      mul_zero, zero_smul]
  have hcc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioo A B, (d.ν k θ + D t θ) i ≠ 0 := by
    intro t ht θ hθ h0
    have h1 := hn θ (Ioo_subset_Icc_self hθ)
    have hi2 := (hv θ (Ioo_subset_Icc_self hθ)).2
    have e : (d.ν k θ + D t θ) i = (1 - t * μ θ) * d.ν k θ i + t * μ θ * c := by
      simp only [hD, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [show vec c c 0 i = c by fin_cases i <;> first | rfl | exact absurd rfl hi2]
      ring
    rw [e] at h0
    obtain ⟨m0, m1⟩ := plateau_mem (A + u) (A + 2 * u) (A + 3 * u) (A + 4 * u) θ
    have htm : t * μ θ ≤ 1 := mul_le_one₀ ht.2 m0 m1
    have hc2 : c * c = 1 := cos_int_mul_pi_sq n
    have h2 : (1 - t * μ θ) * (c * d.ν k θ i) + t * μ θ * (c * c) = 0 := by
      linear_combination c * h0
    rw [hc2, mul_one] at h2
    rcases eq_or_lt_of_le htm with e1 | e1
    · rw [e1] at h2
      norm_num at h2
    · nlinarith [mul_pos (sub_pos.2 e1) h1, mul_nonneg ht.1 m0]
  obtain ⟨d', q1, q2, q3, q4, q5, q6, q7, q8⟩ := exists_reframed (k := k) hr hδ h hl he hk
    (s := (A + B) / 2 - π) (p := A) (p' := B) (by linarith) (by linarith) hDs hsupp
    (fun θ => by simp [hD]) hw fun t ht θ hθ =>
      injective_of_coord ((h.rail k hk).deriv_ne_zero θ) (hv θ (Ioo_subset_Icc_self hθ)).1
        (hcc t ht θ hθ)
  refine ⟨d', A + 2 * u, A + 3 * u, n, by linarith, by linarith, by linarith,
    ⟨q1, q2, q3, q4, fun j hj => ⟨rfl, by rw [q5], q6 j hj⟩, q7, fun θ hθ hf => ?_⟩,
    fun θ hθ => ?_, fun θ hθ => hF d' θ hθ ?_⟩
  · rw [FramedAt, q7 θ hθ]
    exact hf
  · rw [q8 θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    simp only [hD, hμ, plateau_eq_one (show A + u < A + 2 * u by linarith)
      (show A + 3 * u < A + 4 * u by linarith) hθ.1 hθ.2, one_mul, one_smul, add_sub_cancel]
    rfl
  · rw [q8 θ hθ]
    exact hcc 1 (right_mem_Icc.2 zero_le_one) θ hθ

/-- Short intervals next to a window are inside the interval of the window. -/
theorem exists_margin {θ : ℝ} (hw : InWindow g a δ k θ) (hr : IsRoots g a)
    (h : IsRectilinear g a δ d r) (he : IsEmbedded g a d) (hk : k < 2 * g) :
    ∃ ε > 0, ∀ A B, θ - ε ≤ A → B ≤ θ + ε →
      (∃ q, Icc A B ⊆ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) ∧
        ∀ φ ∈ Icc A B, d.ν k φ 0 ≠ 0) ∨
      ∃ q, Icc A B ⊆ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2)) ∧
        ∀ φ ∈ Icc A B, d.ν k φ 1 ≠ 0 := by
  have key : ∀ (i : Fin 3) (x y : ℝ), θ ∈ Ioo x y → d.ν k θ i ≠ 0 →
      ∃ ε > 0, ∀ A B, θ - ε ≤ A → B ≤ θ + ε → Icc A B ⊆ Ioo x y ∧
        ∀ φ ∈ Icc A B, d.ν k φ i ≠ 0 := fun i x y hθ hν => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.inter (isOpen_ne.preimage
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (h.data.smooth_ν k).continuous)))
      θ ⟨hθ, hν⟩
    refine ⟨ε / 2, half_pos hε, fun A B hA hB => ?_⟩
    have hsub : ∀ φ ∈ Icc A B, φ ∈ Metric.ball θ ε := fun φ hφ => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hφ.1, hφ.2]
    exact ⟨fun φ hφ => (hball (hsub φ hφ)).1, fun φ hφ => (hball (hsub φ hφ)).2⟩
  rcases hw.crosses hr h he hk with ⟨q, hq, hν⟩ | ⟨q, hq, hν⟩
  · obtain ⟨ε, hε, hsub⟩ := key 0 _ _ hq hν
    exact ⟨ε, hε, fun A B hA hB => Or.inl ⟨q, hsub A B hA hB⟩⟩
  · obtain ⟨ε, hε, hsub⟩ := key 1 _ _ hq hν
    exact ⟨ε, hε, fun A B hA hB => Or.inr ⟨q, hsub A B hA hB⟩⟩

/-- **Between two windows the normal field may be made to cross all lines.** -/
theorem exists_between_windows (hr : IsRoots g a) (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hl : IsLevelled g a d r) (he : IsEmbedded g a d)
    (hk : k < 2 * g) {x y : ℝ} (hlen : y < x + 2 * π) (hx : InWindow g a δ k x)
    (hy : InWindow g a δ k y) (hw : ∀ θ ∈ Ioo x y, ¬ InWindow g a δ k θ)
    {i : ℤ} (hi : (r k).τ i ∈ Ioo x y) :
    ∃ d' r', IsFramingStep g a δ k (Ioo x y) d r d' r' ∧
      ∀ θ ∈ Ioo x y, FramedAt d' r' k θ := by
  have hsub : ∀ {A B : ℝ}, x ≤ A → B ≤ y → Ioo A B ⊆ Ioo x y := fun hA hB =>
    Ioo_subset_Ioo hA hB
  have hno : ∀ {A B θ : ℝ}, x ≤ A → B ≤ y → θ ∈ Icc x y → θ ∉ Ioo A B →
      ∀ n : ℤ, θ + n * (2 * π) ∉ Ioo A B := fun hA hB hθ hm =>
    not_mem_Icc_of_window hlen hθ ((hsub hA hB).trans Ioo_subset_Icc_self) hm
  obtain ⟨ε, hε, hεI⟩ := exists_margin hx hr h he hk
  set B₀ := min (x + ε) (((r k).τ i + x) / 2) with hB₀
  have hB₀x : x < B₀ := lt_min (by linarith) (by linarith [hi.1])
  have hB₀i : B₀ < (r k).τ i := (min_le_right _ _).trans_lt (by linarith [hi.1])
  obtain ⟨d₁, p, p₁, n₀, hp0, hp01, hp1, S₁, a₀, F₁⟩ := exists_anchor hr hδ h hl he hk hB₀x
    (by linarith [hi.2]) (fun θ hθ => hw θ ⟨hθ.1, hθ.2.trans (hB₀i.trans hi.2)⟩)
    (hεI x B₀ (by linarith) (min_le_left _ _))
  obtain ⟨η, hη, hηI⟩ := exists_margin hy hr S₁.rect S₁.embedded hk
  set A₁ := max (y - η) (((r k).τ i + y) / 2) with hA₁
  have hA₁y : A₁ < y := max_lt (by linarith) (by linarith [hi.2])
  have hA₁i : (r k).τ i < A₁ := lt_of_lt_of_le (by linarith [hi.2]) (le_max_right _ _)
  obtain ⟨d₂, p₂, p', n₁, hp2, hp23, hp3, S₂, a₁, F₂⟩ := exists_anchor hr hδ S₁.rect S₁.levelled
    S₁.embedded hk hA₁y (by linarith [hi.1]) (fun θ hθ => hw θ ⟨by linarith [hi.1, hθ.1], hθ.2⟩)
    (hηI A₁ y (le_max_left _ _) (by linarith))
  have a₀' : ∀ θ ∈ Icc p p₁, d₂.ν k θ = vec (Real.cos (n₀ * π)) (Real.cos (n₀ * π)) 0 :=
    fun θ hθ => (S₂.keep θ (hno (by linarith [hi.1]) le_rfl
      ⟨by linarith [hθ.1], by linarith [hθ.2, hi.2]⟩ fun hm => by linarith [hm.1, hθ.2])).trans
        (a₀ θ hθ)
  obtain ⟨d₃, r₃, S₃, F₃⟩ := exists_gap_framed hr hδ S₂.rect S₂.levelled S₂.embedded hk
    (p := p) (p₁ := p₁) (p₂ := p₂) (p' := p') hp01 hp23 (by linarith [hi.1])
    (fun θ hθ => hw θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) a₀' a₁
    (i := i) ⟨by linarith, by linarith⟩
  have hS₃ : Icc p p' ⊆ Ioo x y := fun θ hθ => ⟨hp0.trans_le hθ.1, hθ.2.trans_lt hp3⟩
  refine ⟨d₃, r₃, ((S₁.trans S₂ (hsub le_rfl (hB₀i.trans hi.2).le)
    (hsub (by linarith [hi.1]) le_rfl)).trans S₃ subset_rfl hS₃), fun θ hθ => ?_⟩
  by_cases hm : θ ∈ Icc p p'
  · exact F₃ θ hm
  refine S₃.framed θ
    (not_mem_Icc_of_window hlen (Ioo_subset_Icc_self hθ) (hS₃.trans Ioo_subset_Icc_self) hm) ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hm | hm
  · exact S₂.framed θ (hno (by linarith [hi.1]) le_rfl (Ioo_subset_Icc_self hθ)
      fun h' => by linarith [h'.1]) (F₁ θ ⟨hθ.1, by linarith⟩)
  · exact F₂ θ ⟨by linarith, hθ.2⟩

end Knot.SpineModel.Framing

end
