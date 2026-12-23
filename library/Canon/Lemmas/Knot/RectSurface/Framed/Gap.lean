/-
Framing between two anchors.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Turns
import Canon.Lemmas.Knot.RectSurface.Framed.Flatten

/-!
# Framing between two anchors

Between two anchors, where the normal field is `±(1, 1, 0)`, all its turning is pushed into one
level stretch of a vertical interval (`exists_prepared`) and then replaced by jogs; the result
crosses all lines between the anchors (`exists_gap_framed`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ}

theorem cos_int_mul_pi_sq (n : ℤ) : Real.cos (n * π) * Real.cos (n * π) = 1 := by
  have h := Real.sin_sq_add_cos_sq ((n : ℝ) * π)
  rw [Real.sin_int_mul_pi] at h
  linarith

/-- A continuous angle that only takes multiples of `π` is constant. -/
theorem exists_angle_eq {φ : ℝ → ℝ} (hφ : Continuous φ) {x y : ℝ} (hxy : x ≤ y) {c : ℝ}
    (hs : ∀ θ ∈ Icc x y, Real.sin (φ θ) = 0 ∧ Real.cos (φ θ) = c) :
    ∃ n : ℤ, Real.cos (n * π) = c ∧ ∀ θ ∈ Icc x y, φ θ = n * π := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (hs x (left_mem_Icc.2 hxy)).1
  refine ⟨n, hn.symm ▸ (hs x (left_mem_Icc.2 hxy)).2, fun θ hθ => ?_⟩
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (hs θ hθ).1
  rw [← hm, mul_left_inj' Real.pi_ne_zero, Int.cast_inj]
  by_contra hne
  have hsub : uIcc x θ ⊆ Icc x y := uIcc_subset_Icc (left_mem_Icc.2 hxy) hθ
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    obtain ⟨z, hz, hz'⟩ := intermediate_value_uIcc hφ.continuousOn
      (show (m : ℝ) * π + π / 2 ∈ uIcc (φ x) (φ θ) from mem_uIcc.2 (Or.inr
        ⟨by rw [← hm]; linarith [Real.pi_pos],
          by rw [← hn]; nlinarith [Real.pi_pos]⟩))
    have := (hs z (hsub hz)).1
    rw [hz', Real.sin_add_pi_div_two] at this
    exact cos_int_mul_pi_ne_zero m this
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    obtain ⟨z, hz, hz'⟩ := intermediate_value_uIcc hφ.continuousOn
      (show (n : ℝ) * π + π / 2 ∈ uIcc (φ x) (φ θ) from mem_uIcc.2 (Or.inl
        ⟨by rw [← hn]; linarith [Real.pi_pos],
          by rw [← hm]; nlinarith [Real.pi_pos]⟩))
    have := (hs z (hsub hz)).1
    rw [hz', Real.sin_add_pi_div_two] at this
    exact cos_int_mul_pi_ne_zero n this

/-- Next to an anchor the angle of the normal field is a multiple of `π`. -/
theorem exists_anchor_angle (h : IsRectilinear g a δ d r) (hk : k < 2 * g) {φ : ℝ → ℝ}
    (hφc : Continuous φ)
    (hφ : ∀ θ, normalCoord (deriv (d.c k) θ) (d.ν k θ) =
      ‖normalCoord (deriv (d.c k) θ) (d.ν k θ)‖ * Complex.exp (φ θ * Complex.I))
    {x y : ℝ} (hxy : x ≤ y) {n₀ : ℤ}
    (hν : ∀ θ ∈ Icc x y, d.ν k θ = vec (Real.cos (n₀ * π)) (Real.cos (n₀ * π)) 0) :
    ∃ n : ℤ, Real.cos (n * π) = Real.cos (n₀ * π) ∧ ∀ θ ∈ Icc x y, φ θ = n * π := by
  refine exists_angle_eq hφc hxy fun θ hθ => ?_
  set v := deriv (d.c k) θ
  set K := frameSq v / ‖v‖
  have hva := isAcross_deriv h hk θ
  have hK : 0 < K := div_pos hva.frameSq_pos (norm_pos_iff.2 hva.ne_zero)
  set c := Real.cos (n₀ * π)
  have hc : |c| = 1 := by
    have := cos_int_mul_pi_sq n₀
    nlinarith [abs_mul_abs_self c, abs_nonneg c]
  have h1 := hφ θ
  rw [hν θ hθ, normalCoord_diag, Complex.norm_real, Real.norm_eq_abs, abs_mul, hc,
    abs_of_pos hK, one_mul] at h1
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h2 h3
  refine ⟨(mul_eq_zero.1 h3.symm).resolve_left hK.ne', mul_left_cancel₀ hK.ne' ?_⟩
  rw [← h2, mul_comm]

theorem exists_signed (n n' : ℤ) : ∃ (e : ℤ) (N : ℕ), (e = 1 ∨ e = -1) ∧ e * N = n' - n := by
  rcases le_or_gt n n' with h | h
  exacts [⟨1, (n' - n).toNat, Or.inl rfl, by omega⟩, ⟨-1, (n - n').toNat, Or.inr rfl, by omega⟩]

/-- **All turning between two anchors is pushed into a level stretch.** -/
theorem exists_prepared (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (he : IsEmbedded g a d) (hk : k < 2 * g) {p p₁ p₂ p' : ℝ}
    (hp : p < p₁) (hp' : p₂ < p') (hlen : p' < p + 2 * π)
    (hw : ∀ θ ∈ Ioo p p', ¬ InWindow g a δ k θ) {n₀ n₁ : ℤ}
    (h₀ : ∀ θ ∈ Icc p p₁, d.ν k θ = vec (Real.cos (n₀ * π)) (Real.cos (n₀ * π)) 0)
    (h₁ : ∀ θ ∈ Icc p₂ p', d.ν k θ = vec (Real.cos (n₁ * π)) (Real.cos (n₁ * π)) 0)
    {q : ℤ} {A B : ℝ} (hAB : A < B) (hA : (r k).τ (2 * q) ≤ A) (hA' : p₁ ≤ A)
    (hB : B ≤ (r k).τ (2 * q + 1)) (hB' : B ≤ p₂) :
    ∃ (d' : SpineData) (f₀ f₁ σ ht : ℝ) (n e : ℤ) (N : ℕ), (e = 1 ∨ e = -1) ∧ A < f₀ ∧ f₀ < f₁ ∧
      f₁ < B ∧ IsFramingStep g a δ k (Icc p p') d r d' r ∧
      IsTurnStretch g a δ d' r k q f₀ f₁ σ ht (turnFun n e N f₀ f₁) ∧
      (∀ θ ∈ Icc p p', θ ∉ Icc f₀ f₁ → FramedAt d' r k θ) ∧
      ∀ θ ∈ Icc p p', θ ∉ Icc A B → d'.ν k θ 1 ≠ 0 := by
  obtain ⟨e₀, e₁, hAe, he01, heB, hY, hπ⟩ := exists_generic h hk hAB hA hB
  set u := (e₁ - e₀) / 8 with hu
  have hupos : 0 < u := by rw [hu]; linarith
  have he₁ : e₁ = e₀ + 8 * u := by rw [hu]; ring
  have hlen' : ∀ {S : Set ℝ}, S ⊆ Icc p p' → ∀ θ ∈ Icc p p', θ ∉ S →
      ∀ n : ℤ, θ + n * (2 * π) ∉ S := fun hS θ hθ hm => not_mem_Icc_of_window hlen hθ hS hm
  have hE : Icc e₀ e₁ ⊆ Icc p p' := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨d₁, ht, S₁, hht, hlev, hy⟩ := exists_flattened (q := q) hr hδ h hl he hk
    (e₀ := e₀) (f₀ := e₀ + u) (f₁ := e₁ - u) (e₁ := e₁) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) fun θ hθ => hw θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hrl := S₁.rect.rail k hk
  have hc₁ : Differentiable ℝ (d₁.c k) := (S₁.rect.data.smooth_c k).differentiable (by simp)
  have a₀ : ∀ θ ∈ Icc p p₁, d₁.ν k θ = vec (Real.cos (n₀ * π)) (Real.cos (n₀ * π)) 0 :=
    fun θ hθ => (S₁.keep θ (hlen' hE θ ⟨hθ.1, by linarith [hθ.2]⟩
      fun hm => by linarith [hm.1, hθ.2])).trans (h₀ θ hθ)
  have a₁ : ∀ θ ∈ Icc p₂ p', d₁.ν k θ = vec (Real.cos (n₁ * π)) (Real.cos (n₁ * π)) 0 :=
    fun θ hθ => (S₁.keep θ (hlen' hE θ ⟨by linarith [hθ.1], hθ.2⟩
      fun hm => by linarith [hm.2, hθ.1])).trans (h₁ θ hθ)
  -- the angle of the normal field
  set v := deriv (d₁.c k)
  have hva : ∀ θ, IsAcross (v θ) := fun θ => isAcross_deriv S₁.rect hk θ
  obtain ⟨φ, hφs, hφ⟩ := exists_contDiff_angle
    (contDiff_normalCoord (contDiff_infty_iff_deriv.1 (S₁.rect.data.smooth_c k)).2
      (S₁.rect.data.smooth_ν k) fun θ => (hva θ).ne_zero)
    fun θ => normalCoord_ne_zero (hva θ) (S₁.embedded.independent k hk θ)
  obtain ⟨n, hn, hnφ⟩ := exists_anchor_angle S₁.rect hk hφs.continuous hφ hp.le a₀
  obtain ⟨n', hn', hnφ'⟩ := exists_anchor_angle S₁.rect hk hφs.continuous hφ hp'.le a₁
  obtain ⟨e, N, he', heN⟩ := exists_signed n n'
  -- the sign
  have hΔ : (r k).Y q - (r k).Y (q - 1) ≠ 0 := fun h0 => by
    have h2 := hrl.deriv_vertical q ((e₀ + e₁) / 2) ⟨by linarith, by linarith⟩
    rw [h0, zero_mul] at h2
    exact lt_irrefl _ h2
  set σ : ℝ := if 0 < (r k).Y q - (r k).Y (q - 1) then 1 else -1 with hσ
  have hsign : 0 < σ * ((r k).Y q - (r k).Y (q - 1)) := by
    rw [hσ]
    split_ifs with h2
    · simpa using h2
    · linarith [lt_of_le_of_ne (not_lt.1 h2) hΔ]
  -- the target
  set f₀ := e₀ + 3 * u with hf₀
  set f₁ := e₁ - 3 * u with hf₁
  have hf : f₀ < f₁ := by rw [hf₀, hf₁]; linarith
  set ψ := turnFun n e N f₀ f₁ with hψdef
  set μ := plateau (e₀ + 2 * u) f₀ f₁ (e₁ - 2 * u) with hμdef
  have hu23 : e₀ + 2 * u < f₀ ∧ f₁ < e₁ - 2 * u :=
    ⟨by rw [hf₀]; linarith, by rw [hf₁]; linarith⟩
  set T : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ =>
    vec (Real.cos (ψ θ)) ((1 - μ θ) * Real.cos (ψ θ)) (-(σ * Real.sin (ψ θ))) with hT
  have hψ0 : ∀ θ, θ ≤ f₀ → ψ θ = n * π := fun θ hθ => by
    simp only [hψdef, turnFun, step_eq_zero hf hθ]
    ring
  have hψ1 : ∀ θ, f₁ ≤ θ → ψ θ = n' * π := fun θ hθ => by
    simp only [hψdef, turnFun, step_eq_one hf hθ]
    have : ((e : ℝ) * N) = n' - n := by exact_mod_cast heN
    linear_combination π * this
  have hint : ∀ θ, θ ∉ Ioo f₀ f₁ → ∃ m : ℤ, ψ θ = m * π := fun θ hθ => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
    exact hθ.elim (fun h' => ⟨n, hψ0 θ h'⟩) fun h' => ⟨n', hψ1 θ h'⟩
  have hdiag : ∀ θ, θ ∉ Ioo (e₀ + 2 * u) (e₁ - 2 * u) →
      T θ = vec (Real.cos (ψ θ)) (Real.cos (ψ θ)) 0 ∧ Real.sin (ψ θ) = 0 ∧
        Real.cos (ψ θ) ≠ 0 := by
    intro θ hθ
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
    obtain ⟨m, hm⟩ := hint θ fun h' => by
      rcases hθ with h2 | h2 <;> linarith [h'.1, h'.2, hu23.1, hu23.2]
    refine ⟨?_, by rw [hm, Real.sin_int_mul_pi], by rw [hm]; exact cos_int_mul_pi_ne_zero m⟩
    simp only [hT, hμdef, plateau_eq_zero hu23.1 hu23.2 hθ, hm, Real.sin_int_mul_pi]
    simp
  have hTp : ∀ θ ≤ p₁, T θ = vec (Real.cos (n₀ * π)) (Real.cos (n₀ * π)) 0 := fun θ hθ => by
    rw [(hdiag θ fun hm => by linarith [hm.1]).1, hψ0 θ (by linarith), hn]
  have hTp' : ∀ θ, p₂ ≤ θ → T θ = vec (Real.cos (n₁ * π)) (Real.cos (n₁ * π)) 0 := fun θ hθ => by
    rw [(hdiag θ fun hm => by linarith [hm.2]).1, hψ1 θ (by linarith), hn']
  have hψs : ContDiff ℝ ∞ ψ := contDiff_turnFun ..
  have hTs : ContDiff ℝ ∞ T := contDiff_vec (Real.contDiff_cos.comp hψs)
    ((contDiff_const.sub (contDiff_plateau _ _ _ _)).mul (Real.contDiff_cos.comp hψs))
    (contDiff_const.mul (Real.contDiff_sin.comp hψs)).neg
  have hcoord : ∀ θ ∈ Ioo p p', ∃ K > 0,
      normalCoord (v θ) (T θ) = (K : ℝ) * Complex.exp (ψ θ * Complex.I) := by
    intro θ _
    by_cases hm : θ ∈ Ioo (e₀ + 2 * u) (e₁ - 2 * u)
    · have hI : θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) :=
        ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hv1 := hrl.deriv_vertical q θ hI
      have hv0 : v θ 1 ≠ 0 := right_ne_zero_of_mul hv1.ne'
      refine ⟨|v θ 1|, abs_pos.2 hv0, normalCoord_level
        (deriv_vertI S₁.rect hk (Ioo_subset_Icc_self hI))
        (deriv_coord_eq_zero hc₁ (x := e₀ + u) (x' := e₁ - u)
          ⟨by linarith [hm.1], by linarith [hm.2]⟩ fun y hy => hlev y (Ioo_subset_Icc_self hy))
        ?_ _ _⟩
      rw [hσ]
      split_ifs with h2
      · rw [one_mul, abs_of_pos ((mul_pos_iff_of_pos_left h2).1 hv1)]
      · rw [neg_one_mul, abs_of_neg]
        nlinarith [not_lt.1 h2]
    · obtain ⟨eT, es, -⟩ := hdiag θ hm
      refine ⟨frameSq (v θ) / ‖v θ‖,
        div_pos (hva θ).frameSq_pos (norm_pos_iff.2 (hva θ).ne_zero), ?_⟩
      rw [eT, normalCoord_diag, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, es]
      push_cast
      ring
  obtain ⟨d₂, q1, q2, q3, q4, q5, q6, q7, q8⟩ := exists_turned hr hδ S₁.rect S₁.levelled
    S₁.embedded hk (s := (p + p') / 2 - π) (p := p) (p' := p') (by linarith) (by linarith) hw
    hφs hψs hTs hφ hcoord hp hp' fun θ hθ hθ' => by
      rcases hθ' with h' | h'
      · exact ⟨(hTp θ h').trans (a₀ θ ⟨hθ.1.le, h'⟩).symm,
          (hψ0 θ (by linarith)).trans (hnφ θ ⟨hθ.1.le, h'⟩).symm⟩
      · exact ⟨(hTp' θ h').trans (a₁ θ ⟨h', hθ.2.le⟩).symm,
          (hψ1 θ (by linarith)).trans (hnφ' θ ⟨h', hθ.2.le⟩).symm⟩
  have hν₂ : ∀ θ ∈ Icc p p', d₂.ν k θ = T θ := fun θ hθ => by
    by_cases hm : θ ∈ Ioo p p'
    · exact q8 θ hm
    rw [q7 θ (hlen' Ioo_subset_Icc_self θ hθ hm)]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
    rcases hm with hm | hm
    · rw [a₀ θ ⟨hθ.1, by linarith⟩, hTp θ (by linarith)]
    · rw [a₁ θ ⟨by linarith, hθ.2⟩, hTp' θ (by linarith)]
  have S₂ : IsFramingStep g a δ k (Ioo p p') d₁ r d₂ r :=
    ⟨q1, q2, q3, q4, fun j hj => ⟨rfl, by rw [q5], q6 j hj⟩, q7, fun θ hθ hf => by
      rw [FramedAt, q7 θ hθ]
      exact hf⟩
  refine ⟨d₂, f₀, f₁, σ, ht, n, e, N, he', by linarith [hu23.1], hf, by linarith [hu23.2],
    S₁.trans S₂ hE Ioo_subset_Icc_self,
    { rect := q1, levelled := q2, embedded := q3, lt := hk, left := by linarith [hu23.1]
      right := by linarith [hu23.2], height_pos := hht, sign := hsign
      level := fun θ hθ => q5.symm ▸
        hlev θ ⟨by linarith [hθ.1, hu23.1], by linarith [hθ.2, hu23.2]⟩
      avoid := fun j hj i θ hθ => by
        rw [q5, hy]
        exact hY j hj i θ ⟨by linarith [hθ.1, hu23.1], by linarith [hθ.2, hu23.2]⟩
      no_window := fun θ hθ =>
        hw θ ⟨by linarith [hθ.1, hu23.1], by linarith [hθ.2, hu23.2]⟩
      no_branch := fun m hm => hπ m ⟨by linarith [hm.1, hu23.1], by linarith [hm.2, hu23.2]⟩
      normal := fun θ hθ => by
        rw [hν₂ θ ⟨by linarith [hθ.1, hu23.1], by linarith [hθ.2, hu23.2]⟩]
        simp only [hT, hμdef, turnVec, plateau_eq_one hu23.1 hu23.2 hθ.1 hθ.2, sub_self,
          zero_mul, hψdef] },
    fun θ hθ hm => ?_, fun θ hθ hm => ?_⟩
  · by_cases hi : θ ∈ Ioo (e₀ + 2 * u) (e₁ - 2 * u)
    · refine framedAt_vertI (q1.rail k hk) ⟨by linarith [hi.1], by linarith [hi.2]⟩ ?_
      obtain ⟨m, hm'⟩ := hint θ fun h' => hm (Ioo_subset_Icc_self h')
      rw [hν₂ θ hθ, hT]
      show Real.cos (ψ θ) ≠ 0
      rw [hm']
      exact cos_int_mul_pi_ne_zero m
    · obtain ⟨eT, -, hc⟩ := hdiag θ hi
      rw [FramedAt, hν₂ θ hθ, eT]
      exact ⟨fun _ _ => hc, fun _ _ => hc⟩
  · obtain ⟨eT, -, hc⟩ := hdiag θ fun hi =>
      hm ⟨by linarith [hi.1], by linarith [hi.2]⟩
    rw [hν₂ θ hθ, eT]
    exact hc

/-- **Between two anchors the normal field may be made to cross all lines.** -/
theorem exists_gap_framed (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (he : IsEmbedded g a d) (hk : k < 2 * g) {p p₁ p₂ p' : ℝ}
    (hp : p < p₁) (hp' : p₂ < p') (hlen : p' < p + 2 * π)
    (hw : ∀ θ ∈ Ioo p p', ¬ InWindow g a δ k θ) {n₀ n₁ : ℤ}
    (h₀ : ∀ θ ∈ Icc p p₁, d.ν k θ = vec (Real.cos (n₀ * π)) (Real.cos (n₀ * π)) 0)
    (h₁ : ∀ θ ∈ Icc p₂ p', d.ν k θ = vec (Real.cos (n₁ * π)) (Real.cos (n₁ * π)) 0)
    {i : ℤ} (hi : (r k).τ i ∈ Ioo p₁ p₂) :
    ∃ d' r', IsFramingStep g a δ k (Icc p p') d r d' r' ∧
      ∀ θ ∈ Icc p p', FramedAt d' r' k θ := by
  have hmono := (h.rail k hk).strictMono
  rcases Int.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [← two_mul] at hi
    have hlt := hmono (lt_add_one (2 * q))
    have hlt' := hmono (sub_one_lt (2 * q))
    obtain ⟨d', f₀, f₁, σ, ht, n, e, N, he', hf₀, hf, hf₁, S₁, T, hF, hny⟩ :=
      exists_prepared hr hδ h hl he hk hp hp' hlen hw h₀ h₁ (q := q) (A := (r k).τ (2 * q))
        (B := min p₂ ((r k).τ (2 * q + 1))) (lt_min hi.2 hlt) le_rfl hi.1.le (min_le_right _ _)
        (min_le_left _ _)
    have hf₁' := hf₁.trans_le (min_le_left _ _)
    obtain ⟨z₀, hz, hz'⟩ := exists_between (max_lt hi.1 hlt' :
      max p₁ ((r k).τ (2 * q - 1)) < (r k).τ (2 * q))
    obtain ⟨z₁, h01, hz₁⟩ := exists_between hz'
    rw [max_lt_iff] at hz
    obtain ⟨d'', r'', S₂, hF₂⟩ := exists_jogs_before hr hδ he' N T le_rfl hf le_rfl hz.2 h01 hz₁
      (fun θ hθ => hny θ ⟨by linarith [hθ.1, hz.1], by linarith [hθ.2, hi.2]⟩
        fun hm => by linarith [hm.1, hθ.2])
      fun θ hθ => hw θ ⟨by linarith [hθ.1, hz.1], by linarith [hθ.2]⟩
    have hsub : Icc f₀ f₁ ⊆ Icc p p' := Icc_subset_Icc (by linarith [hi.1]) (by linarith)
    refine ⟨d'', r'', S₁.trans S₂ subset_rfl hsub, fun θ hθ => ?_⟩
    by_cases hm : θ ∈ Icc f₀ f₁
    · exact hF₂ θ hm
    · exact S₂.framed θ (not_mem_Icc_of_window hlen hθ hsub hm) (hF θ hθ hm)
  · have hlt := hmono (show 2 * q + 1 < 2 * q + 2 by omega)
    have hlt' := hmono (lt_add_one (2 * q))
    obtain ⟨d', f₀, f₁, σ, ht, n, e, N, he', hf₀, hf, hf₁, S₁, T, hF, hny⟩ :=
      exists_prepared hr hδ h hl he hk hp hp' hlen hw h₀ h₁ (q := q)
        (A := max p₁ ((r k).τ (2 * q))) (B := (r k).τ (2 * q + 1)) (max_lt hi.1 hlt')
        (le_max_right _ _) (le_max_left _ _) le_rfl hi.2.le
    have hf₀' := lt_of_le_of_lt (le_max_left _ _) hf₀
    obtain ⟨z₁, hz, hz'⟩ := exists_between (lt_min hi.2 hlt :
      (r k).τ (2 * q + 1) < min p₂ ((r k).τ (2 * q + 2)))
    obtain ⟨z₀, hz₀, h01⟩ := exists_between hz
    rw [lt_min_iff] at hz'
    obtain ⟨d'', r'', S₂, hF₂⟩ := exists_jogs_after hr hδ he' N T le_rfl hf le_rfl hz₀ h01 hz'.2
      (fun θ hθ => hny θ ⟨by linarith [hθ.1, hi.1], by linarith [hθ.2, hz'.1]⟩
        fun hm => by linarith [hm.2, hθ.1])
      fun θ hθ => hw θ ⟨by linarith [hθ.1], by linarith [hθ.2, hz'.1]⟩
    have hsub : Icc f₀ f₁ ⊆ Icc p p' := Icc_subset_Icc (by linarith) (by linarith [hi.2])
    refine ⟨d'', r'', S₁.trans S₂ subset_rfl hsub, fun θ hθ => ?_⟩
    by_cases hm : θ ∈ Icc f₀ f₁
    · exact hF₂ θ hm
    · exact S₂.framed θ (not_mem_Icc_of_window hlen hθ hsub hm) (hF θ hθ hm)

end Knot.SpineModel.Framing

end
