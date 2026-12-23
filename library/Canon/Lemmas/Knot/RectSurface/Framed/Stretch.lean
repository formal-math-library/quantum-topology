/-
Turns of the normal field on a level stretch.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Jog

/-!
# Turns of the normal field on a level stretch

On a level stretch of a vertical interval the normal field `turnVec σ (ψ θ)` turns in the plane of
the first and third coordinates (`IsTurnStretch`).  The turning function may be changed inside the
stretch (`IsTurnStretch.exists_replaced`), and a jog takes one half turn off it
(`IsTurnStretch.exists_step`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d d' d'' : SpineData} {r r' r'' : ℕ → Rail} {k : ℕ}
  {S S' : Set ℝ}

/-- A step towards a sign framed diagram: an isotopic change that keeps the normal field of the
circle `k` outside `S` and the other circles, and loses no crossing normal outside `S`. -/
structure IsFramingStep (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) (S : Set ℝ) (d : SpineData)
    (r : ℕ → Rail) (d' : SpineData) (r' : ℕ → Rail) : Prop where
  rect : IsRectilinear g a δ d' r'
  levelled : IsLevelled g a d' r'
  embedded : IsEmbedded g a d'
  isotopic : SpineIsotopic g a (realise g a δ d) (realise g a δ d')
  other : ∀ j, j ≠ k → r' j = r j ∧ d'.c j = d.c j ∧ d'.ν j = d.ν j
  keep : ∀ θ, (∀ n : ℤ, θ + n * (2 * π) ∉ S) → d'.ν k θ = d.ν k θ
  framed : ∀ θ, (∀ n : ℤ, θ + n * (2 * π) ∉ S) → FramedAt d r k θ → FramedAt d' r' k θ

theorem IsFramingStep.trans (h₁ : IsFramingStep g a δ k S d r d' r')
    (h₂ : IsFramingStep g a δ k S' d' r' d'' r'') {U : Set ℝ} (hS : S ⊆ U) (hS' : S' ⊆ U) :
    IsFramingStep g a δ k U d r d'' r'' where
  rect := h₂.rect
  levelled := h₂.levelled
  embedded := h₂.embedded
  isotopic := h₁.isotopic.trans h₂.isotopic
  other j hj := by
    obtain ⟨e1, e2, e3⟩ := h₁.other j hj
    obtain ⟨f1, f2, f3⟩ := h₂.other j hj
    exact ⟨f1.trans e1, f2.trans e2, f3.trans e3⟩
  keep θ hθ := (h₂.keep θ fun n hn => hθ n (hS' hn)).trans (h₁.keep θ fun n hn => hθ n (hS hn))
  framed θ hθ hf := h₂.framed θ (fun n hn => hθ n (hS' hn))
    (h₁.framed θ (fun n hn => hθ n (hS hn)) hf)

theorem framedAt_vertI {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hr : (r k).IsRailOf c) {q : ℤ}
    {θ : ℝ} (hθ : θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1))) (hν : d.ν k θ 0 ≠ 0) :
    FramedAt d r k θ := by
  refine ⟨fun _ _ => hν, fun i hi => ?_⟩
  have h1 := hr.strictMono.lt_iff_lt.1 (hi.1.trans_lt hθ.2)
  have h2 := hr.strictMono.lt_iff_lt.1 (hθ.1.trans_le hi.2)
  omega

theorem not_mem_Icc_of_window {e₀ e₁ θ : ℝ} (hlen : e₁ < e₀ + 2 * π) (hθ : θ ∈ Icc e₀ e₁)
    {S : Set ℝ}
    (hS : S ⊆ Icc e₀ e₁) (hm : θ ∉ S) (n : ℤ) : θ + n * (2 * π) ∉ S := by
  intro hn
  have hn' := hS hn
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [hn'.1, hθ.2, Real.two_pi_pos]
  · simp only [Int.cast_zero, zero_mul, add_zero] at hn
    exact hm hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith [hn'.2, hθ.1, Real.two_pi_pos]

/-- The vector with angle `ψ` in the plane of the first and third coordinates. -/
def turnVec (σ ψ : ℝ) : EuclideanSpace ℝ (Fin 3) := vec (Real.cos ψ) 0 (-(σ * Real.sin ψ))

/-- A level stretch of a vertical interval on which the normal field turns by the angle `ψ`. -/
structure IsTurnStretch (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : SpineData) (r : ℕ → Rail) (k : ℕ)
    (q : ℤ) (e₀ e₁ σ h : ℝ) (ψ : ℝ → ℝ) : Prop where
  rect : IsRectilinear g a δ d r
  levelled : IsLevelled g a d r
  embedded : IsEmbedded g a d
  lt : k < 2 * g
  left : (r k).τ (2 * q) < e₀
  right : e₁ < (r k).τ (2 * q + 1)
  height_pos : 0 < h
  level : ∀ θ ∈ Icc e₀ e₁, d.c k θ 2 = h
  avoid : ∀ j < 2 * g, ∀ i, ∀ θ ∈ Icc e₀ e₁, d.c k θ 1 ≠ (r j).Y i
  no_window : ∀ θ ∈ Icc e₀ e₁, ¬ InWindow g a δ k θ
  no_branch : ∀ n : ℤ, (n : ℝ) * π ∉ Icc e₀ e₁
  sign : 0 < σ * ((r k).Y q - (r k).Y (q - 1))
  normal : ∀ θ ∈ Icc e₀ e₁, d.ν k θ = turnVec σ (ψ θ)

variable {q : ℤ} {e₀ e₁ σ h : ℝ} {ψ ψ' : ℝ → ℝ}

namespace IsTurnStretch

variable (T : IsTurnStretch g a δ d r k q e₀ e₁ σ h ψ)
include T

theorem mem_interval {θ : ℝ} (hθ : θ ∈ Icc e₀ e₁) :
    θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) :=
  ⟨T.left.trans_le hθ.1, hθ.2.trans_lt T.right⟩

theorem right_lt : (r k).τ (2 * q + 1) < (r k).τ (2 * q) + 2 * π := by
  have hr := T.rect.rail k T.lt
  rw [← hr.period]
  exact hr.strictMono (by have := hr.pos; omega)

theorem length_lt : e₁ < e₀ + 2 * π := by linarith [T.left, T.right, T.right_lt]

theorem sigma_ne : σ ≠ 0 := fun h0 => by
  have := T.sign
  simp [h0] at this

theorem not_mem_of_horI {i : ℤ} {θ : ℝ}
    (hθ : θ ∈ Ioo ((r k).τ (2 * i + 1)) ((r k).τ (2 * i + 2))) (n : ℤ) :
    θ + n * (2 * π) ∉ Icc e₀ e₁ := fun hn => by
  have hr := T.rect.rail k T.lt
  have h1 := Ioo_horI_shift hr hθ n
  have h2 := T.mem_interval hn
  have h3 := hr.strictMono.lt_iff_lt.1 (h1.1.trans h2.2)
  have h4 := hr.strictMono.lt_iff_lt.1 (h2.1.trans h1.2)
  omega

theorem injective_turnVec {θ : ℝ} (hθ : θ ∈ Icc e₀ e₁) (hθ' : θ ∈ Ioo e₀ e₁) (ξ : ℝ) :
    Injective (tangentMap (deriv (d.c k) θ) (turnVec σ ξ)) := by
  have hr := T.rect.rail k T.lt
  have v0 := deriv_vertI T.rect T.lt (Ioo_subset_Icc_self (T.mem_interval hθ))
  have v2 := deriv_coord_eq_zero ((T.rect.data.smooth_c k).differentiable (by simp)) hθ' (K := h)
    fun y hy => T.level y (Ioo_subset_Icc_self hy)
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have x0 : z.im * Real.cos ξ = 0 := by
    simpa [tangentMap_apply, turnVec, v0] using
      congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hz
  have x2 : z.im * Real.sin ξ = 0 := by
    simpa [tangentMap_apply, turnVec, v2, T.sigma_ne] using
      congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hz
  have him : z.im = 0 := by
    linear_combination (-z.im) * Real.sin_sq_add_cos_sq ξ + Real.sin ξ * x2 + Real.cos ξ * x0
  rw [tangentMap_apply, him, zero_smul, add_zero, smul_eq_zero] at hz
  exact Complex.ext (hz.resolve_right (hr.deriv_ne_zero θ)) him

/-- **The turning function may be changed inside a stretch.** -/
theorem exists_replaced (hr : IsRoots g a) (hδ : IsWindow g a δ) {p p' : ℝ} (hp : e₀ ≤ p)
    (hp' : p' ≤ e₁) (hs : ContDiff ℝ ∞ ψ) (hs' : ContDiff ℝ ∞ ψ')
    (he : ∀ θ, θ ∉ Ioo p p' → ψ' θ = ψ θ) :
    ∃ d', IsFramingStep g a δ k (Ioo p p') d r d' r ∧
      IsTurnStretch g a δ d' r k q e₀ e₁ σ h ψ' ∧ d'.c = d.c := by
  set D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t θ =>
    turnVec σ ((1 - t) * ψ θ + t * ψ' θ) - turnVec σ (ψ θ) with hDdef
  have hin : Ioo p p' ⊆ Icc e₀ e₁ := fun θ hθ => ⟨hp.trans hθ.1.le, hθ.2.le.trans hp'⟩
  have hT : ∀ {F : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ fun x => turnVec σ (F x) :=
    fun hF => contDiff_vec (Real.contDiff_cos.comp hF) contDiff_const
      (contDiff_const.mul (Real.contDiff_sin.comp hF)).neg
  have hD : ContDiff ℝ ∞ (uncurry D) :=
    (hT (((contDiff_const.sub contDiff_fst).mul (hs.comp contDiff_snd)).add
      (contDiff_fst.mul (hs'.comp contDiff_snd)))).sub (hT (hs.comp contDiff_snd))
  have hsupp : ∀ t θ, θ ∉ Ioo p p' → D t θ = 0 := fun t θ hθ => by
    simp only [hDdef, he θ hθ, ← add_mul, sub_add_cancel, one_mul, sub_self]
  obtain ⟨d', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_reframed (k := k) hr hδ T.rect T.levelled
    T.embedded T.lt (s := (r k).τ (2 * q)) (p := p) (p' := p') (T.left.trans_le hp)
    (by linarith [T.right, T.right_lt]) hD hsupp (fun θ => by simp [hDdef])
    (fun θ hθ => T.no_window θ (hin hθ)) fun t _ θ hθ => by
      rw [T.normal θ (hin hθ)]
      simp only [hDdef, add_sub_cancel]
      exact T.injective_turnVec (hin hθ) ⟨hp.trans_lt hθ.1, hθ.2.trans_le hp'⟩ _
  refine ⟨d', ⟨h1, h2, h3, h4, fun j hj => ⟨rfl, by rw [h5], h6 j hj⟩, h7, fun θ hθ hf => ?_⟩,
    { rect := h1, levelled := h2, embedded := h3, lt := T.lt, left := T.left, right := T.right
      height_pos := T.height_pos, level := h5.symm ▸ T.level, avoid := h5.symm ▸ T.avoid
      no_window := T.no_window, no_branch := T.no_branch, sign := T.sign
      normal := fun θ hθ => ?_ }, h5⟩
  · rw [FramedAt, h7 θ hθ]
    exact hf
  · by_cases hm : θ ∈ Ioo p p'
    · rw [h8 θ hm, T.normal θ hθ]
      simp [hDdef]
    · rw [h7 θ (not_mem_Icc_of_window T.length_lt hθ hin hm), T.normal θ hθ, he θ hm]

end IsTurnStretch

theorem step_affine {L : ℝ} (hL : 0 < L) (s x y θ : ℝ) :
    Framing.step (s + x * L) (s + y * L) θ = Framing.step x y ((θ - s) / L) := by
  rw [Framing.step, Framing.step]
  congr 1
  rw [show s + y * L - (s + x * L) = (y - x) * L by ring]
  rcases eq_or_ne (y - x) 0 with e | e
  · rw [e, zero_mul, div_zero, div_zero]
  · field_simp
    ring

theorem cos_sin_int_add (n : ℤ) (x : ℝ) :
    Real.cos (π * (n + x)) = Real.cos (n * π) * Real.cos (π * x) ∧
      Real.sin (π * (n + x)) = Real.cos (n * π) * Real.sin (π * x) := by
  rw [mul_add, mul_comm π (n : ℝ), Real.cos_add, Real.sin_add, Real.sin_int_mul_pi]
  constructor <;> ring

theorem cos_int_mul_pi_ne_zero (n : ℤ) : Real.cos (n * π) ≠ 0 := fun h0 => by
  have h1 := Real.sin_sq_add_cos_sq ((n : ℝ) * π)
  rw [h0, Real.sin_int_mul_pi] at h1
  norm_num at h1

/-- **A jog takes one half turn off a stretch**: the zone of the half turn inside the stretch is
chosen to suit the direction of the turn. -/
theorem IsTurnStretch.exists_step (hr : IsRoots g a) (hδ : IsWindow g a δ) {s L φ₀ : ℝ}
    {Φ : ℝ → ℝ} (T : IsTurnStretch g a δ d r k q e₀ e₁ σ h ψ) (hs₀ : e₀ ≤ s) (hs₁ : s + 3 * L ≤ e₁)
    (hL : 0 < L) (hΦ : IsShift g a δ k (r k) (d.c k) (d.ν k) q s L φ₀ Φ) {n e : ℤ}
    (he : e = 1 ∨ e = -1) {x y : ℝ}
    (hxy : σ * Real.cos (n * π) * e < 0 ∧ x = 21 / 20 ∧ y = 29 / 20 ∨
      0 ≤ σ * Real.cos (n * π) * e ∧ x = 31 / 20 ∧ y = 39 / 20)
    (hψ : ∀ θ ∈ Icc s (s + 3 * L),
      ψ θ = π * (n + e * Framing.step (s + x * L) (s + y * L) θ)) :
    ∃ w, IsJog g a δ d r k q s L h φ₀ σ w Φ ψ ∧
      IsFramingStep g a δ k (Icc s (s + 3 * L)) d r (jogData d r k q s L h w σ Φ)
        (jogRails d r k q s L w φ₀) := by
  have hI : Icc s (s + 3 * L) ⊆ Icc e₀ e₁ := Icc_subset_Icc hs₀ hs₁
  have hsite : IsJogSite (r k) (d.c k) q s L h :=
    ⟨T.rect.rail k T.lt, T.rect.data.smooth_c k, T.rect.data.periodic_c k, T.left.trans_le hs₀,
      hs₁.trans_lt T.right, hL, T.height_pos, fun θ hθ => T.level θ (hI hθ)⟩
  set c₀ := Real.cos (n * π) with hc₀
  have hc₀' : c₀ ≠ 0 := cos_int_mul_pi_ne_zero n
  have hx12 : 1 < x ∧ x < y ∧ y < 2 := by
    rcases hxy with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> norm_num
  -- the turn on the stretch
  set S := fun θ => Framing.step x y ((θ - s) / L) with hS
  have hcs : ∀ θ ∈ Icc s (s + 3 * L), Real.cos (ψ θ) = c₀ * Real.cos (π * S θ) ∧
      Real.sin (ψ θ) = c₀ * e * Real.sin (π * S θ) := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := cos_sin_int_add n (e * Framing.step (s + x * L) (s + y * L) θ)
    rw [hψ θ hθ, h1, h2, step_affine hL]
    rcases he with rfl | rfl <;>
      simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, mul_neg, Real.cos_neg, Real.sin_neg,
        mul_one] <;>
      exact ⟨rfl, rfl⟩
  obtain ⟨w, H, hiso⟩ := exists_jogged hr hδ T.rect T.levelled T.embedded T.lt hsite hΦ
    (fun j hj i θ hθ => T.avoid j hj i θ (hI hθ)) (fun θ hθ => T.no_window θ (hI hθ))
    (fun m hm => T.no_branch m (hI hm)) T.sign (fun θ hθ => T.normal θ (hI hθ))
    (fun θ hθ hu => by
      rw [(hcs θ hθ).1]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu
      rcases hu with hu | hu
      · simp [hS, step_eq_zero hx12.2.1 (hu.trans hx12.1.le), hc₀']
      · simp [hS, step_eq_one hx12.2.1 (hx12.2.2.le.trans hu), hc₀'])
    (ε := if σ * c₀ * e < 0 then c₀ else -c₀) (by split_ifs <;> simp [hc₀'])
    fun θ hθ hpos κ hκ heq => by
      have hθ' : θ ∈ Icc s (s + 3 * L) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      obtain ⟨hu1, hu2⟩ : (θ - s) / L ∈ Ioo (1 : ℝ) 2 :=
        (div_mem_Ioo_iff hL).1 ⟨by linarith [hθ.1], hθ.2⟩
      rw [(hcs θ hθ').1] at hpos
      rw [(hcs θ hθ').2] at heq
      have hsin : 0 ≤ Real.sin (π * S θ) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (step_mem _ _ _).1)
        (mul_le_of_le_one_right Real.pi_pos.le (step_mem _ _ _).2)
      have hc2 : 0 < c₀ * c₀ := mul_self_pos.2 hc₀'
      have hπu : ∀ v, π * ((θ - s) / L) = v → Real.cos (π * ((θ - s) / L)) = Real.cos v :=
        fun v hv => by rw [hv]
      rcases hxy with ⟨hneg, rfl, rfl⟩ | ⟨hnn, rfl, rfl⟩
      · rw [if_pos hneg, ← mul_assoc, mul_pos_iff_of_pos_left hc2] at hpos
        have hu : (θ - s) / L < 29 / 20 := not_le.1 fun hge => by
          simp only [hS] at hpos
          rw [step_eq_one (by norm_num) hge, mul_one, Real.cos_pi] at hpos
          norm_num at hpos
        have hcos : Real.cos (π * ((θ - s) / L)) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])
        nlinarith [mul_neg_of_pos_of_neg hκ hcos, mul_nonneg (neg_nonneg.2 hneg.le) hsin]
      · rw [if_neg hnn.not_gt, neg_mul, neg_pos, ← mul_assoc] at hpos
        have hu : 31 / 20 < (θ - s) / L := not_le.1 fun hle => by
          simp only [hS] at hpos
          rw [step_eq_zero (by norm_num) hle, mul_zero, Real.cos_zero, mul_one] at hpos
          linarith
        have hcos : 0 < Real.cos (π * ((θ - s) / L)) := by
          rw [← Real.cos_sub_two_pi]
          exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        nlinarith [mul_pos hκ hcos, mul_nonneg hnn hsin]
  refine ⟨w, H, H.isRectilinear, H.isLevelled, H.isEmbedded, hiso,
    fun j hj => ⟨jogRails_ne hj, jogData_c_ne hj, jogData_ν_ne hj⟩,
    fun θ hθ => (H.jogData_out fun m hm => hθ m (Ioo_subset_Icc_self hm)).2.2,
    fun θ _ hf => H.framedAt_of hf⟩

/-- After a jog the rest of the stretch is a stretch of the new rail. -/
theorem IsTurnStretch.jogged {s L φ₀ w : ℝ} {Φ : ℝ → ℝ}
    (T : IsTurnStretch g a δ d r k q e₀ e₁ σ h ψ)
    (H : IsJog g a δ d r k q s L h φ₀ σ w Φ ψ) {f₀ f₁ : ℝ} (h₀ : e₀ ≤ f₀) (hf : f₀ < f₁)
    (h₁ : f₁ ≤ e₁) (hout : f₁ < s ∨ s + 3 * L < f₀) {q' : ℤ}
    (hl : (jogRails d r k q s L w φ₀ k).τ (2 * q') < f₀)
    (hrt : f₁ < (jogRails d r k q s L w φ₀ k).τ (2 * q' + 1))
    (hψ : ∀ θ ∈ Icc f₀ f₁, ψ' θ = ψ θ) :
    IsTurnStretch g a δ (jogData d r k q s L h w σ Φ) (jogRails d r k q s L w φ₀) k q' f₀ f₁ σ h
      ψ' := by
  have hL := H.site.pos
  have hsub : Icc f₀ f₁ ⊆ Icc e₀ e₁ := Icc_subset_Icc h₀ h₁
  have hno : ∀ θ ∈ Icc f₀ f₁, ∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s (s + 3 * L) := fun θ hθ =>
    H.site.not_mem_of_vertI (Ioo_subset_Icc_self (T.mem_interval (hsub hθ))) fun hm => by
      rcases hout with ho | ho
      · linarith [hm.1, hθ.2]
      · linarith [hm.2, hθ.1]
  have hc : ∀ θ ∈ Icc f₀ f₁,
      (jogData d r k q s L h w σ Φ).c k θ 1 = d.c k θ 1 ∧
        (jogData d r k q s L h w σ Φ).c k θ 2 = d.c k θ 2 := fun θ hθ => by
    rw [(H.jogData_out (hno θ hθ)).1]
    simp
  refine ⟨H.isRectilinear, H.isLevelled, H.isEmbedded, H.lt, hl, hrt, T.height_pos,
    fun θ hθ => (hc θ hθ).2.trans (T.level θ (hsub hθ)), fun j hj i θ hθ => ?_,
    fun θ hθ => T.no_window θ (hsub hθ), fun n hn => T.no_branch n (hsub hn), ?_,
    fun θ hθ => ?_⟩
  · rw [(hc θ hθ).1]
    rcases eq_or_ne j k with rfl | hne
    swap
    · rw [jogRails_ne hne]
      exact T.avoid j hj i θ (hsub hθ)
    rw [jogRails_self]
    obtain ⟨n, ⟨-, -, e⟩ | ⟨i₀, -, -, -, -, e⟩⟩ := H.site.line_cases (w := w) (φ₀ := φ₀) i <;>
      rw [e]
    swap
    · exact T.avoid j hj i₀ θ (hsub hθ)
    intro he
    have hmem : s + 3 / 2 * L ∈ (r j).vertI q := H.site.mem_vertI ⟨by linarith, by linarith⟩
    have := (H.site.rail.strictMonoOn_vertI (H.differentiable j) q).injOn
      (Ioo_subset_Icc_self (T.mem_interval (hsub hθ))) hmem (by simp only [he])
    rcases hout with ho | ho
    · linarith [hθ.2]
    · linarith [hθ.1]
  · set θ := (f₀ + f₁) / 2 with hθdef
    have hθ : θ ∈ Ioo f₀ f₁ := ⟨by rw [hθdef]; linarith, by rw [hθdef]; linarith⟩
    have h1 := (H.isRailOf H.lt).deriv_vertical q' θ ⟨hl.trans hθ.1, hθ.2.trans hrt⟩
    rw [(H.jogData_out (hno θ (Ioo_subset_Icc_self hθ))).2.1] at h1
    simp only [PiLp.add_apply, vec_apply_one, add_zero] at h1
    have h2 := (T.rect.rail k T.lt).deriv_vertical q θ 
      (T.mem_interval (hsub (Ioo_subset_Icc_self hθ)))
    have h3 := T.sign
    rcases mul_pos_iff.1 h2 with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact mul_pos ((mul_pos_iff_of_pos_right p1).1 h3) ((mul_pos_iff_of_pos_right p2).1 h1)
    · refine mul_pos_of_neg_of_neg ?_ ?_ <;> by_contra hn <;> nlinarith [not_lt.1 hn]
  · rw [(H.jogData_out (hno θ hθ)).2.2, T.normal θ (hsub hθ), hψ θ hθ]

end Knot.SpineModel.Framing

end
