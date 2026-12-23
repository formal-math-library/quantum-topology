/-
Data with a jog.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.JogRail
import Canon.Lemmas.Knot.RectSurface.Framed.Separation

/-!
# Data with a jog

On the stretch of a jog the normal field turns by a half turn in the plane of the first and third
coordinates; the jog adds the second coordinate (`jogData`), and then the field crosses the lines
on the stretch (`IsJog.framedAt_stretch`).  The new data are rectilinear and levelled
(`IsJog.isRectilinear`, `IsJog.isLevelled`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ} {q : ℤ}
  {s L h φ₀ σ w : ℝ} {Φ ψ : ℝ → ℝ}

/-- The normal field of the circle `k` crosses the lines at `θ`. -/
def FramedAt (d : SpineData) (r : ℕ → Rail) (k : ℕ) (θ : ℝ) : Prop :=
  (∀ i, θ ∈ (r k).vertI i → d.ν k θ 0 ≠ 0) ∧ ∀ i, θ ∈ (r k).horI i → d.ν k θ 1 ≠ 0

theorem framedAt_add_int {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hr : (r k).IsRailOf c)
    (hν : Periodic (d.ν k) (2 * π)) {θ : ℝ} (hf : FramedAt d r k θ) (n : ℤ) :
    FramedAt d r k (θ + n * (2 * π)) := by
  have e : d.ν k (θ + n * (2 * π)) = d.ν k θ := by simpa using hν.int_mul n θ
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rw [e]
  · exact hf.1 (i + (-n : ℤ) * (r k).m) (by simpa using hr.vertI_shift hi (-n))
  · exact hf.2 (i + (-n : ℤ) * (r k).m) (by simpa using hr.horI_shift hi (-n))

theorem eq_of_dvd_range {m : ℕ} {q i j : ℤ} (hi : q ≤ i) (hi' : i < q + m) (hj : q ≤ j)
    (hj' : j < q + m) (hd : (m : ℤ) ∣ i - j) : i = j :=
  sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩))

theorem deriv_coord_eq_zero {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c)
    {i : Fin 3} {x x' θ K : ℝ} (hθ : θ ∈ Ioo x x') (he : ∀ y ∈ Ioo x x', c y i = K) :
    deriv c θ i = 0 := by
  have e : (fun y => c y i) =ᶠ[𝓝 θ] fun _ => K := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy using he y hy
  rw [← (Rail.hasDerivAt_coord (hc θ) i).deriv, e.deriv_eq, deriv_const]

/-- The addition to the normal field on the stretch of a jog. -/
def jogLift (σ s L x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec 0 (σ * plateau (1 / 4) (1 / 2) (5 / 2) (11 / 4) ((x - s) / L)) 0

/-- The data with a jog on the circle `k`. -/
def jogData (d : SpineData) (r : ℕ → Rail) (k : ℕ) (q : ℤ) (s L h w σ : ℝ) (Φ : ℝ → ℝ) :
    SpineData :=
  { d with
    c := Function.update d.c k (jogCurve (r k) (d.c k) q s L w h Φ)
    ν := Function.update d.ν k
      (fun θ => d.ν k θ + periodicPatch ((r k).τ (2 * q)) (jogLift σ s L) θ) }

/-- The rails with a jog on the circle `k`. -/
def jogRails (d : SpineData) (r : ℕ → Rail) (k : ℕ) (q : ℤ) (s L w φ₀ : ℝ) : ℕ → Rail :=
  Function.update r k (jogRail (r k) (d.c k) q s L w φ₀)

/-- A jog that may be made in the circle `k` of levelled rectilinear data, moving sideways by
`w`: the stretch avoids the horizontal lines, the windows and the branch points, and the normal
field turns there by the angle `ψ` in a way that suits the direction of the move. -/
structure IsJog (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : SpineData) (r : ℕ → Rail) (k : ℕ) (q : ℤ)
    (s L h φ₀ σ w : ℝ) (Φ ψ : ℝ → ℝ) : Prop where
  rect : IsRectilinear g a δ d r
  levelled : IsLevelled g a d r
  embedded : IsEmbedded g a d
  lt : k < 2 * g
  window_pos : 0 ≤ δ
  site : IsJogSite (r k) (d.c k) q s L h
  shift : IsShift g a δ k (r k) (d.c k) (d.ν k) q s L φ₀ Φ
  moved : IsJogShift (r k) (d.c k) q s L w φ₀ Φ
  move_ne : w ≠ 0
  small : ∀ j < 2 * g, ∀ l < 2 * g, ∀ i i', |(r j).X i - (r l).X i'| ≤ 2 * |w| →
    (r j).X i = (r l).X i'
  avoid : ∀ j < 2 * g, ∀ i, ∀ θ ∈ Icc s (s + 3 * L), d.c k θ 1 ≠ (r j).Y i
  no_window : ∀ θ ∈ Icc s (s + 3 * L), ¬ InWindow g a δ k θ
  no_branch : ∀ n : ℤ, (n : ℝ) * π ∉ Icc s (s + 3 * L)
  sign : 0 < σ * ((r k).Y q - (r k).Y (q - 1))
  normal : ∀ θ ∈ Icc s (s + 3 * L), d.ν k θ = vec (Real.cos (ψ θ)) 0 (-(σ * Real.sin (ψ θ)))
  cos_ne : ∀ θ ∈ Icc s (s + 3 * L), (θ - s) / L ∉ Ioo (1 : ℝ) 2 → Real.cos (ψ θ) ≠ 0
  turn : ∀ θ ∈ Ioo (s + L) (s + 2 * L), 0 < w * Real.cos (ψ θ) → ∀ κ > 0,
    -(σ * Real.sin (ψ θ)) ≠ κ * Real.cos (π * ((θ - s) / L))

theorem jogData_c_self : (jogData d r k q s L h w σ Φ).c k = jogCurve (r k) (d.c k) q s L w h Φ :=
  Function.update_self ..

theorem jogData_c_ne {j : ℕ} (hj : j ≠ k) : (jogData d r k q s L h w σ Φ).c j = d.c j :=
  Function.update_of_ne hj ..

theorem jogData_ν_self : (jogData d r k q s L h w σ Φ).ν k =
    fun θ => d.ν k θ + periodicPatch ((r k).τ (2 * q)) (jogLift σ s L) θ :=
  Function.update_self ..

theorem jogData_ν_ne {j : ℕ} (hj : j ≠ k) : (jogData d r k q s L h w σ Φ).ν j = d.ν j :=
  Function.update_of_ne hj ..

theorem jogRails_self :
    jogRails d r k q s L w φ₀ k = jogRail (r k) (d.c k) q s L w φ₀ :=
  Function.update_self ..

theorem jogRails_ne {j : ℕ} (hj : j ≠ k) : jogRails d r k q s L w φ₀ j = r j :=
  Function.update_of_ne hj ..

namespace IsJog

variable (H : IsJog g a δ d r k q s L h φ₀ σ w Φ ψ)
include H

theorem sigma_ne : σ ≠ 0 := fun h0 => by
  have := H.sign
  simp [h0] at this

theorem differentiable (j : ℕ) : Differentiable ℝ (d.c j) :=
  (H.rect.data.smooth_c j).differentiable (by simp)

theorem rail' : (jogRail (r k) (d.c k) q s L w φ₀).IsRailOf
    (jogCurve (r k) (d.c k) q s L w h Φ) :=
  IsJogShift.isRailOf H.site H.moved H.move_ne

theorem isRailOf {j : ℕ} (hj : j < 2 * g) :
    (jogRails d r k q s L w φ₀ j).IsRailOf ((jogData d r k q s L h w σ Φ).c j) := by
  rcases eq_or_ne j k with rfl | hne
  · rw [jogRails_self, jogData_c_self]
    exact H.rail'
  · rw [jogRails_ne hne, jogData_c_ne hne]
    exact H.rect.rail j hj

theorem mem_Ioo_vertI {θ : ℝ} (hθ : θ ∈ Icc s (s + 3 * L)) :
    θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) :=
  ⟨H.site.left.trans_le hθ.1, hθ.2.trans_lt H.site.right⟩

/-- A translate of a time of the stretch in the same interval is the time itself. -/
theorem shift_eq_zero {θ : ℝ} (hθ : θ ∈ Icc s (s + 3 * L)) {n : ℤ}
    (hn : θ + n * (2 * π) ∈ (r k).vertI q) : n = 0 := by
  have h0 := H.site.left
  have h1 := H.site.right
  have h2 := H.site.right_lt
  rcases lt_trichotomy n 0 with h' | rfl | h'
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [hn.1, hθ.2, Real.two_pi_pos]
  · rfl
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h'
    nlinarith [hn.2, hθ.1, Real.two_pi_pos]

/-- The horizontal intervals do not meet the stretch. -/
theorem not_mem_of_horI {i : ℤ} {θ : ℝ} (hθ : θ ∈ (r k).horI i) (n : ℤ) :
    θ + n * (2 * π) ∉ Icc s (s + 3 * L) := fun hn => by
  have h1 := (H.site.rail).horI_shift hθ n
  have h2 := H.mem_Ioo_vertI hn
  have h3 := H.site.rail.strictMono.lt_iff_lt.1 (h1.1.trans_lt h2.2)
  have h4 := H.site.rail.strictMono.lt_iff_lt.1 (h2.1.trans_le h1.2)
  omega

/-- The other vertical intervals do not meet the stretch. -/
theorem not_mem_of_vertI {i : ℤ} (h0 : q < i) (h1 : i < q + (r k).m) {θ : ℝ}
    (hθ : θ ∈ (r k).vertI i) (n : ℤ) : θ + n * (2 * π) ∉ Icc s (s + 3 * L) := fun hn => by
  have h3 := H.site.rail.vertI_shift hθ n
  have h2 := H.mem_Ioo_vertI hn
  have h4 := H.site.rail.strictMono.lt_iff_lt.1 (h3.1.trans_lt h2.2)
  have h5 := H.site.rail.strictMono.lt_iff_lt.1 (h2.1.trans_le h3.2)
  have e : (i - q) = -n * ((r k).m : ℤ) := by
    have : q = i + n * ((r k).m : ℤ) := by omega
    linarith
  have := Int.eq_zero_of_abs_lt_dvd ⟨-n, by rw [e]; ring⟩
    (show |i - q| < ((r k).m : ℤ) by rw [abs_lt]; omega)
  omega

omit H in
theorem jogCurve_fst (θ : ℝ) :
    jogCurve (r k) (d.c k) q s L w h Φ θ 0 = d.c k θ 0 + w * Φ θ := by
  simp [jogCurve, shiftCurve, periodicPatch, jogShift]

theorem jogData_out {θ : ℝ} (hθ : ∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s (s + 3 * L)) :
    (jogData d r k q s L h w σ Φ).c k θ = d.c k θ + vec (w * Φ θ) 0 0 ∧
      deriv ((jogData d r k q s L h w σ Φ).c k) θ =
        deriv (d.c k) θ + vec (w * deriv Φ θ) 0 0 ∧
      (jogData d r k q s L h w σ Φ).ν k θ = d.ν k θ := by
  obtain ⟨e1, e2⟩ := H.site.jogCurve_out (Φ := Φ) (w := w) hθ
  rw [jogData_c_self, jogData_ν_self]
  refine ⟨e1, e2.trans (deriv_shiftCurve (H.differentiable k)
    (H.moved.smooth.differentiable (by simp)) w θ), ?_⟩
  show d.ν k θ + _ = _
  rw [periodicPatch_eq_zero (s' := s) (e := s + 3 * L) (fun x hx => ?_) hθ, add_zero]
  have hL := H.site.pos
  rw [jogLift, plateau_eq_zero (by norm_num) (by norm_num), mul_zero]
  · exact ext_coord rfl rfl rfl
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx | hx
    · exact Or.inl ((div_le_iff₀ hL).2 (by linarith))
    · exact Or.inr ((le_div_iff₀ hL).2 (by linarith))

theorem jogData_in {θ : ℝ} (hθ : θ ∈ Icc s (s + 3 * L)) :
    (jogData d r k q s L h w σ Φ).ν k θ = vec (Real.cos (ψ θ))
      (σ * plateau (1 / 4) (1 / 2) (5 / 2) (11 / 4) ((θ - s) / L))
      (-(σ * Real.sin (ψ θ))) := by
  rw [jogData_ν_self]
  show d.ν k θ + _ = _
  rw [periodicPatch_eq ⟨(H.site.mem_vertI hθ).1,
    (H.site.mem_vertI hθ).2.trans_lt H.site.right_lt⟩, H.normal θ hθ, jogLift]
  refine ext_coord ?_ ?_ ?_ <;> simp

/-- In the windows nothing changes. -/
theorem jogData_window {θ : ℝ} (hθ : InWindow g a δ k θ) :
    (jogData d r k q s L h w σ Φ).c k θ = d.c k θ ∧
      deriv ((jogData d r k q s L h w σ Φ).c k) θ = deriv (d.c k) θ ∧
      (jogData d r k q s L h w σ Φ).ν k θ = d.ν k θ := by
  obtain ⟨e1, e2, e3⟩ := H.jogData_out fun n hn =>
    H.no_window _ (Ioo_subset_Icc_self hn) ((inWindow_add_int θ n).2 hθ)
  obtain ⟨p1, p2⟩ := H.shift.window θ hθ
  refine ⟨?_, ?_, e3⟩
  · rw [e1, p1]
    refine ext_coord ?_ ?_ ?_ <;> simp
  · rw [e2, p2]
    refine ext_coord ?_ ?_ ?_ <;> simp

theorem isData : IsData g a δ (jogData d r k q s L h w σ Φ) where
  smooth_c j := by
    rcases eq_or_ne j k with rfl | hne
    · rw [jogData_c_self]
      exact H.site.contDiff_jogCurve H.moved.smooth w
    · rw [jogData_c_ne hne]
      exact H.rect.data.smooth_c j
  smooth_ν j := by
    rcases eq_or_ne j k with rfl | hne
    · rw [jogData_ν_self]
      have hL := H.site.pos
      have hG : ContDiff ℝ ∞ (jogLift σ s L) :=
        contDiff_vec contDiff_const (contDiff_const.mul ((contDiff_plateau _ _ _ _).comp
          ((contDiff_id.sub contDiff_const).div_const L))) contDiff_const
      have h1 := contDiff_periodicPatch_of (s := (r j).τ (2 * q)) (s' := s) (e' := s + 3 * L)
        H.site.left (H.site.right.trans H.site.right_lt) hG fun x hx => by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
          rw [jogLift, plateau_eq_zero (by norm_num) (by norm_num), mul_zero]
          · exact ext_coord rfl rfl rfl
          rcases hx with hx | hx
          · exact Or.inl ((div_le_iff₀ hL).2 (by linarith))
          · exact Or.inr ((le_div_iff₀ hL).2 (by linarith))
      exact (H.rect.data.smooth_ν j).add h1
    · rw [jogData_ν_ne hne]
      exact H.rect.data.smooth_ν j
  periodic_c j := by
    rcases eq_or_ne j k with rfl | hne
    · rw [jogData_c_self]
      exact H.site.periodic_jogCurve H.moved.periodic w
    · rw [jogData_c_ne hne]
      exact H.rect.data.periodic_c j
  periodic_ν j := by
    rcases eq_or_ne j k with rfl | hne
    · rw [jogData_ν_self]
      intro θ
      simp only [H.rect.data.periodic_ν j θ, periodic_periodicPatch _ _ θ]
    · rw [jogData_ν_ne hne]
      exact H.rect.data.periodic_ν j
  compat_fst j hj θ hθ := by
    obtain ⟨c1, c2⟩ := H.rect.data.compat_fst j hj θ hθ
    rcases eq_or_ne j k with rfl | hne
    · obtain ⟨e1, e2, e3⟩ := H.jogData_window (θ := θ) (Or.inl ⟨hj, hθ⟩)
      rw [e1, e2, e3]
      exact ⟨c1, c2⟩
    · rw [jogData_c_ne hne, jogData_ν_ne hne]
      exact ⟨c1, c2⟩
  compat_snd j hj θ hθ := by
    obtain ⟨c1, c2⟩ := H.rect.data.compat_snd j hj θ hθ
    rcases eq_or_ne (j + 1) k with rfl | hne
    · obtain ⟨e1, e2, e3⟩ := H.jogData_window (θ := θ) (Or.inr ⟨j, rfl, hj, hθ⟩)
      rw [e1, e2, e3]
      exact ⟨c1, c2⟩
    · rw [jogData_c_ne hne, jogData_ν_ne hne]
      exact ⟨c1, c2⟩

theorem phi_bound : |φ₀| ≤ 1 ∧ |φ₀ + 1| ≤ 1 := by
  have hle := H.site.rail.strictMono.monotone (show 2 * q ≤ 2 * q + 1 by omega)
  have hL := H.site.pos
  refine ⟨?_, ?_⟩
  · have := H.shift.bound ((r k).τ (2 * q))
    rwa [H.moved.stretch _ (left_mem_Icc.2 hle), step_eq_zero (by norm_num)
      ((div_le_iff₀ hL).2 (by linarith [H.site.left])), add_zero] at this
  · have := H.shift.bound ((r k).τ (2 * q + 1))
    rwa [H.moved.stretch _ (right_mem_Icc.2 hle), step_eq_one (by norm_num)
      ((le_div_iff₀ hL).2 (by linarith [H.site.right]))] at this

/-- The new lines come from old ones, moved by at most `|w|`. -/
theorem exists_line {j : ℕ} (i : ℤ) : ∃ i₀ : ℤ, ∃ e, |e| ≤ 1 ∧
    (jogRails d r k q s L w φ₀ j).X i = (r j).X i₀ + w * e := by
  rcases eq_or_ne j k with rfl | hne
  · rw [jogRails_self]
    obtain ⟨n, ⟨-, e, -⟩ | ⟨i₀, -, -, -, e, -⟩⟩ := H.site.line_cases (w := w) (φ₀ := φ₀) i
    · exact ⟨q, φ₀, H.phi_bound.1, e⟩
    · refine ⟨i₀, _, ?_, e⟩
      split_ifs
      · exact H.phi_bound.2
      · norm_num
  · exact ⟨i, 0, by norm_num, by rw [jogRails_ne hne, mul_zero, add_zero]⟩

theorem inj_X {j l : ℕ} (hj : j < 2 * g) (hl : l < 2 * g) (i i' : ℤ)
    (he : (jogRails d r k q s L w φ₀ j).X i = (jogRails d r k q s L w φ₀ l).X i') :
    j = l ∧ ((jogRails d r k q s L w φ₀ j).m : ℤ) ∣ i - i' := by
  have hclose : ∀ x y e e' : ℝ, |e| ≤ 1 → |e'| ≤ 1 → x + w * e = y + w * e' →
      |x - y| ≤ 2 * |w| := fun x y e e' h1 h2 h3 => by
    rw [show x - y = w * (e' - e) by linarith, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg w)
  obtain ⟨i₀, e, he1, e1⟩ := H.exists_line (j := j) i
  obtain ⟨i₁, e', he2, e2⟩ := H.exists_line (j := l) i'
  obtain ⟨rfl, -⟩ := H.rect.inj_X j hj l hl i₀ i₁
    (H.small j hj l hl i₀ i₁ (hclose _ _ _ _ he1 he2 (by rw [← e1, ← e2, he])))
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne j k with rfl | hne
  swap
  · rw [jogRails_ne hne] at he ⊢
    exact (H.rect.inj_X j hj j hj i i' he).2
  rw [jogRails_self] at he ⊢
  obtain ⟨b1, b2⟩ := H.phi_bound
  have b3 : ∀ i₀ : ℤ, |if i₀ = q then φ₀ + 1 else (0 : ℝ)| ≤ 1 := fun i₀ => by
    split_ifs
    exacts [b2, by norm_num]
  have heq : ∀ x y : ℤ, q ≤ x → x < q + (r j).m → q ≤ y → y < q + (r j).m → ∀ e e' : ℝ,
      |e| ≤ 1 → |e'| ≤ 1 → (r j).X x + w * e = (r j).X y + w * e' → x = y ∧ e = e' := by
    intro x y x0 x1 y0 y1 e e' h1 h2 h3
    have h4 := H.small j hj j hj x y (hclose _ _ _ _ h1 h2 h3)
    refine ⟨eq_of_dvd_range x0 x1 y0 y1 (H.rect.inj_X j hj j hj x y h4).2, ?_⟩
    rw [h4, add_right_inj] at h3
    exact mul_left_cancel₀ H.move_ne h3
  have hm : q < q + ((r j).m : ℤ) := by have := H.site.rail.pos; omega
  show ((((r j).m + 1 : ℕ)) : ℤ) ∣ i - i'
  obtain ⟨n, ⟨pi, ei, -⟩ | ⟨x, x0, x1, pi, ei, -⟩⟩ := H.site.line_cases (w := w) (φ₀ := φ₀) i <;>
    obtain ⟨n', ⟨pi', ei', -⟩ | ⟨y, y0, y1, pi', ei', -⟩⟩ :=
      H.site.line_cases (w := w) (φ₀ := φ₀) i' <;>
    rw [ei, ei'] at he
  · exact ⟨n - n', by rw [pi, pi']; ring⟩
  · obtain ⟨rfl, hφ⟩ := heq q y le_rfl hm y0 y1 _ _ b1 (b3 y) he
    simp at hφ
  · obtain ⟨rfl, hφ⟩ := heq x q x0 x1 le_rfl hm _ _ (b3 x) b1 he
    simp at hφ
  · obtain ⟨rfl, -⟩ := heq x y x0 x1 y0 y1 _ _ (b3 x) (b3 y) he
    exact ⟨n - n', by rw [pi, pi']; ring⟩

theorem inj_Y {j l : ℕ} (hj : j < 2 * g) (hl : l < 2 * g) (i i' : ℤ)
    (he : (jogRails d r k q s L w φ₀ j).Y i = (jogRails d r k q s L w φ₀ l).Y i') :
    j = l ∧ ((jogRails d r k q s L w φ₀ j).m : ℤ) ∣ i - i' := by
  have hL := H.site.pos
  have hy : ∀ l < 2 * g, ∀ i, d.c k (s + 3 / 2 * L) 1 ≠ (r l).Y i := fun l hl i =>
    H.avoid l hl i _ ⟨by linarith, by linarith⟩
  rcases eq_or_ne j k with rfl | hne <;> rcases eq_or_ne l j with rfl | hne'
  · rw [jogRails_self] at he ⊢
    refine ⟨rfl, ?_⟩
    show ((((r l).m + 1 : ℕ)) : ℤ) ∣ i - i'
    obtain ⟨n, ⟨pi, -, ei⟩ | ⟨x, x0, x1, pi, -, ei⟩⟩ :=
      H.site.line_cases (w := w) (φ₀ := φ₀) i <;>
      obtain ⟨n', ⟨pi', -, ei'⟩ | ⟨y, y0, y1, pi', -, ei'⟩⟩ :=
        H.site.line_cases (w := w) (φ₀ := φ₀) i' <;>
      rw [ei, ei'] at he
    · exact ⟨n - n', by rw [pi, pi']; ring⟩
    · exact absurd he (hy l hl y)
    · exact absurd he.symm (hy l hl x)
    · obtain rfl := eq_of_dvd_range x0 x1 y0 y1 (H.rect.inj_Y l hl l hl x y he).2
      exact ⟨n - n', by rw [pi, pi']; ring⟩
  · rw [jogRails_self, jogRails_ne hne'] at he
    obtain ⟨n, ⟨-, -, ei⟩ | ⟨x, -, -, -, -, ei⟩⟩ := H.site.line_cases (w := w) (φ₀ := φ₀) i <;>
      rw [ei] at he
    · exact absurd he (hy l hl i')
    · exact absurd (H.rect.inj_Y j hj l hl x i' he).1.symm hne'
  · rw [jogRails_ne hne] at he ⊢
    exact H.rect.inj_Y l hl l hl i i' he
  · rw [jogRails_ne hne] at he ⊢
    rcases eq_or_ne l k with rfl | hlk
    · rw [jogRails_self] at he
      obtain ⟨n, ⟨-, -, ei⟩ | ⟨x, -, -, -, -, ei⟩⟩ :=
        H.site.line_cases (w := w) (φ₀ := φ₀) i' <;> rw [ei] at he
      · exact absurd he.symm (hy j hj i)
      · exact absurd (H.rect.inj_Y j hj l hl i x he).1 hne
    · rw [jogRails_ne hlk] at he
      exact H.rect.inj_Y j hj l hl i i' he

/-- The new data are levelled. -/
theorem isLevelled : IsLevelled g a (jogData d r k q s L h w σ Φ) (jogRails d r k q s L w φ₀) := by
  have hL := H.site.pos
  have hh := H.site.height_pos
  have hper : ∀ (θ : ℝ) (n : ℤ),
      (jogData d r k q s L h w σ Φ).c k (θ + n * (2 * π)) =
        (jogData d r k q s L h w σ Φ).c k θ := fun θ n => by
    simpa using (H.isData.periodic_c k).int_mul n θ
  have hin : ∀ θ ∈ Icc s (s + 3 * L),
      (jogData d r k q s L h w σ Φ).c k θ 2 = h * height ((θ - s) / L) := fun θ hθ => by
    rw [jogData_c_self, IsJogShift.jogCurve_eq H.site H.moved hθ, vec_apply_two]
  have hold : ∀ θ : ℝ, (∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s (s + 3 * L)) →
      (jogData d r k q s L h w σ Φ).c k θ 2 = d.c k θ 2 := fun θ hθ => by
    rw [(H.jogData_out hθ).1]
    simp
  refine ⟨fun j hj i => ?_, fun j hj i θ hθ => ?_, fun j hj i θ hθ => ?_, H.levelled.axis⟩
  · rcases eq_or_ne j k with rfl | hne
    swap
    · rw [jogRails_ne hne, jogData_c_ne hne]
      exact H.levelled.joint j hj i
    rw [jogRails_self]
    obtain ⟨n, e | e | ⟨i₀, e⟩⟩ := H.site.joint_cases H.rail' i <;> rw [← hper _ n, e]
    · rw [hin _ ⟨by linarith, by linarith⟩, show (s + L - s) / L = 1 by field_simp; ring,
        height_one, mul_zero]
    · rw [hin _ ⟨by linarith, by linarith⟩, show (s + 2 * L - s) / L = 2 by field_simp; ring,
        height_two, mul_zero]
    · rw [hold _ fun n hn => ?_]
      · exact H.levelled.joint j hj i₀
      rcases Int.even_or_odd i₀ with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · refine H.not_mem_of_horI (i := p - 1) ?_ n (Ioo_subset_Icc_self hn)
        rw [Rail.horI, show 2 * (p - 1) + 2 = p + p by ring]
        exact right_mem_Icc.2 ((H.rect.rail j hj).strictMono.monotone (by omega))
      · refine H.not_mem_of_horI (i := p) ?_ n (Ioo_subset_Icc_self hn)
        exact left_mem_Icc.2 ((H.rect.rail j hj).strictMono.monotone (by omega))
  · rcases eq_or_ne j k with rfl | hne
    swap
    · rw [jogRails_ne hne] at hθ
      rw [jogData_c_ne hne]
      exact H.levelled.vertical j hj i θ hθ
    rw [jogRails_self] at hθ
    suffices ∀ x : ℝ, loop g a j x = loop g a j θ →
        ((x ∈ Ioo s (s + 3 * L) ∧ (x - s) / L ∉ Icc (1 : ℝ) 2) ∨
          (∀ n : ℤ, x + n * (2 * π) ∉ Ioo s (s + 3 * L)) ∧
            ∃ i₀, x ∈ Ioo ((r j).τ (2 * i₀)) ((r j).τ (2 * i₀ + 1))) →
        0 < (jogData d r j q s L h w σ Φ).c j x 2 ∨
          (jogData d r j q s L h w σ Φ).c j x 2 = 0 ∧
            ∃ l, l + 1 = j ∧ loop g a j θ = loop g a l π by
      obtain ⟨n, hn⟩ := H.site.vertI_cases H.rail' i
      rw [← hper θ n]
      refine this _ (loop_add_int g a j θ n) ?_
      rcases hn with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i₀, h0, h1, e1, e2⟩
      · by_cases hm : θ + n * (2 * π) ∈ Ioo s (s + 3 * L)
        · refine Or.inl ⟨hm, fun hu => ?_⟩
          linarith [((div_mem_Icc_iff hL).2 hu).1, hθ.2]
        · refine Or.inr ⟨H.site.not_mem_of_vertI ?_ hm, q, ?_, ?_⟩
          · constructor <;> linarith [hθ.1, hθ.2, H.site.right]
          all_goals linarith [hθ.1, hθ.2, H.site.right]
      · by_cases hm : θ + n * (2 * π) ∈ Ioo s (s + 3 * L)
        · refine Or.inl ⟨hm, fun hu => ?_⟩
          linarith [((div_mem_Icc_iff hL).2 hu).2, hθ.1]
        · refine Or.inr ⟨H.site.not_mem_of_vertI ?_ hm, q, ?_, ?_⟩
          · constructor <;> linarith [hθ.1, hθ.2, H.site.left]
          all_goals linarith [hθ.1, hθ.2, H.site.left]
      · refine Or.inr ⟨fun m hm => H.not_mem_of_vertI h0 h1 ?_ m (Ioo_subset_Icc_self hm),
          i₀, ?_, ?_⟩
        · constructor <;> linarith [hθ.1, hθ.2]
        all_goals linarith [hθ.1, hθ.2]
    intro x hx h'
    rcases h' with ⟨hm, hu⟩ | ⟨hm, i₀, hi₀⟩
    · refine Or.inl ?_
      rw [hin x (Ioo_subset_Icc_self hm)]
      refine mul_pos hh (height_pos ?_)
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      exact hu
    · rw [hold x hm, ← hx]
      exact H.levelled.vertical j hj i₀ x hi₀
  · rcases eq_or_ne j k with rfl | hne
    swap
    · rw [jogRails_ne hne] at hθ
      rw [jogData_c_ne hne]
      exact H.levelled.horizontal j hj i θ hθ
    rw [jogRails_self] at hθ
    obtain ⟨n, ⟨e1, e2⟩ | ⟨i₀, -, -, e1, e2⟩⟩ := H.site.horI_cases H.rail' i <;>
      rw [← hper θ n, ← loop_add_int g a j θ n]
    · have hm : θ + n * (2 * π) ∈ Ioo (s + 1 * L) (s + 2 * L) := by
        constructor <;> linarith [hθ.1, hθ.2]
      refine Or.inl ?_
      rw [hin _ ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      exact mul_neg_of_pos_of_neg hh (height_neg ((div_mem_Ioo_iff hL).1 hm))
    · have hm : θ + n * (2 * π) ∈ Ioo ((r j).τ (2 * i₀ + 1)) ((r j).τ (2 * i₀ + 2)) := by
        constructor <;> linarith [hθ.1, hθ.2]
      rw [hold _ fun m hm' =>
        H.not_mem_of_horI (Ioo_subset_Icc_self hm) m (Ioo_subset_Icc_self hm')]
      exact H.levelled.horizontal j hj i₀ _ hm

theorem jogData_vertex {j : ℕ} (hj : j < 2 * g) {θ : ℝ} (hθ : IsVertexTime g a j θ) :
    (jogData d r k q s L h w σ Φ).c j θ = d.c j θ := by
  rcases eq_or_ne j k with rfl | hne
  · exact (H.jogData_window (hθ.inWindow hj H.window_pos)).1
  · rw [jogData_c_ne hne]

/-- **The new data are rectilinear.** -/
theorem isRectilinear :
    IsRectilinear g a δ (jogData d r k q s L h w σ Φ) (jogRails d r k q s L w φ₀) where
  data := H.isData
  rail _ := H.isRailOf
  inj_X _ hj _ hl := H.inj_X hj hl
  inj_Y _ hj _ hl := H.inj_Y hj hl
  window_fst j hj θ hθ := by
    obtain ⟨i, hi⟩ := H.rect.window_fst j hj θ hθ
    rcases eq_or_ne j k with rfl | hne
    · rw [jogRails_self]
      exact H.site.exists_horI_of_old H.rail' hi
    · rw [jogRails_ne hne]
      exact ⟨i, hi⟩
  window_snd j hj θ hθ := by
    obtain ⟨i, hi⟩ := H.rect.window_snd j hj θ hθ
    rcases eq_or_ne (j + 1) k with rfl | hne
    · rw [jogRails_self]
      exact H.site.exists_vertI_of_old H.rail' hi fun n hn =>
        H.no_window _ hn ((inWindow_add_int θ n).2 (Or.inr ⟨j, rfl, hj, hθ⟩))
    · rw [jogRails_ne hne]
      exact ⟨i, hi⟩
  joint_ne j hj i m := by
    rcases eq_or_ne j k with rfl | hne
    swap
    · rw [jogRails_ne hne]
      exact H.rect.joint_ne j hj i m
    rw [jogRails_self]
    intro hm
    have hL := H.site.pos
    obtain ⟨n, e | e | ⟨i₀, e⟩⟩ := H.site.joint_cases H.rail' i <;>
      rw [hm, show (m : ℝ) * π + n * (2 * π) = ((m + 2 * n : ℤ) : ℝ) * π by push_cast; ring] at e
    · exact H.no_branch (m + 2 * n) ⟨by linarith, by linarith⟩
    · exact H.no_branch (m + 2 * n) ⟨by linarith, by linarith⟩
    · exact H.rect.joint_ne j hj i₀ _ e.symm
  axis_A := H.rect.axis_A
  axis_B := H.rect.axis_B
  axis_D := H.rect.axis_D
  crossing j hj l hl i i' θ hθ φ hφ e0 e1 := by
    by_cases e2 : (jogData d r k q s L h w σ Φ).c j θ 2 = (jogData d r k q s L h w σ Φ).c l φ 2
    swap
    · exact Or.inr e2
    have hlev := H.isLevelled
    refine Or.inl (loop_eq_of_levels (c := (jogData d r k q s L h w σ Φ).c) (η := 0)
      (r := jogRails d r k q s L w φ₀) (fun j hj => H.isRailOf hj)
      (fun j hj l hl i i' h0 => H.inj_X hj hl i i'
        (sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using h0))))
      (fun j hj l hl i i' => H.inj_Y hj hl i i')
      H.isData.periodic_c (fun j hj i θ hθ => by simp [(H.isRailOf hj).vertical i θ hθ])
      (fun j hj i => (H.isRailOf hj).strictMonoOn_vertI
        ((H.isData.smooth_c j).differentiable (by simp)) i)
      (fun j hj i => (H.isRailOf hj).horizontal i)
      (fun j hj i => (H.isRailOf hj).strictMonoOn_horI
        ((H.isData.smooth_c j).differentiable (by simp)) i)
      (fun j hj i θ hθ => Or.inr ?_) (fun j hj i θ hθ => ?_)
      (fun j hj l hl θ φ hθ hφ he => ?_) hj hl (ext_coord e0 e1 e2))
    · rcases hlev.vertical j hj i θ hθ with hp | ⟨h0, hv⟩
      exacts [⟨hp.le, fun h0 => absurd h0 hp.ne'⟩, ⟨h0.ge, fun _ => Or.inr hv⟩]
    · rcases hlev.horizontal j hj i θ hθ with hp | ⟨h0, hv⟩
      exacts [⟨hp.le, fun h0 => absurd h0 hp.ne⟩, ⟨h0.le, fun _ => Or.inl hv⟩]
    · rw [H.jogData_vertex hj hθ, H.jogData_vertex hl hφ] at he
      exact H.embedded.inj j hj l hl θ φ he

/-- On the stretch the new normal field crosses the lines. -/
theorem framedAt_stretch {θ : ℝ} (hθ : θ ∈ Icc s (s + 3 * L)) :
    FramedAt (jogData d r k q s L h w σ Φ) (jogRails d r k q s L w φ₀) k θ := by
  have hL := H.site.pos
  rw [FramedAt, jogRails_self, H.jogData_in hθ]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [vec_apply_zero]
    refine H.cos_ne θ hθ fun hu => ?_
    obtain ⟨hu1, hu2⟩ := (div_mem_Ioo_iff hL).2 hu
    have hle := H.site.rail.strictMono.monotone (show 2 * q ≤ 2 * q + 1 by omega)
    obtain ⟨n, ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i₀, h0, h1, e1, e2⟩⟩ := H.site.vertI_cases H.rail' i
    · obtain rfl := H.shift_eq_zero hθ (n := n)
        ⟨by linarith [hi.1], by linarith [hi.2, H.site.right]⟩
      simp only [Int.cast_zero, zero_mul, add_zero] at e1 e2
      linarith [hi.2]
    · obtain rfl := H.shift_eq_zero hθ (n := n)
        ⟨by linarith [hi.1, H.site.left], by linarith [hi.2]⟩
      simp only [Int.cast_zero, zero_mul, add_zero] at e1 e2
      linarith [hi.1]
    · exact H.not_mem_of_vertI h0 h1 (θ := θ + n * (2 * π))
        ⟨by linarith [hi.1], by linarith [hi.2]⟩ (-n) (by simpa using hθ)
  · rw [vec_apply_one]
    refine mul_ne_zero H.sigma_ne ?_
    obtain ⟨n, ⟨e1, e2⟩ | ⟨i₀, h0, h1, e1, e2⟩⟩ := H.site.horI_cases H.rail' i
    · obtain rfl := H.shift_eq_zero hθ (n := n)
        ⟨by linarith [hi.1, H.site.left], by linarith [hi.2, H.site.right]⟩
      simp only [Int.cast_zero, zero_mul, add_zero] at e1 e2
      rw [plateau_eq_one (by norm_num) (by norm_num) ((le_div_iff₀ hL).2 (by linarith [hi.1]))
        ((div_le_iff₀ hL).2 (by linarith [hi.2]))]
      exact one_ne_zero
    · exact absurd (show θ + n * (2 * π) + (-n : ℤ) * (2 * π) ∈ Icc s (s + 3 * L) by simpa using hθ)
        (H.not_mem_of_horI (i := i₀) ⟨by linarith [hi.1], by linarith [hi.2]⟩ (-n))

/-- Where the normal field crossed the lines it still does. -/
theorem framedAt_of {θ : ℝ} (hf : FramedAt d r k θ) :
    FramedAt (jogData d r k q s L h w σ Φ) (jogRails d r k q s L w φ₀) k θ := by
  have hν := H.isData.periodic_ν k
  by_cases hm : ∃ n : ℤ, θ + n * (2 * π) ∈ Icc s (s + 3 * L)
  · obtain ⟨n, hn⟩ := hm
    have := framedAt_add_int (H.isRailOf H.lt) hν (H.framedAt_stretch hn) (-n)
    simpa using this
  have hm' : ∀ n : ℤ, θ + n * (2 * π) ∉ Icc s (s + 3 * L) := not_exists.1 hm
  obtain ⟨-, -, e⟩ := H.jogData_out fun n hn => hm' n (Ioo_subset_Icc_self hn)
  have hf' := framedAt_add_int H.site.rail (H.rect.data.periodic_ν k) hf
  have eν : ∀ n : ℤ, d.ν k (θ + n * (2 * π)) = d.ν k θ := fun n => by
    simpa using (H.rect.data.periodic_ν k).int_mul n θ
  rw [FramedAt, jogRails_self, e]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨n, hn⟩ := H.site.vertI_cases H.rail' i
    rw [← eν n]
    rcases hn with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i₀, h0, h1, e1, e2⟩
    · exact (hf' n).1 q ⟨by linarith [hi.1], by linarith [hi.2, H.site.right, H.site.pos]⟩
    · exact (hf' n).1 q ⟨by linarith [hi.1, H.site.left, H.site.pos], by linarith [hi.2]⟩
    · exact (hf' n).1 i₀ ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · obtain ⟨n, ⟨e1, e2⟩ | ⟨i₀, -, -, e1, e2⟩⟩ := H.site.horI_cases H.rail' i
    · exact absurd ⟨by linarith [hi.1, H.site.pos], by linarith [hi.2, H.site.pos]⟩ (hm' n)
    · rw [← eν n]
      exact (hf' n).2 i₀ ⟨by linarith [hi.1], by linarith [hi.2]⟩

end IsJog

end Knot.SpineModel.Framing

end
