/-
A jog gives an isotopic knot.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.JogData

/-!
# A jog gives an isotopic knot

The segment from levelled rectilinear data to the data with a small jog consists of embedded data
(`IsJog.spineIsotopic`), so a half turn of the normal field on a level stretch may be traded for
two crossings of the lines (`exists_jogged`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ} {q : ℤ}
  {s L h φ₀ σ w : ℝ} {Φ ψ : ℝ → ℝ}

/-- A normal field crossing the lines at a time is independent of the velocity there. -/
theorem injective_of_framedAt (h : IsRectilinear g a δ d r) (hk : k < 2 * g) {θ : ℝ}
    (hf : FramedAt d r k θ) : Injective (tangentMap (deriv (d.c k) θ) (d.ν k θ)) := by
  have hv := (h.rail k hk).deriv_ne_zero θ
  obtain ⟨i, hi | hi⟩ := (h.rail k hk).exists_mem θ
  exacts [injective_of_coord hv (deriv_vertI h hk hi) (hf.1 i hi),
    injective_of_coord hv (deriv_horI h hk hi) (hf.2 i hi)]

namespace IsJog

variable (H : IsJog g a δ d r k q s L h φ₀ σ w Φ ψ)
include H

/-- The move keeps the direction of the horizontal intervals. -/
theorem horizontal_pos {i : ℤ} {θ : ℝ}
    (hθ : θ ∈ Ioo ((r k).τ (2 * i + 1)) ((r k).τ (2 * i + 2))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < ((r k).X (i + 1) - (r k).X i) * (deriv (d.c k) θ 0 + t * (w * deriv Φ θ)) := by
  have h1 := H.site.rail.deriv_horizontal i θ hθ
  have h2 := H.moved.horizontal i θ hθ
  set A := (r k).X (i + 1) - (r k).X i
  set e := Φ ((r k).τ (2 * i + 2)) - Φ ((r k).τ (2 * i + 1))
  rw [show (r k).X (i + 1) + w * Φ ((r k).τ (2 * i + 2)) -
    ((r k).X i + w * Φ ((r k).τ (2 * i + 1))) = A + w * e by simp only [A, e]; ring] at h2
  have hne : 2 * |w| < |A| := not_le.1 fun hle => by
    have h0 : A = 0 := sub_eq_zero.2 (H.small k H.lt k H.lt (i + 1) i hle)
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have he : |w * e| < |A| := by
    refine lt_of_le_of_lt ?_ hne
    rw [abs_mul, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg w)
    linarith [H.shift.bound ((r k).τ (2 * i + 2)), H.shift.bound ((r k).τ (2 * i + 1))]
  rcases lt_trichotomy A 0 with hA | hA | hA
  · rw [abs_of_neg hA] at he
    have h3 : A + w * e < 0 := by linarith [(abs_lt.1 he).2]
    have h4 : deriv (d.c k) θ 0 + w * deriv Φ θ < 0 := by
      by_contra hn
      nlinarith [not_lt.1 hn]
    have h5 : deriv (d.c k) θ 0 < 0 := by
      by_contra hn
      nlinarith [not_lt.1 hn]
    refine mul_pos_of_neg_of_neg hA ?_
    rcases eq_or_lt_of_le ht.2 with e1 | e1
    · rw [e1, one_mul]; exact h4
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 e1) h5,
        mul_nonpos_of_nonneg_of_nonpos ht.1 h4.le]
  · rw [hA, zero_mul] at h1
    exact absurd h1 (lt_irrefl _)
  · rw [abs_of_pos hA] at he
    have h3 : 0 < A + w * e := by linarith [(abs_lt.1 he).1]
    have h4 : 0 < deriv (d.c k) θ 0 + w * deriv Φ θ := (mul_pos_iff_of_pos_left h3).1 h2
    have h5 : 0 < deriv (d.c k) θ 0 := (mul_pos_iff_of_pos_left hA).1 h1
    refine mul_pos hA ?_
    rcases eq_or_lt_of_le ht.2 with e1 | e1
    · rw [e1, one_mul]; exact h4
    · nlinarith [mul_pos (sub_pos.2 e1) h5, mul_nonneg ht.1 h4.le]

/-- The old velocity on the stretch. -/
theorem deriv_stretch {θ : ℝ} (hθ : θ ∈ Ioo s (s + 3 * L)) :
    deriv (d.c k) θ 0 = 0 ∧ deriv (d.c k) θ 2 = 0 ∧ 0 < σ * deriv (d.c k) θ 1 := by
  have hI := H.mem_Ioo_vertI (Ioo_subset_Icc_self hθ)
  refine ⟨deriv_vertI H.rect H.lt (H.site.mem_vertI (Ioo_subset_Icc_self hθ)),
    deriv_coord_eq_zero (H.differentiable k) hθ (K := h) fun y hy =>
      H.site.level y (Ioo_subset_Icc_self hy), ?_⟩
  have h1 := H.site.rail.deriv_vertical q θ hI
  rcases mul_pos_iff.1 H.sign with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · exact mul_pos p1 ((mul_pos_iff_of_pos_left p2).1 h1)
  · refine mul_pos_of_neg_of_neg p1 ?_
    by_contra hn
    nlinarith [not_lt.1 hn]

/-- Short of the end of the segment the normal field is independent of the velocity on the
stretch. -/
theorem independent_stretch {θ : ℝ} (hθ : θ ∈ Ioo s (s + 3 * L)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    Injective (tangentMap
      ((1 - t) • deriv (d.c k) θ + t • deriv ((jogData d r k q s L h w σ Φ).c k) θ)
      ((1 - t) • d.ν k θ + t • (jogData d r k q s L h w σ Φ).ν k θ)) := by
  have hL := H.site.pos
  obtain ⟨v0, v2, v1⟩ := H.deriv_stretch hθ
  set u := (θ - s) / L with hu
  rw [jogData_c_self, IsJogShift.deriv_jogCurve H.site H.moved hθ,
    H.jogData_in (Ioo_subset_Icc_self hθ), H.normal θ (Ioo_subset_Icc_self hθ)]
  set B := (1 - t) * deriv (d.c k) θ 1 +
    t * (deriv (d.c k) (s + L * progress u) 1 * deriv progress u) with hBdef
  have hB : 0 < σ * B := by
    have h2 := (H.deriv_stretch (H.site.progress_point hθ)).2.2
    have h3 := deriv_progress_nonneg u
    rw [hBdef]
    nlinarith [mul_pos (sub_pos.2 ht.2) v1, mul_nonneg (mul_nonneg ht.1 h2.le) h3]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have e : ∀ i : Fin 3, (tangentMap
      ((1 - t) • deriv (d.c k) θ + t • vec (w * (deriv (step 1 2) u / L))
        (deriv (d.c k) (s + L * progress u) 1 * deriv progress u) (h * (deriv height u / L)))
      ((1 - t) • vec (Real.cos (ψ θ)) 0 (-(σ * Real.sin (ψ θ))) + t • vec (Real.cos (ψ θ))
        (σ * plateau (1 / 4) (1 / 2) (5 / 2) (11 / 4) u) (-(σ * Real.sin (ψ θ)))) z) i = 0 :=
    fun i => by rw [hz]; rfl
  have x0 := e 0
  have x1 := e 1
  have x2 := e 2
  simp only [tangentMap_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec_apply_zero,
    vec_apply_one, vec_apply_two, v0, v2] at x0 x1 x2
  by_cases him : z.im = 0
  · have h1 : z.re * B = 0 := by
      rw [hBdef]
      simpa [him] using x1
    exact Complex.ext ((mul_eq_zero.1 h1).resolve_right (right_ne_zero_of_mul hB.ne')) him
  exfalso
  set κ := -z.re / z.im with hκ
  have hre : z.re = -(κ * z.im) := by rw [hκ]; field_simp
  rw [hre] at x0 x1 x2
  have y0 : Real.cos (ψ θ) = κ * (t * (w * (deriv (step 1 2) u / L))) := by
    refine mul_left_cancel₀ him ?_
    linear_combination x0
  have y1 : t * (σ * plateau (1 / 4) (1 / 2) (5 / 2) (11 / 4) u) = κ * B := by
    refine mul_left_cancel₀ him ?_
    rw [hBdef]
    linear_combination x1
  have y2 : -(σ * Real.sin (ψ θ)) = κ * (t * (h * (deriv height u / L))) := by
    refine mul_left_cancel₀ him ?_
    linear_combination x2
  have hκ0 : 0 ≤ κ * t := by
    refine mul_nonneg ((mul_nonneg_iff_of_pos_right hB).1 ?_) ht.1
    rw [mul_left_comm, ← y1, show σ * (t * (σ * plateau (1 / 4) (1 / 2) (5 / 2) (11 / 4) u)) =
      t * (σ * σ) * plateau (1 / 4) (1 / 2) (5 / 2) (11 / 4) u by ring]
    exact mul_nonneg (mul_nonneg ht.1 (mul_self_nonneg σ)) (plateau_mem _ _ _ _ _).1
  rcases eq_or_lt_of_le hκ0 with hk0 | hk0
  · have c0 : Real.cos (ψ θ) = 0 := by rw [y0, ← mul_assoc, ← hk0, zero_mul]
    have s0 : Real.sin (ψ θ) = 0 := by
      rw [← mul_assoc, ← hk0, zero_mul, neg_eq_zero] at y2
      exact (mul_eq_zero.1 y2).resolve_left H.sigma_ne
    simpa [c0, s0] using Real.sin_sq_add_cos_sq (ψ θ)
  by_cases hu12 : u ∈ Ioo (1 : ℝ) 2
  · have hpos : 0 < w * Real.cos (ψ θ) := by
      rw [y0, show w * (κ * (t * (w * (deriv (step 1 2) u / L)))) =
        κ * t * (w * w) * (deriv (step 1 2) u / L) by ring]
      exact mul_pos (mul_pos hk0 (mul_self_pos.2 H.move_ne))
        (div_pos (deriv_step_pos hu12) hL)
    refine H.turn θ ((div_mem_Ioo_iff hL).2 hu12 |> fun hm => by simpa using hm) hpos
      (κ * t * (h * π / L)) (mul_pos hk0 (div_pos (mul_pos H.site.height_pos Real.pi_pos) hL)) ?_
    rw [y2, deriv_height ⟨by linarith [hu12.1], by linarith [hu12.2]⟩]
    ring
  · refine H.cos_ne θ (Ioo_subset_Icc_self hθ) hu12 ?_
    rw [y0, deriv_step_eq_zero one_lt_two hu12]
    simp

/-- The segment to the data with a jog keeps the normal field independent of the velocity. -/
theorem independent {j : ℕ} (hj : j < 2 * g) (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective (tangentMap
      ((1 - t) • deriv (d.c j) θ + t • deriv ((jogData d r k q s L h w σ Φ).c j) θ)
      ((1 - t) • d.ν j θ + t • (jogData d r k q s L h w σ Φ).ν j θ)) := by
  have hsame : ∀ v x : EuclideanSpace ℝ (Fin 3), (1 - t) • v + t • v = v ∧
      (1 - t) • x + t • x = x := fun v x => ⟨by module, by module⟩
  rcases eq_or_ne j k with rfl | hne
  swap
  · rw [jogData_c_ne hne, jogData_ν_ne hne, (hsame _ (d.ν j θ)).1, (hsame (deriv (d.c j) θ) _).2]
    exact H.embedded.independent j hj θ
  by_cases hm : ∃ n : ℤ, θ + n * (2 * π) ∈ Ioo s (s + 3 * L)
  · obtain ⟨n, hn⟩ := hm
    have hd := H.rect.data
    have hd' := H.isData
    have e1 : deriv (d.c j) θ = deriv (d.c j) (θ + n * (2 * π)) := by
      simpa using ((periodic_deriv (hd.periodic_c j)).int_mul n θ).symm
    have e2 : deriv ((jogData d r j q s L h w σ Φ).c j) θ =
        deriv ((jogData d r j q s L h w σ Φ).c j) (θ + n * (2 * π)) := by
      simpa using ((periodic_deriv (hd'.periodic_c j)).int_mul n θ).symm
    have e3 : d.ν j θ = d.ν j (θ + n * (2 * π)) := by
      simpa using ((hd.periodic_ν j).int_mul n θ).symm
    have e4 : (jogData d r j q s L h w σ Φ).ν j θ =
        (jogData d r j q s L h w σ Φ).ν j (θ + n * (2 * π)) := by
      simpa using ((hd'.periodic_ν j).int_mul n θ).symm
    rw [e1, e2, e3, e4]
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · simp only [sub_self, zero_smul, one_smul, zero_add]
      exact injective_of_framedAt H.isRectilinear hj
        (H.framedAt_stretch (Ioo_subset_Icc_self hn))
    · exact H.independent_stretch hn ⟨ht.1, h1⟩
  obtain ⟨-, e2, e3⟩ := H.jogData_out (not_exists.1 hm)
  rw [e2, e3, (hsame (deriv (d.c j) θ) _).2]
  rcases eq_or_ne (deriv Φ θ) 0 with h0 | h0
  · rw [h0, mul_zero, show vec 0 0 0 = 0 from ext_coord rfl rfl rfl, add_zero,
      (hsame _ (d.ν j θ)).1]
    exact H.embedded.independent j hj θ
  rcases H.shift.zone θ h0 with ⟨n, hn⟩ | ⟨i, hi, hν⟩
  · exact absurd ⟨n, by linarith [hn.1, H.site.pos], by linarith [hn.2, H.site.pos]⟩ hm
  have hp := H.horizontal_pos hi ht
  refine injective_of_coord (i := 1) (fun hz => ?_) ?_ hν
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hz
    simp at this
    rw [show deriv (d.c j) θ 0 + t * (w * deriv Φ θ) = 0 by linear_combination this,
      mul_zero] at hp
    exact lt_irrefl _ hp
  · simp [deriv_horI H.rect hj (Ioo_subset_Icc_self hi)]

theorem isEmbedded : IsEmbedded g a (jogData d r k q s L h w σ Φ) :=
  ⟨fun _ hj _ hl _ _ he => H.isRectilinear.inj hj hl he, fun j hj θ => by
    simpa using H.independent hj θ (right_mem_Icc.2 (zero_le_one' ℝ))⟩

/-- The segment to the data with a jog separates the points of the spine. -/
theorem separated {j l : ℕ} (hj : j < 2 * g) (hl : l < 2 * g) {θ φ t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : (1 - t) • d.c j θ + t • (jogData d r k q s L h w σ Φ).c j θ =
      (1 - t) • d.c l φ + t • (jogData d r k q s L h w σ Φ).c l φ) :
    loop g a j θ = loop g a l φ := by
  set c' := (jogData d r k q s L h w σ Φ).c
  set c₁ : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun j θ => (1 - t) • d.c j θ + t • c' j θ with hc₁
  have hp : ∀ j, Periodic (c₁ j) (2 * π) := fun j θ => by
    simp only [hc₁, c', H.rect.data.periodic_c j θ, H.isData.periodic_c j θ]
  have hd : ∀ j θ, HasDerivAt (c₁ j) ((1 - t) • deriv (d.c j) θ + t • deriv (c' j) θ) θ :=
    fun j θ => ((H.differentiable j θ).hasDerivAt.const_smul (1 - t)).add
      (((H.isData.smooth_c j).differentiable (by simp) θ).hasDerivAt.const_smul t)
  have hsame : ∀ j, j ≠ k → ∀ θ, c₁ j θ = d.c j θ := fun j hne θ => by
    simp only [hc₁, c', jogData_c_ne hne]
    module
  have hout : ∀ θ, (∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s (s + 3 * L)) →
      c₁ k θ = d.c k θ + vec (t * (w * Φ θ)) 0 0 ∧
        deriv (c' k) θ = deriv (d.c k) θ + vec (w * deriv Φ θ) 0 0 := fun θ hθ => by
    obtain ⟨e1, e2, -⟩ := H.jogData_out hθ
    refine ⟨?_, e2⟩
    simp only [hc₁, c', e1]
    refine ext_coord ?_ ?_ ?_ <;> simp <;> ring
  have hHout : ∀ i, ∀ θ ∈ (r k).horI i, ∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s (s + 3 * L) :=
    fun i θ hθ n hn => H.not_mem_of_horI hθ n (Ioo_subset_Icc_self hn)
  refine loop_eq_of_levels (r := r) (c := d.c) (c₁ := c₁) (η := |w|) H.rect.rail
    (fun j hj l hl i i' h0 => H.rect.inj_X j hj l hl i i' (H.small j hj l hl i i' h0))
    H.rect.inj_Y hp (fun j hj i θ hθ => ?_) (fun j hj i => ?_) (fun j hj i θ hθ => ?_)
    (fun j hj i => ?_) (fun j hj i θ hθ => ?_) (fun j hj i θ hθ => ?_)
    (fun j hj l hl θ φ hθ hφ he => ?_) hj hl he
  · rcases eq_or_ne j k with rfl | hne
    swap
    · rw [hsame j hne, H.rect.rail j hj |>.vertical i θ hθ, sub_self, abs_zero]
      exact abs_nonneg w
    rw [show c₁ j θ 0 = d.c j θ 0 + t * (w * Φ θ) by
        simp only [hc₁, c', jogData_c_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          jogCurve_fst]
        ring,
      H.rect.rail j hj |>.vertical i θ hθ, add_sub_cancel_left, abs_mul, abs_mul,
      abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (by positivity) ht.2.le).trans
      (mul_le_of_le_one_right (abs_nonneg w) (H.shift.bound θ))
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun θ hθ => ?_
    · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        (continuous_iff_continuousAt.2 fun θ => (hd j θ).continuousAt))).continuousOn
    simp only [interior_Icc] at hθ
    have h1 := (H.rect.rail j hj).deriv_vertical i θ hθ
    rw [((Rail.hasDerivAt_coord (hd j θ).differentiableAt 1).const_mul _).deriv, (hd j θ).deriv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    suffices 0 ≤ ((r j).Y i - (r j).Y (i - 1)) * deriv (c' j) θ 1 by
      rw [mul_add, mul_left_comm, mul_left_comm _ t]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht.2) h1) (mul_nonneg ht.1.le this)
    rcases eq_or_ne j k with rfl | hne
    swap
    · simp only [c', jogData_c_ne hne]
      exact h1.le
    by_cases hm : ∃ n : ℤ, θ + n * (2 * π) ∈ Ioo s (s + 3 * L)
    · obtain ⟨n, hn⟩ := hm
      have e1 : deriv (c' j) θ = deriv (c' j) (θ + n * (2 * π)) := by
        simpa using ((periodic_deriv (H.isData.periodic_c j)).int_mul n θ).symm
      have h2 := Ioo_vertI_shift H.site.rail hθ n
      have h3 := H.mem_Ioo_vertI (Ioo_subset_Icc_self hn)
      have h4 := H.site.rail.strictMono.lt_iff_lt.1 (h2.1.trans h3.2)
      have h5 := H.site.rail.strictMono.lt_iff_lt.1 (h3.1.trans h2.2)
      have hYp : Periodic (fun i => (r j).Y i - (r j).Y (i - 1)) ((r j).m : ℤ) := fun i => by
        show (r j).Y (i + (r j).m) - (r j).Y (i + (r j).m - 1) = _
        rw [show i + ((r j).m : ℤ) - 1 = i - 1 + (r j).m by ring, H.site.rail.periodic_Y,
          H.site.rail.periodic_Y]
      have e2 : (r j).Y i - (r j).Y (i - 1) = (r j).Y q - (r j).Y (q - 1) := by
        have := hYp.int_mul n i
        simp only [Int.cast_eq, show i + n * ((r j).m : ℤ) = q by omega] at this
        exact this.symm
      rw [e1, e2]
      simp only [c', jogData_c_self, IsJogShift.deriv_jogCurve H.site H.moved hn, vec_apply_one]
      rw [← mul_assoc]
      exact mul_nonneg (H.site.rail.deriv_vertical q _
        (H.mem_Ioo_vertI (Ioo_subset_Icc_self (H.site.progress_point hn)))).le
        (deriv_progress_nonneg _)
    · rw [(hout θ (not_exists.1 hm)).2]
      simpa using h1.le
  · rcases eq_or_ne j k with rfl | hne
    · rw [(hout θ (hHout i θ hθ)).1]
      simp [(H.rect.rail j hj).horizontal i θ hθ]
    · rw [hsame j hne]
      exact (H.rect.rail j hj).horizontal i θ hθ
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun θ hθ => ?_
    · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        (continuous_iff_continuousAt.2 fun θ => (hd j θ).continuousAt))).continuousOn
    simp only [interior_Icc] at hθ
    rw [((Rail.hasDerivAt_coord (hd j θ).differentiableAt 0).const_mul _).deriv, (hd j θ).deriv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_ne j k with rfl | hne
    · rw [(hout θ (hHout i θ (Ioo_subset_Icc_self hθ))).2]
      have hp := H.horizontal_pos hθ ⟨ht.1.le, ht.2.le⟩
      simp only [PiLp.add_apply, vec_apply_zero]
      refine lt_of_lt_of_eq hp ?_
      ring
    · simp only [c', jogData_c_ne hne]
      have h1 := (H.rect.rail j hj).deriv_horizontal i θ hθ
      linear_combination h1
  · rcases eq_or_ne j k with rfl | hne
    swap
    · rw [hsame j hne]
      rcases H.levelled.vertical j hj i θ hθ with h0 | ⟨h0, hv⟩
      exacts [Or.inr ⟨h0.le, fun e => absurd e h0.ne'⟩, Or.inr ⟨h0.ge, fun _ => Or.inr hv⟩]
    by_cases hm : ∃ n : ℤ, θ + n * (2 * π) ∈ Ioo s (s + 3 * L)
    · obtain ⟨n, hn⟩ := hm
      refine Or.inl fun l hl i' => ?_
      rw [← show c₁ j (θ + n * (2 * π)) = c₁ j θ by simpa using (hp j).int_mul n θ]
      set x := θ + n * (2 * π)
      have hord := (isPreconnected_Icc (a := s) (b := s + 3 * L)).image (fun y => d.c j y 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          (H.differentiable j).continuous).continuousOn |>.ordConnected
      obtain ⟨y, hy, e⟩ := hord.convex (mem_image_of_mem _ (Ioo_subset_Icc_self hn))
        (mem_image_of_mem _ (Ioo_subset_Icc_self (H.site.progress_point hn)))
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at e
      simp only [hc₁, c', jogData_c_self,
        IsJogShift.jogCurve_eq H.site H.moved (Ioo_subset_Icc_self hn), PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, vec_apply_one]
      rw [← e]
      exact H.avoid l hl i' y hy
    · refine Or.inr ?_
      rw [(hout θ (not_exists.1 hm)).1]
      simp only [PiLp.add_apply, vec_apply_two, add_zero]
      rcases H.levelled.vertical j hj i θ hθ with h0 | ⟨h0, hv⟩
      exacts [⟨h0.le, fun e => absurd e h0.ne'⟩, ⟨h0.ge, fun _ => Or.inr hv⟩]
  · rw [show c₁ j θ 2 = d.c j θ 2 by
      rcases eq_or_ne j k with rfl | hne
      · rw [(hout θ (hHout i θ (Ioo_subset_Icc_self hθ))).1]
        simp
      · rw [hsame j hne]]
    rcases H.levelled.horizontal j hj i θ hθ with h0 | ⟨h0, hv⟩
    exacts [⟨h0.le, fun e => absurd e h0.ne⟩, ⟨h0.le, fun _ => Or.inl hv⟩]
  · simp only [hc₁, c', H.jogData_vertex hj hθ, H.jogData_vertex hl hφ, ← add_smul,
      sub_add_cancel, one_smul] at he
    exact H.embedded.inj j hj l hl θ φ he

/-- **A small jog gives an isotopic knot.** -/
theorem spineIsotopic (hr : IsRoots g a) (hδ : IsWindow g a δ) :
    SpineIsotopic g a (realise g a δ d) (realise g a δ (jogData d r k q s L h w σ Φ)) := by
  refine spineIsotopic_realise_lerp hr hδ H.rect.data H.isData H.embedded H.isEmbedded
    (fun j hj l hl θ φ hne t ht he => hne (H.separated hj hl ht ?_))
    fun j hj θ t ht => H.independent hj θ ⟨ht.1.le, ht.2.le⟩
  rw [← sub_eq_zero, ← he]
  simp only [smul_sub]
  abel

end IsJog

/-- **A half turn of the normal field on a level stretch is traded for a jog.** -/
theorem exists_jogged (hr : IsRoots g a) (hδ : IsWindow g a δ) (hd : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (he : IsEmbedded g a d) (hk : k < 2 * g)
    (hs : IsJogSite (r k) (d.c k) q s L h)
    (hΦ : IsShift g a δ k (r k) (d.c k) (d.ν k) q s L φ₀ Φ)
    (hY : ∀ j < 2 * g, ∀ i, ∀ θ ∈ Icc s (s + 3 * L), d.c k θ 1 ≠ (r j).Y i)
    (hw : ∀ θ ∈ Icc s (s + 3 * L), ¬ InWindow g a δ k θ)
    (hπ : ∀ n : ℤ, (n : ℝ) * π ∉ Icc s (s + 3 * L))
    (hσ : 0 < σ * ((r k).Y q - (r k).Y (q - 1)))
    (hν : ∀ θ ∈ Icc s (s + 3 * L),
      d.ν k θ = vec (Real.cos (ψ θ)) 0 (-(σ * Real.sin (ψ θ))))
    (hcos : ∀ θ ∈ Icc s (s + 3 * L), (θ - s) / L ∉ Ioo (1 : ℝ) 2 → Real.cos (ψ θ) ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0)
    (hturn : ∀ θ ∈ Ioo (s + L) (s + 2 * L), 0 < ε * Real.cos (ψ θ) → ∀ κ > 0,
      -(σ * Real.sin (ψ θ)) ≠ κ * Real.cos (π * ((θ - s) / L))) :
    ∃ w, IsJog g a δ d r k q s L h φ₀ σ w Φ ψ ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ (jogData d r k q s L h w σ Φ)) := by
  obtain ⟨η, hη, hgap⟩ := exists_line_gap (g := g) (fun j => (r j).X) (fun j => (r j).m)
    (fun j hj => (hd.rail j hj).pos) (fun j hj => (hd.rail j hj).periodic_X)
  have hlim : Tendsto (fun ρ : ℝ => ε * ρ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul ε).tendsto 0)
  have hlim' : Tendsto (fun ρ : ℝ => 2 * |ε * ρ|) (𝓝[>] 0) (𝓝 0) := by
    simpa using hlim.abs.const_mul (2 : ℝ)
  obtain ⟨ρ, ⟨h1, h2⟩, hρ⟩ := (((hlim.eventually hΦ.eventually).and
    (hlim'.eventually_lt_const hη)).and self_mem_nhdsWithin).exists
  have H : IsJog g a δ d r k q s L h φ₀ σ (ε * ρ) Φ ψ :=
    { rect := hd, levelled := hl, embedded := he, lt := hk, window_pos := hδ.1.le, site := hs,
      shift := hΦ, moved := h1, move_ne := mul_ne_zero hε (ne_of_gt hρ)
      small := fun j hj l hl' i i' hle => hgap j hj l hl' i i' (hle.trans_lt h2)
      avoid := hY, no_window := hw, no_branch := hπ, sign := hσ, normal := hν, cos_ne := hcos
      turn := fun θ hθ hpos => hturn θ hθ ((mul_pos_iff_of_pos_right hρ).1 (by linarith)) }
  exact ⟨_, H, H.spineIsotopic hr hδ⟩

end Knot.SpineModel.Framing

end
