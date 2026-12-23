/-
An arc that is pushed past the point at infinity and turned once around it.
-/
import Canon.Lemmas.FoamCategories.Sweep.Outermost
import Canon.Lemmas.FoamCategories.SweepMeridian

/-!
# Turning an arc around the point at infinity

An arc runs outside the unit ball.  It is seen from the point at infinity, which lies at the origin
then.  The piece around the outermost point is straightened, its middle is pushed on to the other
side of the origin, turned once around it and brought back.  The arc passes every direction on its
way, and most directions of the far side once.

## Main definitions

* `FoamCat.SweepExists.IsWindow`: the piece of the arc that moves.
* `FoamCat.SweepExists.arcAt`: the moving arc.

## Main results

* `FoamCat.SweepExists.IsWindow.injOn`: the arc has no double point at any time.
* `FoamCat.SweepExists.IsWindow.arcAt_ne_zero`: it misses the point at infinity.
* `FoamCat.SweepExists.IsWindow.exists_eq_smul`: it passes every direction.
* `FoamCat.SweepExists.IsWindow.eq_of_eq_smul`: it passes most directions of the far side once.
-/

open Metric Set Real
open FoamCat.SweepAround.Witnesses (angle)
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FoamCat.SweepExists

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable (B : OrthonormalBasis (Fin 3) ℝ E₃)

/-- The point `z` near `D B₀`, moved: for `s = 1` the part of `z` off the axis `B₂` is straightened
by the factor `f`, and the part `β` of the way to the point `(D / 2) (c B₀ + d B₁)` is gone. -/
def moved (D s f β c d : ℝ) (z : E₃) : E₃ :=
  z + s • (f • (D • B 0 - z + ⟪B 2, z⟫ • B 2) + (β * D / 2) • ((c - 2) • B 0 + d • B 1))

variable {B} {D s f β c d : ℝ} {z : E₃}

/-- The height of the moved point is that of `z`. -/
theorem inner_two_moved : ⟪B 2, moved B D s f β c d z⟫ = ⟪B 2, z⟫ := by
  simp [moved, inner_add_right, inner_sub_right, inner_smul_right]

/-- The first coordinate of the moved point. -/
theorem inner_zero_moved : ⟪B 0, moved B D s f β c d z⟫ =
    (1 - s * f) * ⟪B 0, z⟫ + s * (f * D + β * D / 2 * (c - 2)) := by
  simp [moved, inner_add_right, inner_sub_right, inner_smul_right]
  ring

/-- The second coordinate of the moved point. -/
theorem inner_one_moved : ⟪B 1, moved B D s f β c d z⟫ =
    (1 - s * f) * ⟪B 1, z⟫ + s * (β * D / 2 * d) := by
  simp [moved, inner_add_right, inner_sub_right, inner_smul_right]
  ring

/-- **A moved point stays away from the points that are far from `D B₀` and from the origin.** -/
theorem moved_ne {η : ℝ} (hη : 0 < η) (hD : 0 < D) (hs : s ∈ Icc 0 1) (hf : f ∈ Icc 0 1)
    (hβ : β ∈ Icc 0 1) (hcd : c ^ 2 + d ^ 2 = 1) (hz : ‖z - D • B 0‖ ≤ η) {z' : E₃}
    (h1 : D ≤ ‖z'‖) (h2 : 6 * η ≤ ‖z' - D • B 0‖) : moved B D s f β c d z ≠ z' := by
  rintro rfl
  have hu : ‖c • B 0 + d • B 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      B.inner_eq_ite]
    simpa [← sq] using hcd
  have hsf : s * f ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hf.1, mul_le_one₀ hs.2 hf.1 hf.2⟩
  have hl : s * β ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hβ.1, mul_le_one₀ hs.2 hβ.1 hβ.2⟩
  have hz2 : |⟪B 2, z⟫| ≤ ‖z - D • B 0‖ := by
    have := abs_real_inner_le_norm (B 2) (z - D • B 0)
    simpa [inner_sub_right, inner_smul_right] using this
  have e1 : moved B D s f β c d z = (1 - s * f) • (z - D • B 0) + (s * f * ⟪B 2, z⟫) • B 2 +
      ((D - s * β * D) • B 0 + (s * β * D / 2) • (c • B 0 + d • B 1)) := by
    rw [moved]
    module
  have e2 : moved B D s f β c d z - D • B 0 = (1 - s * f) • (z - D • B 0) +
      (s * f * ⟪B 2, z⟫) • B 2 + ((s * β * D / 2) • (c • B 0 + d • B 1) - (s * β * D) • B 0) := by
    rw [moved]
    module
  have h3 : ‖(1 - s * f) • (z - D • B 0) + (s * f * ⟪B 2, z⟫) • B 2‖ ≤ η := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, B.norm_eq_one, mul_one, norm_of_nonneg (sub_nonneg.2 hsf.2),
      norm_mul, norm_of_nonneg hsf.1, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (hz2.trans hz) hsf.1,
      mul_le_mul_of_nonneg_left hz (sub_nonneg.2 hsf.2)]
  have h4 : ‖(s * β * D / 2) • (c • B 0 + d • B 1)‖ = s * β * D / 2 := by
    rw [norm_smul, hu, mul_one, norm_of_nonneg (div_nonneg (mul_nonneg hl.1 hD.le) zero_le_two)]
  rcases le_or_gt (s * β * D) (2 * η) with h | h
  · have h5 : ‖(s * β * D) • B 0‖ = s * β * D := by
      rw [norm_smul, B.norm_eq_one, mul_one, norm_of_nonneg (mul_nonneg hl.1 hD.le)]
    rw [e2] at h2
    have h6 := h2.trans (norm_add_le _ _)
    have h7 := norm_sub_le ((s * β * D / 2) • (c • B 0 + d • B 1)) ((s * β * D) • B 0)
    rw [h4, h5] at h7
    linarith
  · have h5 : ‖(D - s * β * D) • B 0‖ = D - s * β * D := by
      rw [norm_smul, B.norm_eq_one, mul_one, norm_of_nonneg (by nlinarith [hl.2])]
    rw [e1] at h1
    have h6 := h1.trans (norm_add_le _ _)
    have h7 := norm_add_le ((D - s * β * D) • B 0) ((s * β * D / 2) • (c • B 0 + d • B 1))
    rw [h4, h5] at h7
    linarith

/-- How far the arc is pushed at the time `t`. -/
def push (t : ℝ) : ℝ := smoothTransition (8 * t - 1) * smoothTransition (7 - 8 * t)

/-- The push is smooth. -/
theorem contDiff_push : ContDiff ℝ ∞ push :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

/-- The push is a number between `0` and `1`. -/
theorem push_mem (t : ℝ) : push t ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- The arc is pushed all the way in the middle of the time. -/
theorem push_eq_one {t : ℝ} (h : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : push t = 1 := by
  rw [push, smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

/-- The arc rests at the beginning and at the end. -/
theorem push_eq_zero {t : ℝ} (h : t ≤ 1 / 8 ∨ 7 / 8 ≤ t) : push t = 0 := by
  rcases h with h | h
  · rw [push, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [push, smoothTransition.zero_of_nonpos (x := 7 - 8 * t) (by linarith), mul_zero]

/-- The arc turns only while it is pushed all the way. -/
theorem push_cases (t : ℝ) :
    t ∈ Ico (1 / 4 : ℝ) (3 / 4) ∧ push t = 1 ∨ cos (angle t) = 1 ∧ sin (angle t) = 0 := by
  by_cases h : t ∈ Ico (1 / 4 : ℝ) (3 / 4)
  · exact Or.inl ⟨h, push_eq_one (Ico_subset_Icc_self h)⟩
  · refine Or.inr ?_
    rcases lt_or_ge t (1 / 4) with h1 | h1
    · simp [SweepAround.Witnesses.angle_of_le h1.le]
    · simp [SweepAround.Witnesses.angle_of_ge (not_lt.1 fun h2 => h ⟨h1, h2⟩)]

/-- The part of the arc that turns. -/
def peak (u : ℝ) : ℝ := smoothTransition (2 - u ^ 2)

/-- The part of the arc that is straightened. -/
def flat (u : ℝ) : ℝ := smoothTransition (10 - u ^ 2)

/-- `peak` is smooth. -/
theorem contDiff_peak : ContDiff ℝ ∞ peak := smoothTransition.contDiff.comp (by fun_prop)

/-- `flat` is smooth. -/
theorem contDiff_flat : ContDiff ℝ ∞ flat := smoothTransition.contDiff.comp (by fun_prop)

/-- The values of `peak`. -/
theorem peak_mem (u : ℝ) : peak u ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The values of `flat`. -/
theorem flat_mem (u : ℝ) : flat u ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The middle point turns. -/
theorem peak_zero : peak 0 = 1 := smoothTransition.one_of_one_le (by norm_num)

/-- Only points near the middle turn. -/
theorem peak_of_two_le {u : ℝ} (h : 2 ≤ |u|) : peak u = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u])

/-- A point that turns is near the middle. -/
theorem abs_lt_two {u : ℝ} (h : 0 < peak u) : |u| < 2 :=
  not_le.1 fun h' => h.ne' (peak_of_two_le h')

/-- The arc is straightened near the middle. -/
theorem flat_of_le_three {u : ℝ} (h : |u| ≤ 3) : flat u = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs u, abs_nonneg u])

/-- The arc is left as it is farther away. -/
theorem flat_of_four_le {u : ℝ} (h : 4 ≤ |u|) : flat u = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u])

/-- `peak` falls with the distance from the middle. -/
theorem peak_le {u u' : ℝ} (h : |u| ≤ |u'|) : peak u' ≤ peak u :=
  smoothTransition.monotone (by nlinarith [sq_abs u, sq_abs u', abs_nonneg u])

/-- **A piece of an arc near its outermost point.** -/
structure IsWindow (x : ℝ → E₃) (a b : ℝ) (B : OrthonormalBasis (Fin 3) ℝ E₃)
    (θ₀ r δ D η : ℝ) : Prop where
  δ_pos : 0 < δ
  le_r : 4 * δ ≤ r
  η_pos : 0 < η
  le_D : 4 * η ≤ D
  sub : Icc (θ₀ - r) (θ₀ + r) ⊆ Ioo a b
  top : inward (x θ₀) = D • B 0
  norm_ge : ∀ θ ∈ Ioo a b, D ≤ ‖inward (x θ)‖
  inj : InjOn (fun θ => inward (x θ)) (Ioo a b)
  continuousOn : ContinuousOn (fun θ => inward (x θ)) (Ioo a b)
  mono : StrictMonoOn (fun θ => ⟪B 2, inward (x θ)⟫) (Icc (θ₀ - r) (θ₀ + r))
  near : ∀ θ ∈ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ), ‖inward (x θ) - D • B 0‖ ≤ η
  apart : ∀ θ ∈ Ioo a b, θ ∉ Icc (θ₀ - r) (θ₀ + r) → 6 * η ≤ ‖inward (x θ) - D • B 0‖

/-- The arc at the time `t`, seen from the point at infinity. -/
def arcAt (x : ℝ → E₃) (B : OrthonormalBasis (Fin 3) ℝ E₃) (θ₀ δ D t θ : ℝ) : E₃ :=
  moved B D (push t) (flat ((θ - θ₀) / δ)) (peak ((θ - θ₀) / δ)) (cos (angle t)) (sin (angle t))
    (inward (x θ))

/-- Three coordinates determine a point. -/
theorem eq_of_inner {v w : E₃} (h0 : ⟪B 0, v⟫ = ⟪B 0, w⟫) (h1 : ⟪B 1, v⟫ = ⟪B 1, w⟫)
    (h2 : ⟪B 2, v⟫ = ⟪B 2, w⟫) : v = w := by
  refine B.repr.injective (PiLp.ext fun k => ?_)
  rw [B.repr_apply_apply, B.repr_apply_apply]
  fin_cases k
  exacts [h0, h1, h2]

variable {x : ℝ → E₃} {a b θ₀ r δ η : ℝ}

/-- The heights of the points of the arc never change. -/
theorem inner_two_arcAt {t θ : ℝ} : ⟪B 2, arcAt x B θ₀ δ D t θ⟫ = ⟪B 2, inward (x θ)⟫ :=
  inner_two_moved

/-- The coordinates of a point of the arc while it turns. -/
theorem coordinates {t θ : ℝ} (hs : push t = 1) (hf : |(θ - θ₀) / δ| ≤ 3) :
    ⟪B 0, arcAt x B θ₀ δ D t θ⟫ =
        D * (1 - peak ((θ - θ₀) / δ)) + peak ((θ - θ₀) / δ) * D / 2 * cos (angle t) ∧
      ⟪B 1, arcAt x B θ₀ δ D t θ⟫ = peak ((θ - θ₀) / δ) * D / 2 * sin (angle t) := by
  rw [arcAt, inner_zero_moved, inner_one_moved, hs, flat_of_le_three hf]
  constructor <;> ring

namespace IsWindow

variable (h : IsWindow x a b B θ₀ r δ D η)

include h

/-- The middle point is not the point at infinity. -/
theorem D_pos : 0 < D := by linarith [h.η_pos, h.le_D]

/-- Points away from the middle are neither straightened nor turned. -/
theorem four_le_abs {θ : ℝ} (hθ : θ ∉ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ)) : 4 ≤ |(θ - θ₀) / δ| := by
  rw [abs_div, abs_of_pos h.δ_pos, le_div_iff₀ h.δ_pos]
  by_contra! h'
  obtain ⟨h1, h2⟩ := abs_lt.1 h'
  exact hθ ⟨by linarith, by linarith⟩

/-- They never move. -/
theorem arcAt_of_notMem {t θ : ℝ} (hθ : θ ∉ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ)) :
    arcAt x B θ₀ δ D t θ = inward (x θ) := by
  have h4 := h.four_le_abs hθ
  simp [arcAt, moved, flat_of_four_le h4, peak_of_two_le (by linarith : 2 ≤ |(θ - θ₀) / δ|)]

/-- The arc has no double point at any time. -/
theorem injOn (t : ℝ) : InjOn (arcAt x B θ₀ δ D t) (Ioo a b) := by
  have key : ∀ θ ∈ Ioo a b, ∀ θ' ∈ Ioo a b, θ' ∉ Icc (θ₀ - r) (θ₀ + r) →
      arcAt x B θ₀ δ D t θ = arcAt x B θ₀ δ D t θ' → θ = θ' := by
    intro θ hθ θ' hθ' hr e
    have hn : θ' ∉ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ) := fun h' =>
      hr ⟨by linarith [h'.1, h.le_r], by linarith [h'.2, h.le_r]⟩
    rw [h.arcAt_of_notMem hn] at e
    by_cases hw : θ ∈ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ)
    · exact absurd e (moved_ne h.η_pos h.D_pos (push_mem t) (flat_mem _) (peak_mem _)
        (cos_sq_add_sin_sq _) (h.near θ hw) (h.norm_ge θ' hθ') (h.apart θ' hθ' hr))
    · rw [h.arcAt_of_notMem hw] at e
      exact h.inj hθ hθ' e
  intro θ hθ θ' hθ' e
  by_cases h1 : θ' ∈ Icc (θ₀ - r) (θ₀ + r)
  · by_cases h2 : θ ∈ Icc (θ₀ - r) (θ₀ + r)
    · have e2 := congrArg (fun z => ⟪B 2, z⟫) e
      simp only [inner_two_arcAt] at e2
      exact h.mono.injOn h2 h1 e2
    · exact (key θ' hθ' θ hθ h2 e.symm).symm
  · exact key θ hθ θ' hθ' h1 e

/-- The middle of the piece. -/
theorem mem_center : θ₀ ∈ Icc (θ₀ - r) (θ₀ + r) := by
  constructor <;> linarith [h.δ_pos, h.le_r]

/-- The middle point has height zero. -/
theorem inner_two_top : ⟪B 2, inward (x θ₀)⟫ = 0 := by
  simp [h.top, inner_smul_right]

/-- The arc misses the point at infinity. -/
theorem arcAt_ne_zero (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo a b) : arcAt x B θ₀ δ D t θ ≠ 0 := fun e => by
  have hD := h.D_pos
  by_cases hw : θ ∈ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ)
  · have e2 := congrArg (fun z => ⟪B 2, z⟫) e
    simp only [inner_two_arcAt, inner_zero_right] at e2
    obtain rfl : θ = θ₀ := h.mono.injOn ⟨by linarith [hw.1, h.le_r], by linarith [hw.2, h.le_r]⟩
      h.mem_center (e2.trans h.inner_two_top.symm)
    have e0 := congrArg (fun z => ⟪B 0, z⟫) e
    have e1 := congrArg (fun z => ⟪B 1, z⟫) e
    simp only [arcAt, inner_zero_moved, inner_one_moved, inner_zero_right, h.top, sub_self,
      zero_div, peak_zero, flat_of_le_three (abs_zero.trans_le zero_le_three),
      real_inner_smul_right, B.inner_eq_ite] at e0 e1
    norm_num at e0 e1
    have hcd := cos_sq_add_sin_sq (angle t)
    rcases push_cases t with ⟨-, hs⟩ | ⟨hc, -⟩
    · have hsin : sin (angle t) = 0 := by simpa [hs, hD.ne'] using e1
      have hcos : D * cos (angle t) = 0 := by
        rw [hs] at e0
        linear_combination 2 * e0
      rw [hsin, (mul_eq_zero.1 hcos).resolve_left hD.ne'] at hcd
      norm_num at hcd
    · rw [hc] at e0
      nlinarith [(push_mem t).2]
  · rw [h.arcAt_of_notMem hw] at e
    have := h.norm_ge θ hθ
    rw [e, norm_zero] at this
    linarith

/-- Larger heights over the middle point are attained farther away from it. -/
theorem abs_sub_le {θ θ' u l l' : ℝ} (hθ : θ ∈ Icc (θ₀ - r) (θ₀ + r))
    (hθ' : θ' ∈ Icc (θ₀ - r) (θ₀ + r)) (hl : 0 < l) (hl' : l ≤ l')
    (e : ⟪B 2, inward (x θ)⟫ = l * u) (e' : ⟪B 2, inward (x θ')⟫ = l' * u) :
    |θ - θ₀| ≤ |θ' - θ₀| := by
  have hm := fun {s t : ℝ} hs ht => h.mono.le_iff_le (a := s) (b := t) hs ht
  have h0 := h.inner_two_top
  rcases le_total 0 u with hu | hu
  · have h1 : θ₀ ≤ θ := (hm h.mem_center hθ).1 (by rw [h0, e]; positivity)
    have h2 : θ ≤ θ' := (hm hθ hθ').1 (by rw [e, e']; gcongr)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h1 : θ ≤ θ₀ := (hm hθ h.mem_center).1 (by rw [h0, e]; nlinarith)
    have h2 : θ' ≤ θ := (hm hθ' hθ).1 (by rw [e, e']; nlinarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- A height over the middle point that the circles at that height let through. -/
theorem exists_height {u : E₃} (hu : u ≠ 0) : ∃ θ l, |(θ - θ₀) / δ| ≤ 3 ∧ 0 < l ∧
    ⟪B 2, inward (x θ)⟫ = l * ⟪B 2, u⟫ ∧
    (l * ⟪B 0, u⟫ - D * (1 - peak ((θ - θ₀) / δ))) ^ 2 + (l * ⟪B 1, u⟫) ^ 2 =
      (peak ((θ - θ₀) / δ) * D / 2) ^ 2 := by
  have hD := h.D_pos
  have hδ := h.δ_pos
  obtain h2 | ⟨σ, hσ⟩ : ⟪B 2, u⟫ = 0 ∨ ∃ σ : ℝ, σ = 1 ∧ 0 < ⟪B 2, u⟫ ∨ σ = -1 ∧ ⟪B 2, u⟫ < 0 := by
    rcases lt_trichotomy ⟪B 2, u⟫ 0 with h' | h' | h'
    exacts [Or.inr ⟨-1, Or.inr ⟨rfl, h'⟩⟩, Or.inl h', Or.inr ⟨1, Or.inl ⟨rfl, h'⟩⟩]
  · have hpos : 0 < ⟪B 0, u⟫ ^ 2 + ⟪B 1, u⟫ ^ 2 := by
      have := B.sum_sq_norm_inner_right u
      rw [Fin.sum_univ_three, h2] at this
      simp only [norm_zero, Real.norm_eq_abs, sq_abs] at this
      have := sq_pos_of_pos (norm_pos_iff.2 hu)
      linarith
    refine ⟨θ₀, D / 2 / √(⟪B 0, u⟫ ^ 2 + ⟪B 1, u⟫ ^ 2), by simp, by positivity, by
      rw [h.inner_two_top, h2, mul_zero], ?_⟩
    rw [sub_self, zero_div, peak_zero]
    have := Real.sq_sqrt hpos.le
    field_simp
    rw [this]
    ring
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hu2 : ⟪B 2, u⟫ ≠ 0 := by
    rcases hσ with ⟨-, h'⟩ | ⟨-, h'⟩
    exacts [h'.ne', h'.ne]
  have hu : ∀ v : ℝ, (θ₀ + σ * δ * v - θ₀) / δ = σ * v := fun v => by field_simp; ring
  have hpk : ∀ v, peak (σ * v) = peak v := fun v => by rw [peak, peak, mul_pow, hσ2, one_mul]
  have hmem : ∀ v ∈ Icc (0 : ℝ) 2, θ₀ + σ * δ * v ∈ Icc (θ₀ - r) (θ₀ + r) := fun v hv => by
    have h1 : 0 ≤ δ * v := mul_nonneg hδ.le hv.1
    have h2 : δ * v ≤ δ * 2 := mul_le_mul_of_nonneg_left hv.2 hδ.le
    have := h.le_r
    rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> linarith
  set g : ℝ → ℝ := fun v => ⟪B 2, inward (x (θ₀ + σ * δ * v))⟫ / ⟪B 2, u⟫ with hg
  have hgc : ContinuousOn g (Icc 0 2) := by
    have h1 : ContinuousOn (fun v : ℝ => inward (x (θ₀ + σ * δ * v))) (Icc 0 2) :=
      h.continuousOn.comp (by fun_prop) fun v hv => h.sub (hmem v hv)
    exact (continuousOn_const.inner h1).div_const _
  have hpc : Continuous peak := contDiff_peak.continuous
  have hΦ : ContinuousOn (fun v => (g v * ⟪B 0, u⟫ - D * (1 - peak v)) ^ 2 + (g v * ⟪B 1, u⟫) ^ 2 -
      (peak v * D / 2) ^ 2) (Icc 0 2) := by
    have := hpc.continuousOn (s := Icc 0 2)
    fun_prop
  have hg0 : g 0 = 0 := by simp [hg, h.inner_two_top]
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc zero_le_two hΦ
    (show (0 : ℝ) ∈ Icc _ _ by
      constructor
      · rw [hg0, peak_zero]
        nlinarith
      · rw [peak_of_two_le (abs_two.ge)]
        nlinarith [sq_nonneg (g 2 * ⟪B 0, u⟫ - D * (1 - 0)), sq_nonneg (g 2 * ⟪B 1, u⟫)])
  have hv0 : 0 < v := hv.1.lt_of_ne (by
    rintro rfl
    simp only [hg0, peak_zero] at e
    nlinarith)
  refine ⟨θ₀ + σ * δ * v, g v, ?_, ?_, (div_mul_cancel₀ _ hu2).symm, ?_⟩
  · rw [hu, abs_mul, abs_of_pos hv0, show |σ| = 1 by rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp]
    linarith [hv.2]
  · have h0 := h.inner_two_top
    have h1 : 0 < δ * v := mul_pos hδ hv0
    rcases hσ with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact div_pos (h0.symm.trans_lt (h.mono h.mem_center (hmem v hv) (by linarith))) h'
    · exact div_pos_of_neg_of_neg
        ((h.mono (hmem v hv) h.mem_center (by linarith)).trans_eq h0) h'
  · rw [hu, hpk]
    linarith

/-- The points that move belong to the piece. -/
theorem mem_of_abs_le {θ : ℝ} (hθ : |(θ - θ₀) / δ| ≤ 4) : θ ∈ Icc (θ₀ - r) (θ₀ + r) := by
  rw [abs_div, abs_of_pos h.δ_pos, div_le_iff₀ h.δ_pos] at hθ
  have := abs_le.1 hθ
  constructor <;> linarith [h.le_r]

/-- **The arc passes every direction.** -/
theorem exists_eq_smul {u : E₃} (hu : u ≠ 0) :
    ∃ t ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ioo a b, ∃ l > (0 : ℝ), arcAt x B θ₀ δ D t θ = l • u := by
  obtain ⟨θ, l, hθ, hl, e2, e⟩ := h.exists_height hu
  set β := peak ((θ - θ₀) / δ) with hβ
  have hD := h.D_pos
  obtain ⟨c, d, hcd, hc, hd⟩ : ∃ c d : ℝ, c ^ 2 + d ^ 2 = 1 ∧
      β * D / 2 * c = l * ⟪B 0, u⟫ - D * (1 - β) ∧ β * D / 2 * d = l * ⟪B 1, u⟫ := by
    rcases eq_or_ne β 0 with h0 | h0
    · rw [h0] at e ⊢
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
        (e.trans (by ring))
      exact ⟨1, 0, by norm_num, by rw [sq_eq_zero_iff.1 h1]; ring,
        by rw [sq_eq_zero_iff.1 h2]; ring⟩
    · have h1 : β * D / 2 ≠ 0 := by positivity
      refine ⟨(l * ⟪B 0, u⟫ - D * (1 - β)) / (β * D / 2), l * ⟪B 1, u⟫ / (β * D / 2), ?_,
        mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h1⟩
      rw [div_pow _ (β * D / 2), div_pow _ (β * D / 2), ← add_div, e, div_self (pow_ne_zero 2 h1)]
  obtain ⟨α, hα, rfl, rfl⟩ := SweepAround.Witnesses.exists_angle hcd
  obtain ⟨t, ⟨ht, rfl⟩, -⟩ := SweepAround.Witnesses.existsUnique_angle hα
  obtain ⟨e0, e1⟩ := coordinates (x := x) (B := B) (D := D)
    (push_eq_one (Ico_subset_Icc_self ht)) hθ
  refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, θ, h.sub (h.mem_of_abs_le (by linarith)), l,
    hl, eq_of_inner (B := B) ?_ ?_ ?_⟩
  · rw [e0, ← hβ, real_inner_smul_right]
    linarith
  · rw [e1, ← hβ, real_inner_smul_right, hd]
  · rw [inner_two_arcAt, e2, real_inner_smul_right]

/-- A direction on the other side of the middle point that the resting arc does not show is passed
only while the arc turns. -/
theorem turns_of_eq_smul {u : E₃} (hu : ⟪B 0, u⟫ < 0)
    (hrest : ∀ θ ∈ Ioo a b, ∀ l > (0 : ℝ), inward (x θ) ≠ l • u) {t θ l : ℝ} (hθ : θ ∈ Ioo a b)
    (hl : 0 < l) (e : arcAt x B θ₀ δ D t θ = l • u) : t ∈ Ico (1 / 4 : ℝ) (3 / 4) ∧
      0 < peak ((θ - θ₀) / δ) := by
  have hD := h.D_pos
  have hw : θ ∈ Icc (θ₀ - 4 * δ) (θ₀ + 4 * δ) := by
    by_contra hw
    exact hrest θ hθ l hl ((h.arcAt_of_notMem hw).symm.trans e)
  have hz : 0 < ⟪B 0, inward (x θ)⟫ := by
    have h1 := abs_real_inner_le_norm (B 0) (inward (x θ) - D • B 0)
    rw [B.norm_eq_one, one_mul, inner_sub_right, real_inner_smul_right, B.inner_eq_one,
      mul_one] at h1
    linarith [(abs_le.1 (h1.trans (h.near θ hw))).1, h.le_D, h.η_pos]
  have hf := flat_mem ((θ - θ₀) / δ)
  have hp := peak_mem ((θ - θ₀) / δ)
  have hs := push_mem t
  have e0 := congrArg (fun z => ⟪B 0, z⟫) e
  simp only [arcAt, inner_zero_moved, real_inner_smul_right] at e0
  have hneg : l * ⟪B 0, u⟫ < 0 := mul_neg_of_pos_of_neg hl hu
  have h2 : 0 < peak ((θ - θ₀) / δ) := by
    refine hp.1.lt_of_ne fun h2 => ?_
    rw [← h2] at e0
    have h3 : 0 ≤ push t * flat ((θ - θ₀) / δ) := mul_nonneg hs.1 hf.1
    have h4 : push t * flat ((θ - θ₀) / δ) ≤ 1 := mul_le_one₀ hs.2 hf.1 hf.2
    linarith [mul_nonneg (sub_nonneg.2 h4) hz.le, mul_nonneg h3 hD.le]
  refine ⟨?_, h2⟩
  rcases push_cases t with h1 | ⟨hc, -⟩
  · exact h1.1
  · rw [hc, flat_of_le_three ((abs_lt_two h2).le.trans (by norm_num))] at e0
    linarith [mul_nonneg (sub_nonneg.2 hs.2) hz.le, mul_nonneg hs.1 hD.le,
      mul_nonneg (mul_nonneg hs.1 hD.le) (sub_nonneg.2 hp.2)]

/-- **Such a direction is passed once.** -/
theorem eq_of_eq_smul {u : E₃} (hu : ⟪B 0, u⟫ < 0)
    (hrest : ∀ θ ∈ Ioo a b, ∀ l > (0 : ℝ), inward (x θ) ≠ l • u) {t t' θ θ' l l' : ℝ}
    (hθ : θ ∈ Ioo a b) (hθ' : θ' ∈ Ioo a b) (hl : 0 < l) (hl' : 0 < l')
    (e : arcAt x B θ₀ δ D t θ = l • u) (e' : arcAt x B θ₀ δ D t' θ' = l' • u) :
    t = t' ∧ θ = θ' := by
  have hD := h.D_pos
  have all : ∀ {t θ l : ℝ}, θ ∈ Ioo a b → 0 < l → arcAt x B θ₀ δ D t θ = l • u →
      t ∈ Ico (1 / 4 : ℝ) (3 / 4) ∧ 0 < peak ((θ - θ₀) / δ) ∧ θ ∈ Icc (θ₀ - r) (θ₀ + r) ∧
      D * (1 - peak ((θ - θ₀) / δ)) + peak ((θ - θ₀) / δ) * D / 2 * cos (angle t) = l * ⟪B 0, u⟫ ∧
      peak ((θ - θ₀) / δ) * D / 2 * sin (angle t) = l * ⟪B 1, u⟫ ∧
      ⟪B 2, inward (x θ)⟫ = l * ⟪B 2, u⟫ := by
    intro t θ l hθ hl e
    obtain ⟨ht, hp⟩ := h.turns_of_eq_smul hu hrest hθ hl e
    have h2 := abs_lt_two hp
    obtain ⟨e0, e1⟩ := coordinates (x := x) (B := B) (D := D)
      (push_eq_one (Ico_subset_Icc_self ht)) (h2.le.trans (by norm_num))
    refine ⟨ht, hp, h.mem_of_abs_le (h2.le.trans (by norm_num)), ?_, ?_, ?_⟩
    · rw [← e0, e, real_inner_smul_right]
    · rw [← e1, e, real_inner_smul_right]
    · rw [← inner_two_arcAt (t := t) (B := B) (θ₀ := θ₀) (δ := δ) (D := D), e,
        real_inner_smul_right]
  have key : ∀ {t t' θ θ' l l' : ℝ}, θ ∈ Ioo a b → θ' ∈ Ioo a b → 0 < l → 0 < l' →
      arcAt x B θ₀ δ D t θ = l • u → arcAt x B θ₀ δ D t' θ' = l' • u → ¬l < l' := by
    intro t t' θ θ' l l' hθ hθ' hl hl' e e' hlt
    obtain ⟨-, hp, hm, e0, e1, e2⟩ := all hθ hl e
    obtain ⟨-, hp', hm', e0', e1', e2'⟩ := all hθ' hl' e'
    have hle : peak ((θ' - θ₀) / δ) ≤ peak ((θ - θ₀) / δ) := by
      refine peak_le ?_
      rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right (h.abs_sub_le hm hm' hl hlt.le e2 e2') (abs_nonneg δ)
    have h1 := (peak_mem ((θ - θ₀) / δ)).2
    set β := peak ((θ - θ₀) / δ)
    set β' := peak ((θ' - θ₀) / δ)
    have c : (l * ⟪B 0, u⟫ - D * (1 - β)) ^ 2 + (l * ⟪B 1, u⟫) ^ 2 = (β * D / 2) ^ 2 := by
      rw [← e0, ← e1]
      linear_combination (β * D / 2) ^ 2 * cos_sq_add_sin_sq (angle t)
    have c' : (l' * ⟪B 0, u⟫ - D * (1 - β')) ^ 2 + (l' * ⟪B 1, u⟫) ^ 2 = (β' * D / 2) ^ 2 := by
      rw [← e0', ← e1']
      linear_combination (β' * D / 2) ^ 2 * cos_sq_add_sin_sq (angle t')
    have d0 : l * ⟪B 0, u⟫ - D * (1 - β) < 0 := by
      linarith [mul_neg_of_pos_of_neg hl hu, mul_nonneg hD.le (sub_nonneg.2 h1)]
    have d1 : l' * ⟪B 0, u⟫ - D * (1 - β') < l * ⟪B 0, u⟫ - D * (1 - β) := by
      linarith [mul_neg_of_pos_of_neg (sub_pos.2 hlt) hu, mul_nonneg hD.le (sub_nonneg.2 hle)]
    have d2 : (l * ⟪B 1, u⟫) ^ 2 ≤ (l' * ⟪B 1, u⟫) ^ 2 := by
      rw [mul_pow, mul_pow]
      gcongr
    have d3 : (β' * D / 2) ^ 2 ≤ (β * D / 2) ^ 2 := by gcongr
    have d4 := sq_lt_sq.2 (by rwa [abs_of_neg d0, abs_of_neg (d1.trans d0), neg_lt_neg_iff] :
      |l * ⟪B 0, u⟫ - D * (1 - β)| < |l' * ⟪B 0, u⟫ - D * (1 - β')|)
    linarith
  obtain ⟨ht, hp, hm, e0, e1, e2⟩ := all hθ hl e
  obtain ⟨ht', -, hm', e0', e1', e2'⟩ := all hθ' hl' e'
  obtain rfl : l = l' := le_antisymm (not_lt.1 (key hθ' hθ hl' hl e' e))
    (not_lt.1 (key hθ hθ' hl hl' e e'))
  obtain rfl : θ = θ' := h.mono.injOn hm hm' (e2.trans e2'.symm)
  have hk : 0 < peak ((θ - θ₀) / δ) * D / 2 := by positivity
  have hang : ∀ {t : ℝ}, t ∈ Ico (1 / 4 : ℝ) (3 / 4) → angle t ∈ Ico 0 (2 * π) := fun {t} ht => by
    have h0 := smoothTransition.nonneg (2 * t - 1 / 2)
    have h1 := smoothTransition.lt_one_of_lt_one (by linarith [ht.2] : 2 * t - 1 / 2 < 1)
    rw [SweepAround.Witnesses.angle]
    constructor <;> nlinarith [pi_pos]
  have hα := SweepAround.Witnesses.eq_of_cos_sin (hang ht) (hang ht')
    (mul_left_cancel₀ hk.ne' (by linarith)) (mul_left_cancel₀ hk.ne' (by linarith))
  exact ⟨(SweepAround.Witnesses.existsUnique_angle (hang ht)).unique ⟨ht, rfl⟩ ⟨ht', hα.symm⟩, rfl⟩

end IsWindow

end FoamCat.SweepExists

end
