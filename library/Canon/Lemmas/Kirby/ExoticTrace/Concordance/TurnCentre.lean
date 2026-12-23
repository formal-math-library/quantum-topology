/-
The spheres near the centre are turned, so that a given plane becomes the first coordinate plane.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turns about the centre

A rotation of space is made a diffeomorphism that keeps every sphere about the origin, is the
rotation near the origin and is the identity outside a small ball: the rotation is a product of
two mirrors, and the normal of one of them moves with the radius.  So any pair of orthonormal
vectors is carried near the origin onto the first two coordinate vectors, and no function of the
radius notices.

## Main results

* `Kirby.ExoticTrace.exists_turnCentre`: the turn.
-/

open Set Metric Function Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {n u w k x : EuclideanSpace ℝ (Fin 4)}

/-- The mirror in the hyperplane orthogonal to `n`. -/
def mirror (n : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearMap.id ℝ _ - (2 / ⟪n, n⟫_ℝ) • (innerSL ℝ n).smulRight n

theorem mirror_apply (n x : EuclideanSpace ℝ (Fin 4)) :
    mirror n x = x - (2 / ⟪n, n⟫_ℝ * ⟪n, x⟫_ℝ) • n := by
  simp [mirror, smul_smul]

theorem mirror_mirror (hn : n ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) : mirror n (mirror n x) = x := by
  have : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hn
  simp only [mirror_apply, inner_sub_right, real_inner_smul_right]
  match_scalars <;> field_simp
  ring

theorem norm_mirror (hn : n ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) : ‖mirror n x‖ = ‖x‖ := by
  have : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hn
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (F := EuclideanSpace ℝ (Fin 4)) x]
  congr 1
  simp only [mirror_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x n]
  field_simp
  ring

theorem mirror_eq_self (h : ⟪n, x⟫_ℝ = 0) : mirror n x = x := by simp [mirror_apply, h]

theorem mirror_self (hn : n ≠ 0) : mirror n n = -n := by
  rw [mirror_apply, div_mul_cancel₀ _ (inner_self_ne_zero.2 hn)]
  module

/-- The mirror depends smoothly on a normal that does not vanish. -/
theorem contDiff_mirror_apply {n g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hn : ContDiff ℝ ∞ n) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, n x ≠ 0) :
    ContDiff ℝ ∞ fun x => mirror (n x) (g x) := by
  simp only [mirror_apply]
  exact hg.sub (((contDiff_const.div (hn.inner ℝ hn) fun x => inner_self_ne_zero.2 (h0 x)).mul
    (hn.inner ℝ hg)).smul hn)

/-- A cut-off of the squared radius `r ^ 2`. -/
def turnCut (r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.smoothTransition (2 - 2 * ‖x‖ ^ 2 / r ^ 2)

/-- The second mirror of a turn: with the mirror in `u` it carries `u` to `w`, and its normal
is on the side of `u`. -/
theorem exists_mirror_normal (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hku : ⟪k, u⟫_ℝ = 0)
    (hkw : ⟪k, w⟫_ℝ = 0) :
    ∃ m, m ≠ 0 ∧ 0 ≤ ⟪m, u⟫_ℝ ∧ ⟪m, k⟫_ℝ = 0 ∧ mirror m (-u) = w := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rcases eq_or_ne (u + w) 0 with h | h
  · obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f :=
        (((innerSL ℝ u).prod (innerSL ℝ k)) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ × ℝ)) (by simp))
    have h' : ⟪u, m⟫_ℝ = 0 ∧ ⟪k, m⟫_ℝ = 0 := by simpa [Prod.ext_iff] using hm
    refine ⟨m, hm0, by rw [real_inner_comm, h'.1], by rw [real_inner_comm, h'.2], ?_⟩
    rw [mirror_eq_self (by rw [inner_neg_right, real_inner_comm, h'.1, neg_zero]),
      ← eq_neg_of_add_eq_zero_right h]
  · have habs := abs_real_inner_le_norm u w
    rw [hu, hw, one_mul] at habs
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    refine ⟨u + w, h, ?_, ?_, ?_⟩
    · rw [inner_add_left, huu, real_inner_comm u w]
      linarith [(abs_le.1 habs).1]
    · rw [inner_add_left, real_inner_comm u k, real_inner_comm w k] at *
      linarith
    · have hne : 2 + 2 * ⟪u, w⟫_ℝ ≠ 0 := by
        have := inner_self_ne_zero (𝕜 := ℝ).2 h
        simp only [inner_add_left, inner_add_right, huu, hww, real_inner_comm u w] at this
        contrapose! this
        linarith
      have hc : 2 / (2 + 2 * ⟪u, w⟫_ℝ) * -(1 + ⟪u, w⟫_ℝ) = -1 := by
        rw [div_mul_eq_mul_div, div_eq_iff hne]
        ring
      rw [mirror_apply, inner_neg_right, inner_add_left, inner_add_left, inner_add_right,
        inner_add_right, huu, hww, real_inner_comm u w,
        show 1 + ⟪u, w⟫_ℝ + (⟪u, w⟫_ℝ + 1) = 2 + 2 * ⟪u, w⟫_ℝ by ring, hc]
      module

/-- The moving normal of a turn. -/
def turnNormal (r : ℝ) (u m x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (1 - turnCut r x) • u + turnCut r x • m

theorem turnNormal_ne_zero {r : ℝ} {m : EuclideanSpace ℝ (Fin 4)} (hu : u ≠ 0) (hm : m ≠ 0)
    (hmu : 0 ≤ ⟪m, u⟫_ℝ) (x : EuclideanSpace ℝ (Fin 4)) : turnNormal r u m x ≠ 0 := fun h => by
  have hle : turnCut r x ≤ 1 := Real.smoothTransition.le_one _
  have h0 : 0 ≤ turnCut r x := Real.smoothTransition.nonneg _
  rcases hle.lt_or_eq with h1 | h1
  · have h2 := congrArg (fun y => ⟪y, u⟫_ℝ) h
    simp only [turnNormal, inner_add_left, real_inner_smul_left, inner_zero_left] at h2
    have := mul_pos (sub_pos.2 h1) (real_inner_self_pos.2 hu)
    have := mul_nonneg h0 hmu
    linarith
  · simp [turnNormal, h1, hm] at h

theorem turnNormal_congr {r : ℝ} {m y : EuclideanSpace ℝ (Fin 4)} (h : ‖y‖ = ‖x‖) :
    turnNormal r u m y = turnNormal r u m x := by
  rw [turnNormal, turnNormal, turnCut, turnCut, h]

theorem contDiff_turnNormal (r : ℝ) (u m : EuclideanSpace ℝ (Fin 4)) :
    ContDiff ℝ ∞ (turnNormal r u m) := by
  have hχ : ContDiff ℝ ∞ (turnCut r) := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _))
  exact ((contDiff_const.sub hχ).smul contDiff_const).add (hχ.smul contDiff_const)

/-- A map with a differentiable left inverse has injective differentials. -/
theorem injective_fderiv_of_leftInverse {f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (h : ∀ x, g (f x) = x)
    (x : EuclideanSpace ℝ (Fin 4)) : Injective (fderiv ℝ f x) := by
  have e := fderiv_comp x (hg _) (hf x)
  rw [show g ∘ f = id from funext h, fderiv_id] at e
  exact LeftInverse.injective (g := fderiv ℝ g (f x)) fun v => (DFunLike.congr_fun e v).symm

/-- Two unit vectors are carried one to the other by a turn that keeps a vector orthogonal to
both. -/
theorem exists_turn (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hku : ⟪k, u⟫_ℝ = 0) (hkw : ⟪k, w⟫_ℝ = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (R : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ∞ Ψ ∧ Injective Ψ ∧ (∀ x, Injective (fderiv ℝ Ψ x)) ∧ (∀ x, ‖Ψ x‖ = ‖x‖) ∧
        (∀ x, r ≤ ‖x‖ → Ψ x = x) ∧ Ψ =ᶠ[𝓝 0] R ∧ R u = w ∧ R k = k := by
  obtain ⟨m, hm0, hmu, hmk, hmw⟩ := exists_mirror_normal hu hw hku hkw
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hN0 := turnNormal_ne_zero (r := r) hu0 hm0 hmu
  have hNs := contDiff_turnNormal r u m
  have hΨn : ∀ x, ‖mirror (turnNormal r u m x) (mirror u x)‖ = ‖x‖ := fun x =>
    (norm_mirror (hN0 x) _).trans (norm_mirror hu0 x)
  have hΦΨ : ∀ x, mirror u (mirror (turnNormal r u m (mirror (turnNormal r u m x) (mirror u x)))
      (mirror (turnNormal r u m x) (mirror u x))) = x := fun x => by
    rw [turnNormal_congr (hΨn x), mirror_mirror (hN0 x), mirror_mirror hu0]
  have hΨs : ContDiff ℝ ∞ fun x => mirror (turnNormal r u m x) (mirror u x) :=
    contDiff_mirror_apply hNs (mirror u).contDiff hN0
  have hΦs : ContDiff ℝ ∞ fun y => mirror u (mirror (turnNormal r u m y) y) :=
    (mirror u).contDiff.comp (contDiff_mirror_apply hNs contDiff_id hN0)
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ x, R x = mirror m (mirror u x) :=
    ⟨⟨((mirror m).comp (mirror u)).toLinearMap,
      fun x => (norm_mirror hm0 _).trans (norm_mirror hu0 x)⟩, fun _ => rfl⟩
  refine ⟨fun x => mirror (turnNormal r u m x) (mirror u x), R, hΨs,
    LeftInverse.injective (g := fun y => mirror u (mirror (turnNormal r u m y) y)) hΦΨ,
    injective_fderiv_of_leftInverse (hΨs.differentiable (by simp)) (hΦs.differentiable (by simp))
      hΦΨ, hΨn, fun x hx => ?_, ?_, ?_, ?_⟩
  · have h1 : turnCut r x = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      nlinarith)
    show mirror (turnNormal r u m x) (mirror u x) = x
    rw [turnNormal, h1, sub_zero, one_smul, zero_smul, add_zero, mirror_mirror hu0]
  · filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) (half_pos hr)] with x hx
    rw [mem_ball_zero_iff] at hx
    have h1 : turnCut r x = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg x])
    rw [hR, turnNormal, h1, sub_self, zero_smul, one_smul, zero_add]
  · rw [hR, mirror_self hu0, hmw]
  · rw [hR, mirror_eq_self (x := k) (n := u) (by rw [real_inner_comm, hku]),
      mirror_eq_self hmk]

/-- **The turn about the centre.**  An orthonormal pair is turned onto the first coordinate plane
near the centre, and nothing is moved at the radius `r` and beyond. -/
theorem exists_turnCentre (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (R : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ∞ Ψ ∧ Injective Ψ ∧ (∀ x, Injective (fderiv ℝ Ψ x)) ∧ (∀ x, ‖Ψ x‖ = ‖x‖) ∧
        (∀ x, r ≤ ‖x‖ → Ψ x = x) ∧ Ψ =ᶠ[𝓝 0] R ∧ R u = toR4 (1, 0) ∧
        R w = toR4 (Complex.I, 0) := by
  have h1 : ‖toR4 (1, 0)‖ = 1 := by simp [toR4_apply, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have h2 : ‖toR4 (Complex.I, 0)‖ = 1 := by
    simp [toR4_apply, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have h12 : ⟪toR4 (1, 0), toR4 (Complex.I, 0)⟫_ℝ = 0 := by
    simp [toR4_apply, PiLp.inner_apply, Fin.sum_univ_four]
  obtain ⟨Ψ₁, R₁, hs₁, hi₁, hd₁, hn₁, hf₁, he₁, hu₁, -⟩ :=
    exists_turn (k := 0) hu h1 (inner_zero_left _) (inner_zero_left _) hr
  have hk : ⟪toR4 (1, 0), R₁ w⟫_ℝ = 0 := by rw [← hu₁, R₁.inner_map_map, huw]
  obtain ⟨Ψ₂, R₂, hs₂, hi₂, hd₂, hn₂, hf₂, he₂, hw₂, hk₂⟩ :=
    exists_turn (u := R₁ w) (k := toR4 (1, 0)) ((R₁.norm_map w).trans hw) h2 hk h12 hr
  refine ⟨Ψ₂ ∘ Ψ₁, R₂.comp R₁, hs₂.comp hs₁, hi₂.comp hi₁, fun x => ?_,
    fun x => (hn₂ _).trans (hn₁ x), fun x hx => ?_, ?_, ?_, hw₂⟩
  · rw [fderiv_comp x (hs₂.differentiable (by simp) _) (hs₁.differentiable (by simp) x)]
    exact (hd₂ _).comp (hd₁ x)
  · rw [comp_apply, hf₁ x hx, hf₂ x hx]
  · have h0 : Tendsto Ψ₁ (𝓝 0) (𝓝 0) :=
      hs₁.continuous.tendsto' 0 0 (norm_eq_zero.1 ((hn₁ 0).trans norm_zero))
    filter_upwards [h0.eventually he₂, he₁] with x hx hx'
    rw [hx'] at hx
    simp [hx', hx]
  · show R₂ (R₁ u) = _
    rw [hu₁, hk₂]

end Kirby.ExoticTrace

end
