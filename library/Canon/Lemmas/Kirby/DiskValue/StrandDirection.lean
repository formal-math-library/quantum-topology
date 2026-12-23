/-
The directions of the strands in the windows of a Kirby tangle.
-/
import Canon.Lemmas.Kirby.DiskValue.Threaded

/-!
# The directions of the strands in a window

A vertical line in a window has a direction, up or down.  It is found from the ribbons, and from the
time of a curve that runs through the window against their direction.

## Main results

* `Kirby.DiskValue.IsWindow.outward_eq`: the direction of a line in a window from the time of the
  curve.
* `Kirby.DiskValue.IsWindow.eq_false`: a line in a window on which the ribbons run down.
-/

open CategoryTheory Set Filter RibbonGraphB
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped Topology

universe v u

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] {T : Figure V} {Δ : Set (ℝ × ℝ × ℝ)}
  {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Z : Boundary V} {b : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}

/-- The ribbons run along a line of a window in the direction of this line. -/
theorem IsWindow.exists_outward_pos (h : IsWindow T Δ Ω Z) (hb : b ∈ Z.pts) :
    ∃ z ∈ T.1, z.1 = Ω (1 / 2, b.1.2, 1 / 2) ∧ 0 < outward b.2.2.2 * z.2.1.2.2 := by
  have hmem : (1 / 2, b.1.2, 1 / 2) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    obtain ⟨-, h1, h2⟩ := Z.mem_openSquare b hb
    exact ⟨⟨by norm_num, h1.le, by norm_num⟩, by norm_num, h2.le, by norm_num⟩
  obtain ⟨z, hz, e⟩ := h.line_mem hb (t := 1 / 2) (by norm_num)
  obtain ⟨a, ha, e', h1⟩ := h.exists_line hz hmem e
  obtain rfl : a = b := Z.position_injective a ha b hb
    (Prod.ext ((h.isCentred a ha).1.trans (h.isCentred b hb).1.symm) (by simpa using e'.symm))
  exact ⟨z, hz, e, h1⟩

/-- **The direction of a line in a window**, from a curve `γ` that runs against the direction of
the ribbons, with speed `g` through the window, upwards if `σ = 1` and downwards if `σ = -1`. -/
theorem IsWindow.outward_eq (h : IsWindow T Δ Ω Z) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (hdir : ∀ z ∈ T.1, ∀ s, z.1 = γ s → ∃ x < (0 : ℝ), z.2.1 = x • deriv γ s) (hb : b ∈ Z.pts)
    {t g σ : ℝ} (hg : 0 < g) (hσ : σ = 1 ∨ σ = -1)
    (e : ∀ᶠ v in 𝓝 (0 : ℝ), γ (t + v / g) = Ω (1 / 2, b.1.2, 1 / 2 + σ * v)) :
    outward b.2.2.2 = -σ := by
  obtain ⟨z, hz, hzb, h1⟩ := h.exists_outward_pos hb
  have h2 := e.self_of_nhds
  simp only [zero_div, add_zero, mul_zero] at h2
  obtain ⟨x, hx, h3⟩ := hdir z hz t (hzb.trans h2.symm)
  obtain ⟨l, r, hr, hl⟩ := h.level
  have h4 : HasDerivAt (fun v => (γ (t + v / g)).2.2) ((1 / g) * (deriv γ t).2.2) 0 := by
    have h5 : HasDerivAt (fun v : ℝ => t + v / g) (1 / g) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const g).const_add t
    have h6 := HasDerivAt.scomp_of_eq (0 : ℝ) (hγ t).hasDerivAt h5 (by simp)
    exact h6.snd.snd
  have h5 : HasDerivAt (fun v : ℝ => l + r * (1 / 2 + σ * v)) (r * σ) 0 := by
    have h6 := ((((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add (1 / 2)).const_mul r).const_add l
    rwa [mul_one] at h6
  have h6 := h4.unique (h5.congr_of_eventuallyEq (e.mono fun v hv =>
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv).trans (hl _)))
  have h7 : (deriv γ t).2.2 = g * r * σ := by
    field_simp at h6
    linarith
  rw [h3] at h1
  simp only [Prod.smul_snd, smul_eq_mul, h7] at h1
  have h8 : outward b.2.2.2 * σ < 0 := by
    by_contra h9
    have := mul_nonpos_of_nonpos_of_nonneg hx.le
      (mul_nonneg (mul_nonneg hg.le hr.le) (not_lt.1 h9))
    linarith
  rcases hσ with rfl | rfl <;> cases hb2 : b.2.2.2 <;> simp [hb2, outward] at h8 ⊢ <;> linarith

/-- A line in a window on which the ribbons run down has the direction `false`. -/
theorem IsWindow.eq_false (h : IsWindow T Δ Ω Z) (hb : b ∈ Z.pts)
    (hT : ∀ z ∈ T.1, z.1 = Ω (1 / 2, b.1.2, 1 / 2) → z.2.1.2.2 < 0) : b.2.2.2 = false := by
  obtain ⟨z, hz, hzb, h1⟩ := h.exists_outward_pos hb
  by_contra h2
  rw [Bool.not_eq_false] at h2
  rw [h2, outward, if_pos rfl, one_mul] at h1
  exact h1.not_gt (hT z hz hzb)

end Kirby.DiskValue
