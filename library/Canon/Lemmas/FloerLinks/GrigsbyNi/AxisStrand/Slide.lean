/-
Sliding the complement of a vertical line to the thickened annulus.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.PushMap

/-!
# From the identity to the squash about a line

`slide a σ` moves the line `x = a`, `y = 0` to the line at `(1 - σ) a` and squashes the distance
from it and the height monotonically.  For `σ = 0` it is the identity, for `σ = 1` it is
`FloerLinks.GrigsbyNi.Braiding.squash`; for every `σ` in between it is an immersion off the line.

## Main definitions and results

* `FloerLinks.GrigsbyNi.slide`, `slide_zero`, `slide_one`.
* `FloerLinks.GrigsbyNi.slide_injective`, `slide_off_line`, `deriv_slide_comp_ne_zero`.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace FloerLinks.GrigsbyNi

open Braiding

/-- The factor of the horizontal coordinates at the distance `ρ` from the line. -/
def slideScale (σ ρ : ℝ) : ℝ := (1 - σ) + σ * ((1 + 2 * ρ) / ((1 + ρ) * ρ))

/-- The partly squashed point. -/
def slide (a σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p 0 - a) * slideScale σ (√((p 0 - a) ^ 2 + p 1 ^ 2)) + (1 - σ) * a,
    p 1 * slideScale σ (√((p 0 - a) ^ 2 + p 1 ^ 2)),
    (1 - σ) * p 2 + σ * (1 / 2 + arctan (p 2) / π)]

variable {a σ ρ : ℝ} {p q : EuclideanSpace ℝ (Fin 3)}

/-- At the start nothing moves. -/
theorem slide_zero : slide a 0 p = p := by
  ext i
  fin_cases i <;> simp [slide, slideScale]

/-- At the end the point is squashed. -/
theorem slide_one : slide a 1 p = squash a p := by
  ext i
  fin_cases i <;> simp [slide, slideScale, squash]

/-- The factor is positive. -/
theorem slideScale_pos (hσ : σ ∈ Icc (0 : ℝ) 1) (hρ : 0 < ρ) : 0 < slideScale σ ρ := by
  have h : 0 < (1 + 2 * ρ) / ((1 + ρ) * ρ) := by positivity
  rw [slideScale]
  rcases hσ.1.eq_or_lt with h0 | h0
  · simp [← h0]
  · have := mul_pos h0 h
    linarith [hσ.2]

/-- The new distance from the line. -/
theorem mul_slideScale (hρ : 0 < ρ) :
    ρ * slideScale σ ρ = (1 - σ) * ρ + σ * (2 - (1 + ρ)⁻¹) := by
  have h1 : (1 : ℝ) + ρ ≠ 0 := by linarith
  rw [slideScale]
  field_simp
  ring

/-- The new distance grows with the old one. -/
theorem mul_slideScale_lt (hσ : σ ∈ Icc (0 : ℝ) 1) {ρ' : ℝ} (hρ : 0 < ρ) (h : ρ < ρ') :
    ρ * slideScale σ ρ < ρ' * slideScale σ ρ' := by
  rw [mul_slideScale hρ, mul_slideScale (hρ.trans h)]
  have h1 : (1 + ρ')⁻¹ < (1 + ρ)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
  rcases hσ.1.eq_or_lt with h0 | h0
  · simp [← h0, h]
  · have := mul_lt_mul_of_pos_left h1 h0
    nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hσ.2)]

/-- The new height grows with the old one. -/
theorem slideHeight_strictMono (hσ : σ ∈ Icc (0 : ℝ) 1) :
    StrictMono fun z : ℝ => (1 - σ) * z + σ * (1 / 2 + arctan z / π) := by
  intro z z' h
  have h1 : arctan z / π < arctan z' / π :=
    div_lt_div_of_pos_right (arctan_strictMono h) pi_pos
  rcases hσ.1.eq_or_lt with h0 | h0
  · simp [← h0, h]
  · have := mul_lt_mul_of_pos_left h1 h0
    have := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hσ.2)
    simp only
    linarith

/-- The horizontal part of the image has the new distance. -/
theorem slide_distance (hσ : σ ∈ Icc (0 : ℝ) 1) (hp : 0 < (p 0 - a) ^ 2 + p 1 ^ 2) :
    √((slide a σ p 0 - (1 - σ) * a) ^ 2 + slide a σ p 1 ^ 2) =
      √((p 0 - a) ^ 2 + p 1 ^ 2) * slideScale σ (√((p 0 - a) ^ 2 + p 1 ^ 2)) := by
  set k := slideScale σ (√((p 0 - a) ^ 2 + p 1 ^ 2)) with hk
  have hk0 : 0 < k := slideScale_pos hσ (sqrt_pos.2 hp)
  have e : (slide a σ p 0 - (1 - σ) * a) ^ 2 + slide a σ p 1 ^ 2 =
      ((p 0 - a) ^ 2 + p 1 ^ 2) * k ^ 2 := by
    simp [slide, ← hk]
    ring
  rw [e, sqrt_mul hp.le, sqrt_sq hk0.le]

/-- Off the line the slide is injective. -/
theorem slide_injective (hσ : σ ∈ Icc (0 : ℝ) 1) (hp : 0 < (p 0 - a) ^ 2 + p 1 ^ 2)
    (hq : 0 < (q 0 - a) ^ 2 + q 1 ^ 2) (h : slide a σ p = slide a σ q) : p = q := by
  have hd := slide_distance hσ hp
  rw [h, slide_distance hσ hq] at hd
  set ρ := √((p 0 - a) ^ 2 + p 1 ^ 2) with hρ
  set ρ' := √((q 0 - a) ^ 2 + q 1 ^ 2) with hρ'
  have hρ0 : 0 < ρ := sqrt_pos.2 hp
  have hρ0' : 0 < ρ' := sqrt_pos.2 hq
  have he : ρ = ρ' := by
    rcases lt_trichotomy ρ ρ' with h1 | h1 | h1
    · exact absurd hd.symm (mul_slideScale_lt hσ hρ0 h1).ne
    · exact h1
    · exact absurd hd (mul_slideScale_lt hσ hρ0' h1).ne
  have hk := (slideScale_pos hσ hρ0).ne'
  have hi := fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  simp only [slide, ← hρ, ← hρ', ← he, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, add_left_inj, mul_eq_mul_right_iff, hk, or_false, sub_left_inj] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact (slideHeight_strictMono hσ).injective h2

/-- The image misses the moved line. -/
theorem slide_off_line (hσ : σ ∈ Icc (0 : ℝ) 1) (hp : 0 < (p 0 - a) ^ 2 + p 1 ^ 2) :
    0 < (slide a σ p 0 - (1 - σ) * a) ^ 2 + slide a σ p 1 ^ 2 := by
  rw [← sqrt_pos, slide_distance hσ hp]
  exact mul_pos (sqrt_pos.2 hp) (slideScale_pos hσ (sqrt_pos.2 hp))

/-- The slide depends smoothly on the parameter and the point. -/
theorem contDiff_slide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {fs : E → ℝ}
    {fp : E → EuclideanSpace ℝ (Fin 3)} (hs : ContDiff ℝ ∞ fs) (hfp : ContDiff ℝ ∞ fp)
    (h : ∀ v, 0 < (fp v 0 - a) ^ 2 + fp v 1 ^ 2) :
    ContDiff ℝ ∞ fun v => slide a (fs v) (fp v) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun v => fp v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hfp
  have hρ : ContDiff ℝ ∞ fun v => √((fp v 0 - a) ^ 2 + fp v 1 ^ 2) :=
    ((((hc 0).sub contDiff_const).pow 2).add ((hc 1).pow 2)).sqrt fun v => (h v).ne'
  have hρ0 : ∀ v, 0 < √((fp v 0 - a) ^ 2 + fp v 1 ^ 2) := fun v => sqrt_pos.2 (h v)
  have hk : ContDiff ℝ ∞ fun v => slideScale (fs v) (√((fp v 0 - a) ^ 2 + fp v 1 ^ 2)) :=
    (contDiff_const.sub hs).add (hs.mul ((contDiff_const.add (contDiff_const.mul hρ)).div
      ((contDiff_const.add hρ).mul hρ) fun v =>
        (mul_pos (by linarith [hρ0 v]) (hρ0 v)).ne'))
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp only [slide, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
  · exact (((hc 0).sub contDiff_const).mul hk).add
      ((contDiff_const.sub hs).mul contDiff_const)
  · exact (hc 1).mul hk
  · exact ((contDiff_const.sub hs).mul (hc 2)).add (hs.mul (contDiff_const.add
      ((contDiff_arctan.comp (hc 2)).div_const _)))

/-- The image of an immersed curve off the line is immersed. -/
theorem deriv_slide_comp_ne_zero (hσ : σ ∈ Icc (0 : ℝ) 1) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (h : ∀ s, 0 < (γ s 0 - a) ^ 2 + γ s 1 ^ 2) {t : ℝ}
    (hd : deriv γ t ≠ 0) : deriv (fun s => slide a σ (γ s)) t ≠ 0 := by
  intro hzero
  have hS : HasDerivAt (fun s => slide a σ (γ s)) 0 t :=
    hzero ▸ (((contDiff_slide (fs := fun _ => σ) contDiff_const hγ h).differentiable
      (by simp)) t).hasDerivAt
  have hG := ((hγ.differentiable (by simp)) t).hasDerivAt
  set v := deriv γ t with hv
  have hc : ∀ i, HasDerivAt (fun s => γ s i) (v i) t := fun i =>
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hG
  have hs : ∀ i, HasDerivAt (fun s => slide a σ (γ s) i) 0 t := fun i => by
    have h0 := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hS
    rw [map_zero] at h0
    exact h0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ, ρ = fun s => √((γ s 0 - a) ^ 2 + γ s 1 ^ 2) := ⟨_, rfl⟩
  have hρ0 : ∀ s, 0 < ρ s := fun s => by rw [hρdef]; exact sqrt_pos.2 (h s)
  obtain ⟨r, hr⟩ : ∃ r, HasDerivAt ρ r t := by
    rw [hρdef]
    exact ⟨_, ((((hc 0).sub_const a).pow 2).add ((hc 1).pow 2)).sqrt (h t).ne'⟩
  have hslope : 0 < (1 - σ) + σ * ((1 + ρ t) ^ 2)⁻¹ := by
    have h1 : 0 < ((1 + ρ t) ^ 2)⁻¹ := by have := hρ0 t; positivity
    rcases hσ.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · linarith [mul_pos h0 h1, hσ.2]
  -- the distance does not change
  have hD : HasDerivAt (fun s => ρ s * slideScale σ (ρ s)) 0 t := by
    have e : (fun s => ρ s * slideScale σ (ρ s)) =
        fun s => √((slide a σ (γ s) 0 - (1 - σ) * a) ^ 2 + slide a σ (γ s) 1 ^ 2) :=
      funext fun s => by rw [slide_distance hσ (h s), hρdef]
    rw [e]
    simpa using ((((hs 0).sub_const ((1 - σ) * a)).pow 2).add ((hs 1).pow 2)).sqrt
      (slide_off_line hσ (h t)).ne'
  have hD' : HasDerivAt (fun s => (1 - σ) * ρ s + σ * (2 - (1 + ρ s)⁻¹))
      ((1 - σ) * r + σ * -(-r / (1 + ρ t) ^ 2)) t :=
    (hr.const_mul _).add ((((hr.const_add 1).inv (by linarith [hρ0 t])).const_sub 2).const_mul _)
  have hr0 : r = 0 := by
    have := hD.unique (hD'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => mul_slideScale (hρ0 s)))
    have h2 : r * ((1 - σ) + σ * ((1 + ρ t) ^ 2)⁻¹) = 0 := by rw [this]; ring
    exact (mul_eq_zero.1 h2).resolve_right hslope.ne'
  subst hr0
  -- so the factor does not change
  have hk : HasDerivAt (fun s => slideScale σ (ρ s)) 0 t := by
    have hρt := hρ0 t
    have := (((hr.const_mul 2).const_add 1).div ((hr.const_add 1).mul hr)
      (mul_ne_zero (by linarith) hρt.ne')).const_mul σ |>.const_add (1 - σ)
    simpa [slideScale] using this
  have hks : slideScale σ (ρ t) ≠ 0 := (slideScale_pos hσ (hρ0 t)).ne'
  have e0 := (hs 0).unique
    (((((hc 0).sub_const a).mul hk).add_const ((1 - σ) * a)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [slide, hρdef]))
  have e1 := (hs 1).unique (((hc 1).mul hk).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [slide, hρdef]))
  have e2 := (hs 2).unique ((((hc 2).const_mul (1 - σ)).add
    ((((hc 2).arctan).div_const π).const_add (1 / 2) |>.const_mul σ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [slide]))
  simp only [mul_zero, add_zero] at e0 e1
  apply hd
  have hheight : 0 < (1 - σ) + σ * (1 / (1 + γ t 2 ^ 2) / π) := by
    have h1 : 0 < 1 / (1 + γ t 2 ^ 2) / π := by positivity
    rcases hσ.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · linarith [mul_pos h0 h1, hσ.2]
  ext i
  fin_cases i
  · simpa [hks] using e0.symm
  · simpa [hks] using e1.symm
  · have h2 : v 2 * ((1 - σ) + σ * (1 / (1 + γ t 2 ^ 2) / π)) = 0 := by rw [e2]; ring
    simpa using (mul_eq_zero.1 h2).resolve_right hheight.ne'

end FloerLinks.GrigsbyNi
