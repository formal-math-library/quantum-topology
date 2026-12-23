/-
The coordinates of the upper sheet in which the handle slide is drawn.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.Hexagon
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideCurves
import Canon.Manifold3.Handlebody

/-!
# The sheet of a handle slide

The map `HandleCalculus.DiagramModels.pantsPoint` carries the plane onto the open unit disc, with
inverse `HandleCalculus.DiagramModels.unPants`, and carries the plane without the open discs of
radius `1/4` about `0` and `1` into the part of the disc where the profile of genus two is
positive.  It commutes with the reflection in the real axis.

## Main results

* `HandleCalculus.DiagramModels.profile_pantsPoint_pos`: the profile is positive there.
* `HandleCalculus.DiagramModels.exists_slide_circle`: every curve of either system is the image of
  a circle about `0` or `1` in the disc with two holes.
-/

open Set Metric
open scoped ComplexConjugate

noncomputable section

namespace HandleCalculus.DiagramModels

open Surface Surface.StandardModel

/-- The inverse of `pantsPoint` on the open unit disc. -/
def unPants (p : ℂ) : ℂ :=
  1 / 2 + (10 / 13 : ℂ) * p / √(1 - Complex.normSq p)

/-- The real part of a point of the disc under a point of the plane. -/
theorem pantsPoint_re (v : ℂ) :
    (pantsPoint v).re = 13 / 10 * (v.re - 1 / 2) /
      √(1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2)) := by
  rw [pantsPoint, Complex.div_ofReal_re]
  congr 2
  · simp [Complex.mul_re]
  · congr 1
    simp [Complex.normSq_apply]
    ring

/-- The imaginary part of a point of the disc under a point of the plane. -/
theorem pantsPoint_im (v : ℂ) :
    (pantsPoint v).im = 13 / 10 * v.im /
      √(1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2)) := by
  rw [pantsPoint, Complex.div_ofReal_im]
  congr 2
  · simp [Complex.mul_im]
  · congr 1
    simp [Complex.normSq_apply]
    ring

/-- The image is in the open disc, and the root in the inverse is the inverse root. -/
theorem normSq_pantsPoint (v : ℂ) :
    1 - Complex.normSq (pantsPoint v) =
      (1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2))⁻¹ := by
  have h : 0 < 1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2) := by positivity
  rw [Complex.normSq_apply, pantsPoint_re, pantsPoint_im, div_mul_div_comm, div_mul_div_comm,
    Real.mul_self_sqrt h.le]
  field_simp
  ring

/-- The image is in the open unit disc. -/
theorem normSq_pantsPoint_lt_one (v : ℂ) : Complex.normSq (pantsPoint v) < 1 := by
  have h := normSq_pantsPoint v
  have : 0 < (1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2))⁻¹ := by positivity
  linarith

/-- `unPants` is a left inverse of `pantsPoint`. -/
theorem unPants_pantsPoint (v : ℂ) : unPants (pantsPoint v) = v := by
  have h : 0 < 1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2) := by positivity
  rw [unPants, normSq_pantsPoint, Real.sqrt_inv]
  apply Complex.ext
  · rw [Complex.add_re, Complex.div_ofReal_re]
    simp [Complex.mul_re, pantsPoint_re, pantsPoint_im]
    field_simp
    ring
  · rw [Complex.add_im, Complex.div_ofReal_im]
    simp [Complex.mul_im, pantsPoint_re, pantsPoint_im]
    field_simp

/-- `unPants` is a right inverse of `pantsPoint` on the open disc. -/
theorem pantsPoint_unPants {p : ℂ} (hp : Complex.normSq p < 1) : pantsPoint (unPants p) = p := by
  have h : 0 < 1 - Complex.normSq p := by linarith
  have hs : ((√(1 - Complex.normSq p) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 h).ne'
  have e : (13 / 10 : ℂ) * (unPants p - 1 / 2) = p / √(1 - Complex.normSq p) := by
    rw [unPants]
    field_simp
    ring
  have h1 : 1 + Complex.normSq p / (1 - Complex.normSq p) = (1 - Complex.normSq p)⁻¹ := by
    field_simp
    ring
  rw [pantsPoint, e, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt h.le, h1,
    Real.sqrt_inv, Complex.ofReal_inv]
  field_simp

/-- Different points of the plane lie under different points of the disc. -/
theorem injective_pantsPoint : Function.Injective pantsPoint :=
  Function.LeftInverse.injective unPants_pantsPoint

/-- The map commutes with the reflection in the axis. -/
theorem pantsPoint_conj (v : ℂ) : pantsPoint (conj v) = conj (pantsPoint v) := by
  apply Complex.ext
  · rw [pantsPoint_re, Complex.conj_re, Complex.conj_re, Complex.conj_im, pantsPoint_re, neg_sq]
  · rw [pantsPoint_im, Complex.conj_im, Complex.conj_re, Complex.conj_im, pantsPoint_im, neg_sq]
    ring

/-- The map keeps the upper half plane. -/
theorem pantsPoint_im_nonneg_iff {v : ℂ} : 0 ≤ (pantsPoint v).im ↔ 0 ≤ v.im := by
  rw [pantsPoint_im, le_div_iff₀ (by positivity), zero_mul]
  constructor <;> intro h <;> linarith

/-- The map is continuous. -/
theorem continuous_pantsPoint : Continuous pantsPoint := by
  have : (fun v => pantsPoint v) = fun v : ℂ => (13 / 10 : ℂ) * (v - 1 / 2) *
      ((√(1 + Complex.normSq ((13 / 10 : ℂ) * (v - 1 / 2))))⁻¹ : ℝ) := by
    funext v
    rw [pantsPoint, Complex.ofReal_inv, div_eq_mul_inv]
  show Continuous fun v => pantsPoint v
  rw [this]
  refine (continuous_const.mul (continuous_id.sub continuous_const)).mul
    (Complex.continuous_ofReal.comp (Continuous.inv₀ ?_ fun v => ?_))
  · fun_prop
  · exact (Real.sqrt_pos.2 (lt_add_of_pos_of_le one_pos (Complex.normSq_nonneg _))).ne'

/-- A point of the hole about `1/2` comes from the disc of radius `1/4` about `1`. -/
theorem hole_preimage {x N : ℝ} (hN : N ≤ x - 2 / 9) (h1 : 1 / 3 ≤ x)
    (h2 : x ≤ 2 / 3) :
    N - 13 / 10 * x * √(1 - N) + 507 / 1600 * (1 - N) < 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - N by linarith)
  have hlhs : N + 507 / 1600 * (1 - N) ≤ 1093 / 1600 * x + 26413 / 160000 := by linarith
  have hrhs : √(11 / 9 - x) ≤ √(1 - N) := Real.sqrt_le_sqrt (by linarith)
  have hs' := Real.sq_sqrt (show (0 : ℝ) ≤ 11 / 9 - x by linarith)
  have key : 1093 / 1600 * x + 26413 / 160000 < 13 / 10 * x * √(11 / 9 - x) := by
    by_contra hc
    have := pow_le_pow_left₀ (by positivity) (not_lt.1 hc) 2
    rw [mul_pow, hs'] at this
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (show (0 : ℝ) ≤ x by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hrhs (show 0 ≤ 13 / 10 * x by linarith)]

/-- **Away from the two discs the profile is positive.** -/
theorem profile_pantsPoint_pos {v : ℂ} (h₀ : 1 / 4 ≤ ‖v‖) (h₁ : 1 / 4 ≤ ‖v - 1‖) :
    0 < profile 2 (pantsPoint v).re (pantsPoint v).im := by
  have hlt := normSq_pantsPoint_lt_one v
  have hinv := unPants_pantsPoint v
  rw [Complex.normSq_apply] at hlt
  set x := (pantsPoint v).re
  set y := (pantsPoint v).im
  set s := √(1 - Complex.normSq (pantsPoint v)) with hsdef
  have hN : Complex.normSq (pantsPoint v) = x * x + y * y := Complex.normSq_apply _
  have hspos : 0 < s := Real.sqrt_pos.2 (by rw [hN]; linarith)
  have hs2 : s ^ 2 = 1 - (x ^ 2 + y ^ 2) := by
    rw [hsdef, Real.sq_sqrt (by rw [hN]; linarith), hN]
    ring
  have hv1 : v.re = 1 / 2 + 10 / 13 * x / s := by
    conv_lhs => rw [← hinv]
    rw [unPants, Complex.add_re, Complex.div_ofReal_re]
    simp [Complex.mul_re, x, s]
  have hv2 : v.im = 10 / 13 * y / s := by
    conv_lhs => rw [← hinv]
    rw [unPants, Complex.add_im, Complex.div_ofReal_im]
    simp [Complex.mul_im, y, s]
  have hpos : ∀ σ : ℝ, σ ^ 2 = 1 → 1 / 16 ≤ (v.re - (1 + σ) / 2) ^ 2 + v.im ^ 2 →
      0 < (x - σ / 2) ^ 2 + y ^ 2 - 1 / 36 := by
    intro σ hσ hd
    by_contra hc
    have hN' : x ^ 2 + y ^ 2 ≤ σ * x - 2 / 9 := by nlinarith [not_lt.1 hc]
    obtain ⟨hl, hu⟩ := abs_le_of_sq_le_sq' (show (σ * x - 1 / 2) ^ 2 ≤ (1 / 6) ^ 2 by
      nlinarith [sq_nonneg y, not_lt.1 hc]) (by norm_num)
    have key := hole_preimage hN' (by linarith) (by linarith)
    rw [← hs2, Real.sqrt_sq hspos.le] at key
    have he : (v.re - (1 + σ) / 2) ^ 2 + v.im ^ 2 - 1 / 16 =
        100 / 169 / s ^ 2 * ((x ^ 2 + y ^ 2) - 13 / 10 * (σ * x) * s + 507 / 1600 * s ^ 2) := by
      have h4 : (v.re - (1 + σ) / 2) ^ 2 =
          (10 / 13 * x / s) ^ 2 - σ * (10 / 13 * x / s) + 1 / 4 := by
        rw [hv1]
        linear_combination hσ / 4
      rw [h4, hv2]
      field_simp
      ring
    have : 100 / 169 / s ^ 2 *
        ((x ^ 2 + y ^ 2) - 13 / 10 * (σ * x) * s + 507 / 1600 * s ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) key
    linarith
  have hsq : ∀ a : ℝ, 1 / 4 ≤ ‖v - a‖ → 1 / 16 ≤ (v.re - a) ^ 2 + v.im ^ 2 := fun a ha => by
    have := pow_le_pow_left₀ (by norm_num) ha 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at this
    linarith
  have hb := hpos 1 (one_pow 2) (by simpa using hsq 1 (by simpa using h₁))
  have ha := hpos (-1) (by norm_num) (by simpa using hsq 0 (by simpa using h₀))
  have hu : 0 < 1 - x ^ 2 - y ^ 2 := by nlinarith
  rw [profile_two_eq]
  exact mul_pos hu (mul_pos (by linarith) hb)

/-- The disc with two holes goes into the part of positive profile. -/
theorem profile_pos_of_mem_discWithHoles {v : ℂ} (hv : v ∈ Manifold3.discWithHoles 2) :
    0 < profile 2 (pantsPoint v).re (pantsPoint v).im :=
  profile_pantsPoint_pos (by simpa using hv.2 0 (by norm_num)) (by simpa using hv.2 1 (by norm_num))

/-- Where the profile is not negative, `pantsSheet` is the upper sheet. -/
theorem pantsSheet_val {v : ℂ} (h : 0 ≤ profile 2 (pantsPoint v).re (pantsPoint v).im) :
    ((pantsSheet v : standard 2) : EuclideanSpace ℝ (Fin 3)) = sheet 2 1 (pantsPoint v) := by
  rw [pantsSheet, dif_pos h]
  simp [sheet]

/-- `pantsSheet` is injective on the disc with two holes. -/
theorem injOn_pantsSheet : InjOn pantsSheet (Manifold3.discWithHoles 2) := fun v hv w hw e => by
  have h := congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3))) e
  simp only [pantsSheet_val (profile_pos_of_mem_discWithHoles hv).le,
    pantsSheet_val (profile_pos_of_mem_discWithHoles hw).le] at h
  refine injective_pantsPoint (Complex.ext ?_ ?_)
  · simpa [sheet] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  · simpa [sheet] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h

/-- A circle about `0` or `1` of the radii of the slide lies in the disc with two holes. -/
theorem circle_mem_discWithHoles {k : Fin 2} {r : ℝ}
    (hr : r ∈ Icc (1 / 4 : ℝ) (3 / 10) ∨ (k = 0 ∧ r = 3)) (u : Circle) :
    ((k : ℕ) : ℂ) + (r : ℂ) * u ∈ Manifold3.discWithHoles 2 := by
  have hn : 1 / 4 ≤ r ∧ r ≤ 3 := by
    rcases hr with h | ⟨-, rfl⟩
    exacts [⟨h.1, by linarith [h.2]⟩, by norm_num]
  have hru : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (by linarith [hn.1])]
  refine ⟨?_, fun l hl => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [hru, Complex.norm_natCast]
    push_cast
    rcases hr with h | ⟨rfl, rfl⟩
    · have : (k : ℕ) ≤ 1 := Nat.le_of_lt_succ k.2
      have : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
      linarith [h.2]
    · norm_num
  · obtain rfl | hne := eq_or_ne l (k : ℕ)
    · rw [add_sub_cancel_left, hru]
      exact hn.1
    · have hd : ‖((k : ℕ) : ℂ) - (l : ℂ)‖ = 1 := by
        fin_cases k <;> interval_cases l <;> simp_all
      have h' := abs_norm_sub_norm_le ((r : ℂ) * u) ((l : ℂ) - ((k : ℕ) : ℂ))
      rw [hru, norm_sub_rev (l : ℂ), hd,
        show (r : ℂ) * u - ((l : ℂ) - (k : ℕ)) = ((k : ℕ) : ℂ) + (r : ℂ) * u - l by ring] at h'
      obtain ⟨hlo, hhi⟩ := abs_le.1 h'
      rcases hr with h | ⟨-, rfl⟩
      · linarith [h.2]
      · linarith

/-- **Every curve of either system is the image of a circle about `0` or `1`.** -/
theorem exists_slide_circle {γ : Fin 3 → Fin 2 → Circle → standard 2}
    (hγ : γ = slideCurve ∨ γ = slidCurve) (c : Fin 3) (i : Fin 2) :
    ∃ (k : Fin 2) (r : ℝ), (r ∈ Icc (1 / 4 : ℝ) (3 / 10) ∨ (k = 0 ∧ r = 3)) ∧
      γ c i = fun u : Circle => pantsSheet (((k : ℕ) : ℂ) + (r : ℂ) * u) := by
  have hc : ((c : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ c.2
  have hplain : (1 / 4 + (c : ℕ) / 100 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 10) :=
    ⟨by linarith [(Nat.cast_nonneg (c : ℕ) : (0 : ℝ) ≤ _)], by linarith⟩
  rcases hγ with rfl | rfl
  · exact ⟨i, _, Or.inl hplain, rfl⟩
  · by_cases h : c = 0 ∧ i = 0
    · refine ⟨0, 3, Or.inr ⟨rfl, rfl⟩, funext fun u => ?_⟩
      simp only [slidCurve, if_pos h, Fin.val_zero, Nat.cast_zero, zero_add]
      norm_num
    · exact ⟨i, _, Or.inl hplain, by funext u; rw [slidCurve, if_neg h]; rfl⟩

/-- **Two different curves of one system are disjoint**, of the same colour or not. -/
theorem disjoint_slide {γ : Fin 3 → Fin 2 → Circle → standard 2}
    (hγ : γ = slideCurve ∨ γ = slidCurve) {c c' : Fin 3} {i i' : Fin 2}
    (hne : c ≠ c' ∨ i ≠ i') : Disjoint (range (γ c i)) (range (γ c' i')) := by
  have hdata : ∀ (c : Fin 3) (i : Fin 2), ∃ (k : Fin 2) (r : ℝ),
      γ c i = (fun u : Circle => pantsSheet (((k : ℕ) : ℂ) + (r : ℂ) * u)) ∧
        ((k = i ∧ r = 1 / 4 + (c : ℕ) / 100) ∨ (k = 0 ∧ r = 3 ∧ c = 0 ∧ i = 0)) := fun c i => by
    rcases hγ with rfl | rfl
    · exact ⟨i, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases h : c = 0 ∧ i = 0
      · exact ⟨0, 3, by funext u; simp [slidCurve, h], Or.inr ⟨rfl, rfl, h⟩⟩
      · exact ⟨i, _, by funext u; rw [slidCurve, if_neg h]; rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hsmall : ∀ c : Fin 3, (1 / 4 + (c : ℕ) / 100 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 10) := fun c =>
    ⟨by linarith [(Nat.cast_nonneg (c : ℕ) : (0 : ℝ) ≤ _)], by
      have : ((c : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ c.2
      linarith⟩
  obtain ⟨k, r, e, hr⟩ := hdata c i
  obtain ⟨k', r', e', hr'⟩ := hdata c' i'
  have hm : r ∈ Icc (1 / 4 : ℝ) (3 / 10) ∨ (k = 0 ∧ r = 3) :=
    hr.imp (fun ⟨_, h⟩ => h ▸ hsmall c) fun ⟨hk, h, _⟩ => ⟨hk, h⟩
  have hm' : r' ∈ Icc (1 / 4 : ℝ) (3 / 10) ∨ (k' = 0 ∧ r' = 3) :=
    hr'.imp (fun ⟨_, h⟩ => h ▸ hsmall c') fun ⟨hk, h, _⟩ => ⟨hk, h⟩
  rw [disjoint_left, e, e']
  rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
  have hv := injOn_pantsSheet (circle_mem_discWithHoles hm' u') (circle_mem_discWithHoles hm u) hu'
  have hru : ∀ {s : ℝ}, 1 / 4 ≤ s → ∀ w : Circle, ‖(s : ℂ) * (w : ℂ)‖ = s := fun {s} hs w => by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (by linarith)]
  have hge : 1 / 4 ≤ r ∧ 1 / 4 ≤ r' :=
    ⟨by rcases hm with h | ⟨-, h⟩ <;> [exact h.1; linarith],
      by rcases hm' with h | ⟨-, h⟩ <;> [exact h.1; linarith]⟩
  by_cases hkk : k = k'
  · subst hkk
    have hrr : r = r' := by
      have := congrArg (‖·‖) (add_left_cancel hv)
      simpa only [hru hge.1, hru hge.2] using this.symm
    rcases hr with ⟨hk, hr⟩ | ⟨-, hr, hc, hi⟩ <;> rcases hr' with ⟨hk', hr'⟩ | ⟨-, hr', hc', hi'⟩
    · have : ((c : ℕ) : ℝ) = (c' : ℕ) := by linarith
      rcases hne with h | h
      exacts [h (Fin.ext (by exact_mod_cast this)), h (hk.symm.trans hk')]
    · linarith [(hsmall c).2]
    · linarith [(hsmall c').2]
    · rcases hne with h | h
      exacts [h (hc.trans hc'.symm), h (hi.trans hi'.symm)]
  · have hd : ‖((k' : ℕ) : ℂ) - ((k : ℕ) : ℂ)‖ = 1 := by
      fin_cases k <;> fin_cases k' <;> simp_all
    have h1 : ((k' : ℕ) : ℂ) - ((k : ℕ) : ℂ) = (r : ℂ) * u - (r' : ℂ) * u' := by
      linear_combination hv
    have hle := norm_sub_le ((r : ℂ) * u) ((r' : ℂ) * u')
    have hge' := abs_norm_sub_norm_le ((r : ℂ) * u) ((r' : ℂ) * u')
    rw [← h1, hd, hru hge.1, hru hge.2] at hle hge'
    obtain ⟨hlo, hhi⟩ := abs_le.1 hge'
    rcases hm with h | ⟨rfl, rfl⟩ <;> rcases hm' with h' | ⟨rfl, rfl⟩
    · linarith [h.2, h'.2]
    · linarith [h.2]
    · linarith [h'.2]
    · exact hkk rfl

end HandleCalculus.DiagramModels

end
