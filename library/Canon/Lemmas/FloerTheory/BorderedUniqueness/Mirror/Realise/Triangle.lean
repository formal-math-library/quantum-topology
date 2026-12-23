/-
Polar coordinates on the region of a triangle at a crossing.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Charts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Discs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Triangles

The three big squares of a triangle unfold onto the square `(0, 4)²`, the square of one corner
staying where it is and the other two becoming trapezia.  Along the rays from that corner this
square is the image of the unit square, polar near the corner.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.foldSquare`: the square `(0, 4)²` onto the triangle.
* `FloerTheory.BorderedUniqueness.Realise.rayPoint`: the unit square along the rays.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.exists_polar_square`: the coordinates.
-/

noncomputable section

open Set Function Equiv Metric Complex HeegaardFloer Topology Filter
open scoped Real

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The square `(0, 4)²` onto the three big squares of a triangle. -/
def foldSquare (ν σ : Perm (Fin m × ZMod 4)) (d : Fin m × ZMod 4) (Z : ℂ) :
    (squares ν σ).Space :=
  if Z.re ≤ 2 ∧ Z.im ≤ 2 then bigPt ν σ d Z
  else if Z.im ≤ Z.re then
    bigPt ν σ (ν d) (((2 * Z.im / Z.re : ℝ) : ℂ) + ((4 - Z.re : ℝ) : ℂ) * I)
  else bigPt ν σ (ν (ν d)) (((4 - Z.im : ℝ) : ℂ) + ((2 * Z.re / Z.im : ℝ) : ℂ) * I)

/-- The open square `(0, 4)²`. -/
def openFold : Set ℂ :=
  {Z | Z.re ∈ Ioo (0 : ℝ) 4 ∧ Z.im ∈ Ioo (0 : ℝ) 4}

/-- The point of the square `(0, 4)²` at the proportions `s` of the right angle, from above, and
`t` of the ray, polar up to `3/4`. -/
def rayPoint (s t : ℝ) : ℂ :=
  ((min t (3 / 4) / 4 + max 0 (t - 3 / 4) * 4 *
    (4 / max (Real.cos ((1 - s) * (π / 2))) (Real.sin ((1 - s) * (π / 2))) - 3 / 16) : ℝ) : ℂ) *
    Complex.exp ((((1 - s) * (π / 2) : ℝ) : ℂ) * I)

theorem angle_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < Real.cos ((1 - s) * (π / 2)) ∧ 0 < Real.sin ((1 - s) * (π / 2)) := by
  have := Real.pi_pos
  have h1 : 0 < (1 - s) * (π / 2) := mul_pos (by linarith [hs.2]) (by positivity)
  have h2 : (1 - s) * (π / 2) < π / 2 := by nlinarith [hs.1]
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩,
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)⟩

/-- The rays carry the unit square onto the square `(0, 4)²` once. -/
theorem rayPoint_spec : ContinuousOn (fun x : ℝ × ℝ => rayPoint x.1 x.2) (Ioo 0 1 ×ˢ Ioo 0 1) ∧
    InjOn (fun x : ℝ × ℝ => rayPoint x.1 x.2) (Ioo 0 1 ×ˢ Ioo 0 1) ∧
    (fun x : ℝ × ℝ => rayPoint x.1 x.2) '' (Ioo 0 1 ×ˢ Ioo 0 1) = openFold ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      (t ≤ 3 / 4 →
        rayPoint s t = ((t / 4 : ℝ) : ℂ) * Complex.exp ((((1 - s) * (π / 2) : ℝ) : ℂ) * I)) ∧
      (3 / 4 < t → 3 / 16 < ‖rayPoint s t‖) := by
  -- the function along one ray
  set G : ℝ → ℝ → ℝ := fun M t =>
    min t (3 / 4) / 4 + max 0 (t - 3 / 4) * 4 * (4 / M - 3 / 16) with hG
  have hlow : ∀ M t, t ≤ 3 / 4 → G M t = t / 4 := fun M t ht => by
    simp [G, min_eq_left ht, max_eq_left (show t - 3 / 4 ≤ 0 by linarith)]
  have hhigh : ∀ M t, 3 / 4 ≤ t → G M t = 3 / 16 + (4 * t - 3) * (4 / M - 3 / 16) := fun M t ht => by
    simp only [G, min_eq_right ht, max_eq_right (show 0 ≤ t - 3 / 4 by linarith)]
    ring
  have hM : ∀ {M : ℝ}, 0 < M → M ≤ 1 → 0 < 4 / M - 3 / 16 := fun h h1 => by
    have := le_div_self (by norm_num : (0 : ℝ) ≤ 4) h h1
    linarith
  have hmono : ∀ {M : ℝ}, 0 < M → M ≤ 1 → StrictMono (G M) := fun {M} h h1 t u htu => by
    rcases le_or_gt u (3 / 4) with hu | hu
    · rw [hlow M t (by linarith), hlow M u hu]
      linarith
    rw [hhigh M u hu.le]
    rcases le_or_gt t (3 / 4) with ht | ht
    · rw [hlow M t ht]
      nlinarith [mul_pos (show 0 < 4 * u - 3 by linarith) (hM h h1)]
    · rw [hhigh M t ht.le]
      nlinarith [mul_pos (show 0 < u - t by linarith) (hM h h1)]
  set θ : ℝ → ℝ := fun s => (1 - s) * (π / 2) with hθ
  set M : ℝ → ℝ := fun s => max (Real.cos (θ s)) (Real.sin (θ s))
  have hMs : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < M s ∧ M s ≤ 1 := fun s hs =>
    ⟨lt_max_of_lt_left (angle_pos hs).1, max_le (Real.cos_le_one _) (Real.sin_le_one _)⟩
  have heq : ∀ s t, rayPoint s t = (G (M s) t : ℂ) * Complex.exp ((θ s : ℂ) * I) := fun s t => rfl
  have hnorm : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖rayPoint s t‖ = G (M s) t ∧ 0 < G (M s) t ∧ G (M s) t * M s < 4 := fun s hs t ht => by
    obtain ⟨h0, h1⟩ := hMs s hs
    have ha := hmono h0 h1 ht.1
    have hb := hmono h0 h1 ht.2
    rw [hlow _ 0 (by norm_num), zero_div] at ha
    rw [hhigh _ 1 (by norm_num)] at hb
    refine ⟨?_, ha, ?_⟩
    · rw [heq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ha.le]
    · have e : (4 / M s) * M s = 4 := by field_simp
      nlinarith
  have hcoord : ∀ s t, (rayPoint s t).re = G (M s) t * Real.cos (θ s) ∧
      (rayPoint s t).im = G (M s) t * Real.sin (θ s) := fun s t => by
    rw [heq, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, fun s hs t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hne : ∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, M x.1 ≠ 0 := fun x hx =>
      (hMs x.1 hx.1).1.ne'
    unfold rayPoint
    refine ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_) (Continuous.continuousOn ?_)
    · refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (ContinuousOn.mul
        (Continuous.continuousOn (by fun_prop)) (ContinuousOn.sub (ContinuousOn.div
          continuousOn_const (Continuous.continuousOn (by fun_prop)) hne) continuousOn_const))
    · fun_prop
  · rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ e
    simp only at e hs ht hs' ht'
    have hn := congrArg (‖·‖) e
    simp only [(hnorm s hs t ht).1, (hnorm s' hs' t' ht').1] at hn
    have hr := (hcoord s t).1.symm.trans ((congrArg re e).trans (hcoord s' t').1)
    rw [hn] at hr
    have hc := mul_left_cancel₀ (hnorm s' hs' t' ht').2.1.ne' hr
    have hpi : ∀ s ∈ Ioo (0 : ℝ) 1, θ s ∈ Icc 0 π := fun s hs => by
      have := Real.pi_pos
      simp only [θ]
      constructor <;> nlinarith [hs.1, hs.2]
    have hθe := Real.injOn_cos (hpi s hs) (hpi s' hs') hc
    obtain rfl : s = s' := by
      simp only [θ, mul_eq_mul_right_iff, sub_right_inj] at hθe
      exact hθe.resolve_right (by positivity)
    exact Prod.ext rfl ((hmono (hMs s hs).1 (hMs s hs).2).injective hn)
  · refine subset_antisymm ?_ fun Z hZ => ?_
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      obtain ⟨hc, hsn⟩ := angle_pos hs
      obtain ⟨-, hpos, hlt⟩ := hnorm s hs t ht
      obtain ⟨hre, him⟩ := hcoord s t
      refine ⟨⟨hre ▸ mul_pos hpos hc, hre ▸ lt_of_le_of_lt ?_ hlt⟩,
        him ▸ mul_pos hpos hsn, him ▸ lt_of_le_of_lt ?_ hlt⟩
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hpos.le
      · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hpos.le
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hZ
      set a := arg Z
      have ha : a < π / 2 :=
        lt_of_le_of_ne (arg_le_pi_div_two_iff.2 (Or.inl h1.le)) fun e => by
          linarith [(arg_eq_pi_div_two_iff.1 e).1]
      have ha' : 0 < a := lt_of_le_of_ne (arg_nonneg_iff.2 h3.le) fun e => by
        linarith [(arg_eq_zero_iff.1 e.symm).2]
      set s := 1 - a / (π / 2)
      have hs : s ∈ Ioo (0 : ℝ) 1 := by
        have : 0 < a / (π / 2) := div_pos ha' (by positivity)
        have : a / (π / 2) < 1 := (div_lt_one (by positivity)).2 ha
        constructor <;> simp only [s] <;> linarith
      have hθs : θ s = a := by simp only [θ, s]; field_simp; ring
      obtain ⟨hM0, hM1⟩ := hMs s hs
      have hn : 0 < ‖Z‖ := norm_pos_iff.2 fun e => by simp [e] at h1
      have hZ : ‖Z‖ * M s = max Z.re Z.im := by
        rw [mul_max_of_nonneg _ _ hn.le, hθs, norm_mul_cos_arg, norm_mul_sin_arg]
      obtain ⟨t, ht, hGt⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, G (M s) t = ‖Z‖ := by
        have hlt : ‖Z‖ < G (M s) 1 := by
          rw [hhigh _ 1 (by norm_num), ← sub_pos]
          have : ‖Z‖ < 4 / M s := (lt_div_iff₀ hM0).2 (hZ ▸ max_lt h2 h4)
          linarith
        have hcont : Continuous (G (M s)) := by simp only [G]; fun_prop
        exact intermediate_value_Ioo zero_le_one hcont.continuousOn
          ⟨by rw [hlow _ 0 (by norm_num), zero_div]; exact hn, hlt⟩
      refine ⟨(s, t), ⟨hs, ht⟩, ?_⟩
      show rayPoint s t = Z
      rw [heq, hGt, hθs, norm_mul_exp_arg_mul_I]
  · rw [heq, hlow _ _ h]
  · rw [(hnorm s hs t ht).1]
    have := hmono (hMs s hs).1 (hMs s hs).2 h
    rwa [hlow _ _ le_rfl, show (3 / 4 : ℝ) / 4 = 3 / 16 by norm_num] at this

variable {he : Involutive edge} {ρ : Perm (Fin m × ZMod 4)} {r : ℕ}

/-- **The square `(0, 4)²` is the region of a triangle.** -/
theorem foldSquare_spec (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P r) {d₀ : Fin m × ZMod 4} (hd₀ : d₀ ∉ P)
    (hcard : (faceOf edge d₀).card = 3) :
    ContinuousOn (foldSquare (facePerm edge he) (facePerm edge he * ρ) d₀) openFold ∧
      InjOn (foldSquare (facePerm edge he) (facePerm edge he * ρ) d₀) openFold ∧
      foldSquare (facePerm edge he) (facePerm edge he * ρ) d₀ '' openFold =
        regionSet he ρ P d₀ := by
  classical
  set ν := facePerm edge he
  set σ := ν * ρ
  set F := foldSquare ν σ d₀
  set d₁ := ν d₀
  set d₂ := ν d₁
  have hper : minimalPeriod (faceNext edge) d₀ = 3 := by
    rw [← FloerAnalysis.CodeDarts.card_faceOf he, hcard]
  have h3 : ν d₂ = d₀ := by
    have := iterate_minimalPeriod (f := faceNext edge) (x := d₀)
    rwa [hper] at this
  have hne : d₁ ≠ d₀ ∧ d₂ ≠ d₀ ∧ d₂ ≠ d₁ := by
    have key : ∀ i j : ℕ, i < 3 → j < 3 →
        (faceNext edge)^[i] d₀ = (faceNext edge)^[j] d₀ → i = j := fun i j hi hj e =>
      (iterate_eq_iterate_iff_of_lt_minimalPeriod (hper.symm ▸ hi) (hper.symm ▸ hj)).1 e
    exact ⟨fun e => absurd (key 1 0 (by norm_num) (by norm_num) e) (by norm_num),
      fun e => absurd (key 2 0 (by norm_num) (by norm_num) e) (by norm_num),
      fun e => absurd (key 2 1 (by norm_num) (by norm_num) e) (by norm_num)⟩
  let InFace : Fin m × ZMod 4 → Prop := fun d => faceKey edge P d = faceKey edge P d₀
  have hstep : ∀ d, (InFace (ν d) ↔ InFace d) ∧ (InFace (σ d) ↔ InFace d) := fun d => by
    simp only [InFace, ν, σ, (faceKey_step h hρ d).1, (faceKey_step h hρ d).2, and_self]
  have hsigma : ∀ d, InFace d → σ d = ν d := fun d hd => by
    have hdP : d ∉ P := fun hP => by simp [InFace, faceKey, hP, hd₀] at hd
    show ν (ρ d) = ν d
    rw [hρ.apply_eq d hdP]
  have hin₀ : InFace d₀ := rfl
  have hin₁ : InFace d₁ := (hstep d₀).1.2 hin₀
  have hin₂ : InFace d₂ := (hstep d₁).1.2 hin₁
  have hmem : ∀ d, InFace d → d = d₀ ∨ d = d₁ ∨ d = d₂ := by
    intro d hd
    have hdP : d ∉ P := fun hP => by simp [InFace, faceKey, hP, hd₀] at hd
    simp only [InFace, faceKey, hdP, hd₀, if_false, Option.some.injEq] at hd
    have hd' : d ∈ faceOf edge d₀ := hd ▸ FloerAnalysis.CodeDarts.mem_faceOf_self he d
    obtain ⟨i, rfl⟩ := (mem_faceOf_iff he).1 hd'
    rw [← iterate_mod_minimalPeriod_eq, hper]
    rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e | e | e <;> rw [e]
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have hside : ∀ d, InFace d → ∀ v ∈ Icc (0 : ℝ) 2,
      bigPt ν σ d (2 + v * I) = bigPt ν σ (ν d) (v + 2 * I) := fun d hd v hv => by
    rcases le_total v 1 with h1 | h1
    · exact bigPt_near d ⟨hv.1, h1⟩
    · rw [bigPt_far d ⟨h1, hv.2⟩, hsigma d hd]
  let K0 : Set ℂ := {Z | Z.re ≤ 2 ∧ Z.im ≤ 2}
  let K1 : Set ℂ := {Z | 2 ≤ Z.re ∧ Z.im ≤ Z.re}
  let K2 : Set ℂ := {Z | 2 ≤ Z.im ∧ Z.re ≤ Z.im}
  let g1 : ℂ → ℂ := fun Z => ((2 * Z.im / Z.re : ℝ) : ℂ) + ((4 - Z.re : ℝ) : ℂ) * I
  let g2 : ℂ → ℂ := fun Z => ((4 - Z.im : ℝ) : ℂ) + ((2 * Z.re / Z.im : ℝ) : ℂ) * I
  have hon0 : ∀ Z ∈ K0, F Z = bigPt ν σ d₀ Z := fun Z hZ => if_pos hZ
  have hon1 : ∀ Z ∈ openFold, Z ∈ K1 → F Z = bigPt ν σ d₁ (g1 Z) := by
    rintro Z ⟨⟨h1, h2⟩, h3', h4⟩ ⟨hk1, hk2⟩
    show (if _ then _ else _) = _
    split_ifs with hA
    · obtain ⟨a, b⟩ := hA
      have hre : Z.re = 2 := le_antisymm a hk1
      have eZ : Z = 2 + (Z.im : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
      have eg : g1 Z = (Z.im : ℂ) + 2 * I := by
        simp only [g1, hre]; push_cast; ring
      rw [eg]
      conv_lhs => rw [eZ]
      exact hside d₀ hin₀ _ ⟨h3'.le, b⟩
    · rfl
  have hon2 : ∀ Z ∈ openFold, Z ∈ K2 → F Z = bigPt ν σ d₂ (g2 Z) := by
    rintro Z ⟨⟨h1, h2⟩, h3', h4⟩ ⟨hk1, hk2⟩
    show (if _ then _ else _) = _
    split_ifs with hA hB
    · obtain ⟨a, b⟩ := hA
      have him : Z.im = 2 := le_antisymm b hk1
      have eZ : Z = (Z.re : ℂ) + 2 * I := Complex.ext (by simp) (by simp [him])
      have eg : g2 Z = 2 + (Z.re : ℂ) * I := by
        simp only [g2, him]; push_cast; ring
      rw [eg, hside d₂ hin₂ _ ⟨h1.le, a⟩, h3]
      exact congrArg _ eZ
    · have hre : Z.re = Z.im := le_antisymm hk2 hB
      have e1 : (((2 * Z.im / Z.re : ℝ) : ℂ) + ((4 - Z.re : ℝ) : ℂ) * I) =
          2 + ((4 - Z.im : ℝ) : ℂ) * I := by
        rw [hre, mul_div_assoc, div_self (by linarith), mul_one]; norm_num
      have e2 : g2 Z = ((4 - Z.im : ℝ) : ℂ) + 2 * I := by
        simp only [g2, hre]
        rw [mul_div_assoc, div_self (by linarith), mul_one]; norm_num
      rw [e1, e2]
      exact hside d₁ hin₁ _ ⟨by linarith, by linarith⟩
    · rfl
  have hcover : ∀ Z : ℂ, Z ∈ K0 ∨ Z ∈ K1 ∨ Z ∈ K2 := fun Z => by
    rcases le_total Z.re 2 with a | a <;> rcases le_total Z.im 2 with b | b
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr (Or.inr ⟨b, a.trans b⟩)
    · exact Or.inr (Or.inl ⟨a, b.trans a⟩)
    · rcases le_total Z.im Z.re with c | c
      · exact Or.inr (Or.inl ⟨a, c⟩)
      · exact Or.inr (Or.inr ⟨b, c⟩)
  -- the coordinate back
  let f : Fin m × ZMod 4 → ℂ → ℂ := fun d z =>
    if 0 < z.re ∧ 0 < z.im then
      (if d = d₀ then z
      else if d = d₁ then ((4 - z.im : ℝ) : ℂ) + ((z.re * (4 - z.im) / 2 : ℝ) : ℂ) * I
      else if d = d₂ then ((z.im * (4 - z.re) / 2 : ℝ) : ℂ) + ((4 - z.re : ℝ) : ℂ) * I
      else 0)
    else 0
  have hout : ∀ d, ¬InFace d → ∀ z, f d z = 0 := fun d hd z => by
    have : d ≠ d₀ ∧ d ≠ d₁ ∧ d ≠ d₂ :=
      ⟨fun e => hd (e ▸ hin₀), fun e => hd (e ▸ hin₁), fun e => hd (e ▸ hin₂)⟩
    simp [f, this.1, this.2.1, this.2.2]
  have hf : ∀ d, ∀ z ∈ bigSquare, descend f (bigPt ν σ d z) = f d z := by
    refine fun d z hz => descend_bigPt (fun d v hv => by simp [f]) ?_ ?_ d hz
    all_goals intro d v hv
    all_goals
      by_cases hd : InFace d
      swap
      · rw [hout d hd, hout _ (by simpa [hstep d] using hd)]
      rcases (show 0 ≤ v by linarith [hv.1]).eq_or_lt with rfl | hv0
      · simp [f]
      try rw [hsigma d hd]
      obtain ⟨hne1, hne2, hne3⟩ := hne
      rcases hmem d hd with rfl | rfl | rfl
      · simp [f, hv0, hne1, d₁]
        refine Complex.ext ?_ ?_ <;> simp <;> ring
      · simp [f, hv0, hne1, hne2, hne3, d₂]
      · simp [f, hv0, hne2, hne3, h3]
        refine Complex.ext ?_ ?_ <;> simp <;> ring
  have hpiece : ∀ Z ∈ openFold, ∃ d z, InFace d ∧ z ∈ bigSquare ∧ 0 < z.re ∧ 0 < z.im ∧
      F Z = bigPt ν σ d z ∧ f d z = Z := by
    intro Z hZ
    obtain ⟨⟨h1, h2⟩, h3', h4⟩ := hZ
    obtain ⟨hne1, hne2, hne3⟩ := hne
    rcases hcover Z with hK | hK | hK
    · refine ⟨d₀, Z, hin₀, ⟨⟨h1.le, hK.1⟩, h3'.le, hK.2⟩, h1, h3', hon0 Z hK, ?_⟩
      simp [f, h1, h3']
    · have hq : 2 * Z.im / Z.re ≤ 2 := (div_le_iff₀ h1).2 (by linarith [hK.2])
      have hq0 : 0 < 2 * Z.im / Z.re := by positivity
      refine ⟨d₁, g1 Z, hin₁, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, hon1 Z ⟨⟨h1, h2⟩, h3', h4⟩ hK, ?_⟩
      iterate 6 (simp [g1]; linarith [hK.1])
      simp [f, g1, hne1, hq0, h2]
      refine Complex.ext ?_ ?_ <;> simp
      field_simp
    · have h0 : 0 < Z.im := h3'
      have hq : 2 * Z.re / Z.im ≤ 2 := (div_le_iff₀ h0).2 (by linarith [hK.2])
      have hq0 : 0 < 2 * Z.re / Z.im := by positivity
      refine ⟨d₂, g2 Z, hin₂, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, hon2 Z ⟨⟨h1, h2⟩, h3', h4⟩ hK, ?_⟩
      iterate 6 (simp [g2]; linarith [hK.1])
      simp [f, g2, hne2, hne3, hq0, h4]
      refine Complex.ext ?_ ?_ <;> simp
      field_simp
  refine ⟨?_, fun Z hZ W hW e => ?_, subset_antisymm ?_ fun x hx => ?_⟩
  · have hcl : IsClosed K0 ∧ IsClosed K1 ∧ IsClosed K2 :=
      ⟨(isClosed_le continuous_re continuous_const).inter (isClosed_le continuous_im continuous_const),
        (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_im continuous_re),
        (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_re continuous_im)⟩
    have c0 : ContinuousOn F (openFold ∩ K0) :=
      (continuous_bigPt d₀).continuousOn.congr fun Z hZ => hon0 Z hZ.2
    have hd1 : ContinuousOn g1 (openFold ∩ K1) := by
      refine ContinuousOn.add (continuous_ofReal.comp_continuousOn (ContinuousOn.div
        (by fun_prop) continuous_re.continuousOn fun Z hZ => hZ.1.1.1.ne')) ?_
      fun_prop
    have hd2 : ContinuousOn g2 (openFold ∩ K2) := by
      refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (continuous_ofReal.comp_continuousOn
        (ContinuousOn.div (by fun_prop) continuous_im.continuousOn fun Z hZ => hZ.1.2.1.ne'))
        continuousOn_const)
    have c1 : ContinuousOn F (openFold ∩ K1) :=
      ((continuous_bigPt d₁).comp_continuousOn hd1).congr fun Z hZ => hon1 Z hZ.1 hZ.2
    have c2 : ContinuousOn F (openFold ∩ K2) :=
      ((continuous_bigPt d₂).comp_continuousOn hd2).congr fun Z hZ => hon2 Z hZ.1 hZ.2
    intro Z hZ
    have e : openFold = (openFold ∩ K0) ∪ ((openFold ∩ K1) ∪ (openFold ∩ K2)) := by
      ext W
      simp only [mem_union, mem_inter_iff, ← and_or_left, iff_self_and]
      exact fun _ => hcover W
    rw [e, continuousWithinAt_union, continuousWithinAt_union]
    have key : ∀ K, IsClosed K → ContinuousOn F (openFold ∩ K) →
        ContinuousWithinAt F (openFold ∩ K) Z := fun K hK c => by
      by_cases hm : Z ∈ K
      · exact c Z ⟨hZ, hm⟩
      · exact continuousWithinAt_of_notMem_closure fun hc => hm
          (hK.closure_subset (closure_mono inter_subset_right hc))
    exact ⟨key _ hcl.1 c0, key _ hcl.2.1 c1, key _ hcl.2.2 c2⟩
  · obtain ⟨d, z, -, hz, -, -, hFZ, hfZ⟩ := hpiece Z hZ
    obtain ⟨d', z', -, hz', -, -, hFW, hfW⟩ := hpiece W hW
    rw [← hfZ, ← hfW, ← hf d z hz, ← hf d' z' hz', ← hFZ, ← hFW, e]
  · rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨d, z, hd, hz, hre, him, hFZ, -⟩ := hpiece Z hZ
    rw [hFZ]
    exact (mem_regionSet_iff h hρ hz).2 ⟨hd, hre, him⟩
  · obtain ⟨d, z, hz, rfl⟩ := exists_bigPt x
    obtain ⟨hd, hre, him⟩ := (mem_regionSet_iff h hρ hz).1 hx
    rcases hmem d hd with rfl | rfl | rfl
    · exact ⟨z, ⟨⟨hre, by linarith [hz.1.2]⟩, him, by linarith [hz.2.2]⟩,
        hon0 z ⟨hz.1.2, hz.2.2⟩⟩
    · have h4 : 0 < 4 - z.im := by linarith [hz.2.2]
      have hle : z.re * (4 - z.im) / 2 ≤ 4 - z.im := by nlinarith [hz.1.2]
      set Z : ℂ := ((4 - z.im : ℝ) : ℂ) + ((z.re * (4 - z.im) / 2 : ℝ) : ℂ) * I
      have hZre : Z.re = 4 - z.im := by simp [Z]
      have hZim : Z.im = z.re * (4 - z.im) / 2 := by simp [Z]
      have hZo : Z ∈ openFold := ⟨⟨by rw [hZre]; exact h4, by rw [hZre]; linarith⟩,
        by rw [hZim]; positivity, by rw [hZim]; linarith⟩
      refine ⟨Z, hZo, (hon1 Z hZo ⟨by rw [hZre]; linarith [hz.2.2], by rw [hZre, hZim]; exact hle⟩).trans
        (congrArg _ ?_)⟩
      simp only [g1, hZre, hZim]
      rw [show 2 * (z.re * (4 - z.im) / 2) / (4 - z.im) = z.re by field_simp, sub_sub_cancel]
      exact Complex.re_add_im z
    · have h4 : 0 < 4 - z.re := by linarith [hz.1.2]
      have hle : z.im * (4 - z.re) / 2 ≤ 4 - z.re := by nlinarith [hz.2.2]
      set Z : ℂ := ((z.im * (4 - z.re) / 2 : ℝ) : ℂ) + ((4 - z.re : ℝ) : ℂ) * I
      have hZre : Z.re = z.im * (4 - z.re) / 2 := by simp [Z]
      have hZim : Z.im = 4 - z.re := by simp [Z]
      have hZo : Z ∈ openFold := ⟨⟨by rw [hZre]; positivity, by rw [hZre]; linarith⟩,
        by rw [hZim]; exact h4, by rw [hZim]; linarith⟩
      refine ⟨Z, hZo, (hon2 Z hZo ⟨by rw [hZim]; linarith [hz.1.2], by rw [hZre, hZim]; exact hle⟩).trans
        (congrArg _ ?_)⟩
      simp only [g2, hZre, hZim]
      rw [show 2 * (z.im * (4 - z.re) / 2) / (4 - z.re) = z.im by field_simp, sub_sub_cancel]
      exact Complex.re_add_im z

/-- **Polar coordinates of the region of a triangle at one of its corners.** -/
theorem exists_polar_square (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P r) {d₀ : Fin m × ZMod 4} (hd₀ : d₀ ∉ P)
    (hcard : (faceOf edge d₀).card = 3) :
    ∃ H : ℝ × ℝ → (codeSquares he (facePerm edge he * ρ)).Space,
      ContinuousOn H (Ioo 0 1 ×ˢ Ioo 0 1) ∧ InjOn H (Ioo 0 1 ×ˢ Ioo 0 1) ∧
      H '' (Ioo 0 1 ×ˢ Ioo 0 1) = regionSet he ρ P d₀ ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
        (t ≤ 3 / 4 → H (s, t) = bigPt (facePerm edge he) (facePerm edge he * ρ) d₀
          ((t : ℂ) * Complex.exp ((((1 - s) * (π / 2) : ℝ) : ℂ) * I) / 4)) ∧
        (3 / 4 < t → ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → ‖w‖ ≤ 3 / 4 →
          H (s, t) ≠ bigPt (facePerm edge he) (facePerm edge he * ρ) d₀ (w / 4)) := by
  obtain ⟨hc, hi, himg⟩ := foldSquare_spec h hρ hd₀ hcard
  obtain ⟨hrc, hri, hrimg, hpol⟩ := rayPoint_spec
  set F := foldSquare (facePerm edge he) (facePerm edge he * ρ) d₀
  have hmaps : MapsTo (fun x : ℝ × ℝ => rayPoint x.1 x.2) (Ioo 0 1 ×ˢ Ioo 0 1) openFold :=
    mapsTo_iff_image_subset.2 hrimg.subset
  refine ⟨fun x => F (rayPoint x.1 x.2), hc.comp hrc hmaps, hi.comp hri hmaps, ?_,
    fun s hs t ht => ⟨fun h' => ?_, fun h' w hre him hw e => ?_⟩⟩
  · rw [← himg, ← hrimg, image_image]
  · have e := (hpol s hs t ht).1 h'
    have hn : ‖rayPoint s t‖ ≤ 2 := by
      rw [e, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]
      linarith
    show F (rayPoint s t) = _
    rw [show F (rayPoint s t) = bigPt (facePerm edge he) (facePerm edge he * ρ) d₀ (rayPoint s t)
      from if_pos ⟨(le_abs_self _).trans ((abs_re_le_norm _).trans hn),
        (le_abs_self _).trans ((abs_im_le_norm _).trans hn)⟩, e]
    congr 1
    push_cast
    ring
  · have hnw : ‖w / 4‖ ≤ 3 / 16 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have hbig : F (rayPoint s t) ∈ regionSet he ρ P d₀ :=
      himg ▸ mem_image_of_mem F (hmaps (show (s, t) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨hs, ht⟩))
    have hwB : w / 4 ∈ bigSquare := quarter_mem_bigSquare hre him (hw.trans_lt (by norm_num))
    replace e : F (rayPoint s t) = _ := e
    rw [e] at hbig
    obtain ⟨-, hre', him'⟩ := (mem_regionSet_iff h hρ hwB).1 hbig
    have hwo : w / 4 ∈ openFold :=
      ⟨⟨hre', by linarith [hwB.1.2]⟩, him', by linarith [hwB.2.2]⟩
    have := hi (hmaps (show (s, t) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨hs, ht⟩)) hwo (e.trans (if_pos ⟨hwB.1.2, hwB.2.2⟩).symm)
    have h2 := (hpol s hs t ht).2 h'
    rw [show rayPoint s t = w / 4 from this] at h2
    linarith

end FloerTheory.BorderedUniqueness.Realise

end
