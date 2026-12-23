/-
The triangle seen from the ideal vertex of a tetrahedron with one ideal vertex.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.OneIdealVertexVolume
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Canon.Lemmas.Hyperbolic.FigureEightClosedForm

/-!
# The plane picture of a tetrahedron with one ideal vertex

Seen from the ideal vertex at `∞`, the three vertical faces are three lines `⟨z, uᵢ⟩ = cos bᵢ`,
where the bottom face is the unit hemisphere and `bᵢ` is its angle with the `i`-th vertical face,
and the truncations are hemispheres orthogonal to the unit one, centred at the corners `Aᵢ` of the
triangle of the three lines with radii `rᵢ`.  The angles of the triangle have sum `π`, each vertex
is hyperideal, and the derivative of `Hyperbolic.oneIdealVertexVolume` is
`∑ log(rᵢ)/2 · aᵢ' - ∑ ℓᵢ/2 · bᵢ'`, where `ℓᵢ` is the distance of the two truncations on the
`i`-th edge.

## Main results

* `Hyperbolic.OneIdealVertexPicture.sum_angle`, `.triad_lt_pi`, `.hasDerivAt_volume`.
-/

noncomputable section

open Real ComplexConjugate

namespace Hyperbolic

/-- The cyclic area form of the plane. -/
def planeCross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- The data of the plane picture and the conditions that they satisfy. -/
structure OneIdealVertexPicture (u A : Fin 3 → ℂ) (r a b : Fin 3 → ℝ) : Prop where
  norm_u : ∀ i, Complex.normSq (u i) = 1
  angle : ∀ i, a i ∈ Set.Icc 0 π ∧ cos (a i) = -(u (i + 1) * conj (u (i + 2))).re
  bottom : ∀ i, b i ∈ Set.Icc 0 π
  corner_left : ∀ i, (A i * conj (u (i + 1))).re = cos (b (i + 1))
  corner_right : ∀ i, (A i * conj (u (i + 2))).re = cos (b (i + 2))
  corner_inner : ∀ i, (A i * conj (u i)).re < cos (b i)
  balanced : ∃ ν : Fin 3 → ℝ, (∀ i, 0 < ν i) ∧ ∑ i, ν i • u i = 0
  radius_pos : ∀ i, 0 < r i
  orthogonal : ∀ i, Complex.normSq (A i) = 1 + r i ^ 2
  separated : ∀ i, (r (i + 1) + r (i + 2)) ^ 2 ≤ Complex.normSq (A (i + 1) - A (i + 2))

/-- The two cyclic successors and their successors. -/
theorem fin_three_succ (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧
    i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

namespace OneIdealVertexPicture

variable {u A : Fin 3 → ℂ} {r a b : Fin 3 → ℝ} (h : OneIdealVertexPicture u A r a b)
include h

/-- Two neighbouring lines are not parallel. -/
theorem cross_ne_zero (i : Fin 3) : planeCross (u (i + 1)) (u (i + 2)) ≠ 0 := by
  intro hc
  obtain ⟨ν, hν, hsum⟩ := h.balanced
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_succ i
  have hsum' : ν i • u i + ν (i + 1) • u (i + 1) + ν (i + 2) • u (i + 2) = 0 := by
    rw [← hsum, Fin.sum_univ_three]
    fin_cases i <;> simp <;> abel
  -- a unit vector parallel to another is it or its opposite
  have par : ∀ j k : Fin 3, planeCross (u j) (u k) = 0 → u k = u j ∨ u k = -u j := by
    intro j k hjk
    have hj := h.norm_u j; have hk := h.norm_u k
    simp only [Complex.normSq_apply] at hj hk
    unfold planeCross at hjk
    set s := (u j).re * (u k).re + (u j).im * (u k).im with hs
    have h1 : (u k).re = s * (u j).re := by
      rw [hs]; linear_combination (-(u k).re) * hj + (-(u j).im) * hjk
    have h2 : (u k).im = s * (u j).im := by
      rw [hs]; linear_combination (-(u k).im) * hj + (u j).re * hjk
    have hs2 : s ^ 2 = 1 := by rw [h1, h2] at hk; linear_combination hk - s ^ 2 * hj
    rcases sq_eq_one_iff.1 hs2 with hs1 | hs1 <;> rw [hs1] at h1 h2
    · left; exact Complex.ext (by simpa using h1) (by simpa using h2)
    · right; exact Complex.ext (by simpa using h1) (by simpa using h2)
  -- two equal vectors contradict the corner opposite to one of them
  have neq : ∀ j k l : Fin 3, (k = j + 1 ∧ l = j + 2) ∨ (k = j + 2 ∧ l = j + 1) →
      u j ≠ u k := by
    intro j k l hjk he
    obtain ⟨f1, f2, f3, f4⟩ := fin_three_succ j
    have hj : (A j * conj (u j)).re < cos (b j) := h.corner_inner j
    have hk : (A k * conj (u k)).re < cos (b k) := h.corner_inner k
    have hjk' : (A j * conj (u k)).re = cos (b k) := by
      rcases hjk with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [h.corner_left j, h.corner_right j]
    have hkj : (A k * conj (u j)).re = cos (b j) := by
      rcases hjk with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have := h.corner_right (j + 1); rwa [f2] at this
      · have := h.corner_left (j + 2); rwa [f3] at this
    rw [he] at hj hkj
    linarith
  have hzero : planeCross (u (i + 1)) (u i) = 0 := by
    have h1 := congrArg (fun z => planeCross (u (i + 1)) z) hsum'
    simp only [planeCross, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero] at h1 hc ⊢
    have : ν i * ((u (i + 1)).re * (u i).im - (u (i + 1)).im * (u i).re) = 0 := by
      linear_combination h1 - ν (i + 2) * hc
    exact (mul_eq_zero.1 this).resolve_left (hν i).ne'
  rcases par _ _ hc with e | e
  · exact neq (i + 1) (i + 2) i (.inl ⟨e1.symm, e2.symm⟩) e.symm
  · rcases par _ _ hzero with e' | e'
    · exact neq (i + 1) i (i + 2) (.inr ⟨e2.symm, e1.symm⟩) e'.symm
    · exact neq (i + 2) i (i + 1) (.inl ⟨e3.symm, e4.symm⟩) (e.trans e'.symm)

/-- The three area forms have one sign. -/
theorem exists_orientation : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ i, planeCross (u (i + 1)) (u (i + 2)) = σ * sin (a i) ∧ 0 < sin (a i) := by
  obtain ⟨ν, hν, hsum⟩ := h.balanced
  rw [Fin.sum_univ_three] at hsum
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im] at hre him
  have k01 : ν 0 * planeCross (u 2) (u 0) = ν 1 * planeCross (u 1) (u 2) := by
    unfold planeCross; linear_combination (u 2).re * him - (u 2).im * hre
  have k12 : ν 1 * planeCross (u 0) (u 1) = ν 2 * planeCross (u 2) (u 0) := by
    unfold planeCross; linear_combination (u 0).re * him - (u 0).im * hre
  have hsin : ∀ i, sin (a i) = |planeCross (u (i + 1)) (u (i + 2))| := fun i => by
    rw [← abs_of_nonneg (Real.sin_nonneg_of_mem_Icc (h.angle i).1)]
    refine (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).1 ?_
    rw [sq_abs, sq_abs, Real.sin_sq, (h.angle i).2, planeCross]
    have h1 := h.norm_u (i + 1); have h2 := h.norm_u (i + 2)
    simp only [Complex.normSq_apply] at h1 h2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linear_combination (-1 : ℝ) * h1 + (-((u (i + 1)).re * (u (i + 1)).re +
      (u (i + 1)).im * (u (i + 1)).im)) * h2
  have hne : ∀ i, 0 < sin (a i) := fun i => by
    rw [hsin]; exact abs_pos.2 (h.cross_ne_zero i)
  have hn := hν 0; have hn1 := hν 1; have hn2 := hν 2
  rcases lt_or_gt_of_ne (h.cross_ne_zero 0) with h0 | h0
  · refine ⟨-1, .inr rfl, fun i => ⟨?_, hne i⟩⟩
    rw [hsin, abs_of_neg, neg_mul, one_mul, neg_neg]
    simp only [zero_add] at h0
    have c1 : planeCross (u 2) (u 0) < 0 := by nlinarith
    have c2 : planeCross (u 0) (u 1) < 0 := by nlinarith
    fin_cases i <;> simpa
  · refine ⟨1, .inl rfl, fun i => ⟨?_, hne i⟩⟩
    rw [hsin, abs_of_pos, one_mul]
    simp only [zero_add] at h0
    have c1 : 0 < planeCross (u 2) (u 0) := by nlinarith
    have c2 : 0 < planeCross (u 0) (u 1) := by nlinarith
    fin_cases i <;> simpa

/-- The three angles of the triangle have sum `π`. -/
theorem sum_angle : a 0 + a 1 + a 2 = π := by
  obtain ⟨σ, hσ, hc⟩ := h.exists_orientation
  have hexp : ∀ i, u (i + 2) = u (i + 1) * Complex.exp ((σ * (π - a i) : ℝ) * Complex.I) := by
    intro i
    have h1 := h.norm_u (i + 1)
    simp only [Complex.normSq_apply] at h1
    have hcos := (h.angle i).2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hcos
    have hc' := (hc i).1
    unfold planeCross at hc'
    have e1 : cos (σ * (π - a i)) = -cos (a i) := by
      rcases hσ with rfl | rfl <;> simp [Real.cos_pi_sub]
    have e2 : sin (σ * (π - a i)) = σ * sin (a i) := by
      rcases hσ with rfl | rfl <;> simp [Real.sin_pi_sub]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, e1, e2]
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
        add_zero]
    · linear_combination (u (i + 1)).re * hcos - (u (i + 1)).im * hc' + (-(u (i + 2)).re) * h1
    · linear_combination (u (i + 1)).im * hcos + (u (i + 1)).re * hc' + (-(u (i + 2)).im) * h1
  have hprod : Complex.exp ((σ * (π - a 2) : ℝ) * Complex.I) *
      Complex.exp ((σ * (π - a 0) : ℝ) * Complex.I) *
      Complex.exp ((σ * (π - a 1) : ℝ) * Complex.I) = 1 := by
    have h0 := hexp 0; have h1 := hexp 1; have h2 := hexp 2
    simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
    have hne : u 0 ≠ 0 := fun e => by simpa [e] using h.norm_u 0
    refine mul_left_cancel₀ hne ?_
    rw [← mul_assoc, ← mul_assoc, ← h2, ← h0, ← h1, mul_one]
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_one_iff] at hprod
  obtain ⟨n, hn⟩ := hprod
  have hn' : σ * (3 * π - (a 0 + a 1 + a 2)) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hlt : ∀ i, 0 < a i ∧ a i < π := fun i => by
    obtain ⟨h0, h1⟩ := (h.angle i).1
    refine ⟨h0.lt_of_ne fun e => ?_, h1.lt_of_ne fun e => ?_⟩
    · simpa [← e] using (hc i).2
    · simpa [e] using (hc i).2
  have := (hlt 0).1; have := (hlt 1).1; have := (hlt 2).1
  have := (hlt 0).2; have := (hlt 1).2; have := (hlt 2).2
  have hπ := Real.pi_pos
  rcases hσ with rfl | rfl
  · have h1 : (n : ℝ) = 1 := by
      have h2 : 0 < n := by
        have : (0 : ℝ) < n := by nlinarith
        exact_mod_cast this
      have h3 : n < 2 := by
        have : (n : ℝ) < 2 := by nlinarith
        exact_mod_cast this
      exact_mod_cast (show n = 1 by omega)
    rw [h1] at hn'; linarith
  · have h1 : (n : ℝ) = -1 := by
      have h2 : n < 0 := by
        have : (n : ℝ) < 0 := by nlinarith
        exact_mod_cast this
      have h3 : -2 < n := by
        have : (-2 : ℝ) < n := by nlinarith
        exact_mod_cast this
      exact_mod_cast (show n = -1 by omega)
    rw [h1] at hn'; linarith

omit h in
/-- The signed distance on the line `uᵢ` from its point next to the origin to a corner, times the
sine of the angle there. -/
def footDistance (x y z : ℝ) : ℝ := (cos x * cos y + cos z) / sin x

/-- The side `i` in terms of the two distances. -/
theorem side (i : Fin 3) :
    footDistance (a (i + 1)) (b i) (b (i + 2)) ^ 2 = r (i + 1) ^ 2 + sin (b i) ^ 2 ∧
    footDistance (a (i + 2)) (b i) (b (i + 1)) ^ 2 = r (i + 2) ^ 2 + sin (b i) ^ 2 ∧
    0 < footDistance (a (i + 1)) (b i) (b (i + 2)) ∧
    0 < footDistance (a (i + 2)) (b i) (b (i + 1)) ∧
    (Complex.normSq (A (i + 1) - A (i + 2)) - r (i + 1) ^ 2 - r (i + 2) ^ 2) / 2 =
      footDistance (a (i + 1)) (b i) (b (i + 2)) * footDistance (a (i + 2)) (b i) (b (i + 1)) +
        sin (b i) ^ 2 := by
  obtain ⟨σ, hσ, hc⟩ := h.exists_orientation
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_succ i
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the line of the side
  have hu := h.norm_u i
  have lj : (A (i + 1) * conj (u i)).re = cos (b i) := by
    have := h.corner_right (i + 1); rwa [e2] at this
  have lk : (A (i + 2) * conj (u i)).re = cos (b i) := by
    have := h.corner_left (i + 2); rwa [e3] at this
  have mj : (A (i + 1) * conj (u (i + 2))).re = cos (b (i + 2)) := by
    have := h.corner_left (i + 1); rwa [e1] at this
  have mk : (A (i + 2) * conj (u (i + 1))).re = cos (b (i + 1)) := by
    have := h.corner_right (i + 2); rwa [e4] at this
  have inner := h.corner_inner (i + 1)
  obtain ⟨cj, sj⟩ := hc (i + 1)
  obtain ⟨ck, sk⟩ := hc (i + 2)
  rw [e1, e2] at cj
  rw [e3, e4] at ck
  have aj := (h.angle (i + 1)).2
  have ak := (h.angle (i + 2)).2
  rw [e1, e2] at aj
  rw [e3, e4] at ak
  set δj := footDistance (a (i + 1)) (b i) (b (i + 2)) with hδj
  set δk := footDistance (a (i + 2)) (b i) (b (i + 1)) with hδk
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at lj lk mj mk inner aj ak
  simp only [planeCross] at cj ck
  simp only [Complex.normSq_apply] at hu
  set dj := σ * ((A (i + 1)).im * (u i).re - (A (i + 1)).re * (u i).im) with hdj
  set dk := σ * ((A (i + 2)).im * (u i).re - (A (i + 2)).re * (u i).im) with hdk
  have ej : dj = -δj := by
    rw [hδj, footDistance, ← neg_div, eq_div_iff sj.ne', hdj]
    linear_combination
      (-((A (i + 1)).im * (u i).re - (A (i + 1)).re * (u i).im)) * cj + cos (b i) * aj +
      ((u (i + 2)).re * (u i).re + (u (i + 2)).im * (u i).im) * lj - mj -
      ((A (i + 1)).re * (u (i + 2)).re + (A (i + 1)).im * (u (i + 2)).im) * hu
  have ek : dk = δk := by
    rw [hδk, footDistance, eq_div_iff sk.ne', hdk]
    linear_combination
      (-((A (i + 2)).im * (u i).re - (A (i + 2)).re * (u i).im)) * ck - cos (b i) * ak -
      ((u (i + 1)).re * (u i).re + (u (i + 1)).im * (u i).im) * lk + mk +
      ((A (i + 2)).re * (u (i + 1)).re + (A (i + 2)).im * (u (i + 1)).im) * hu
  have nj : Complex.normSq (A (i + 1)) = cos (b i) ^ 2 + δj ^ 2 := by
    rw [show δj ^ 2 = dj ^ 2 by rw [ej]; ring, Complex.normSq_apply, ← lj, hdj, mul_pow, hσ2]
    linear_combination -((A (i + 1)).re * (A (i + 1)).re + (A (i + 1)).im * (A (i + 1)).im) * hu
  have nk : Complex.normSq (A (i + 2)) = cos (b i) ^ 2 + δk ^ 2 := by
    rw [show δk ^ 2 = dk ^ 2 by rw [ek], Complex.normSq_apply, ← lk, hdk, mul_pow, hσ2]
    linear_combination -((A (i + 2)).re * (A (i + 2)).re + (A (i + 2)).im * (A (i + 2)).im) * hu
  have sqj : δj ^ 2 = r (i + 1) ^ 2 + sin (b i) ^ 2 := by
    rw [h.orthogonal] at nj; linear_combination -nj - Real.sin_sq_add_cos_sq (b i)
  have sqk : δk ^ 2 = r (i + 2) ^ 2 + sin (b i) ^ 2 := by
    rw [h.orthogonal] at nk; linear_combination -nk - Real.sin_sq_add_cos_sq (b i)
  have dist : Complex.normSq (A (i + 1) - A (i + 2)) = (δj + δk) ^ 2 := by
    have hl : ((A (i + 1)).re - (A (i + 2)).re) * (u i).re +
        ((A (i + 1)).im - (A (i + 2)).im) * (u i).im = 0 := by linarith
    rw [show (δj + δk) ^ 2 = (dk - dj) ^ 2 by rw [ej, ek]; ring, hdj, hdk, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, ← mul_sub, mul_pow, hσ2]
    linear_combination -(((A (i + 1)).re - (A (i + 2)).re) * ((A (i + 1)).re - (A (i + 2)).re) +
      ((A (i + 1)).im - (A (i + 2)).im) * ((A (i + 1)).im - (A (i + 2)).im)) * hu +
      (((A (i + 1)).re - (A (i + 2)).re) * (u i).re +
        ((A (i + 1)).im - (A (i + 2)).im) * (u i).im) * hl
  have hD : 0 < δj + δk := by
    have : 0 < (δj + δk) * sin (a (i + 2)) := by
      have hl : ((A (i + 2)).re - (A (i + 1)).re) * (u i).re +
          ((A (i + 2)).im - (A (i + 1)).im) * (u i).im = 0 := by linarith
      have e : (dk - dj) * sin (a (i + 2)) = ((A (i + 2)).re - (A (i + 1)).re) * (u (i + 1)).re +
          ((A (i + 2)).im - (A (i + 1)).im) * (u (i + 1)).im := by
        rw [hdj, hdk]
        linear_combination (-(((A (i + 2)).im - (A (i + 1)).im) * (u i).re -
            ((A (i + 2)).re - (A (i + 1)).re) * (u i).im)) * ck -
          ((u (i + 1)).re * (u i).re + (u (i + 1)).im * (u i).im) * hl +
          (((A (i + 2)).re - (A (i + 1)).re) * (u (i + 1)).re +
            ((A (i + 2)).im - (A (i + 1)).im) * (u (i + 1)).im) * hu
      rw [show δj + δk = dk - dj by rw [ej, ek]; ring, e]
      linarith
    exact (mul_pos_iff_of_pos_right sk).1 this
  have hs := h.separated i
  rw [dist] at hs
  have hle : r (i + 1) + r (i + 2) ≤ δj + δk :=
    (pow_le_pow_iff_left₀ (add_pos (h.radius_pos _) (h.radius_pos _)).le hD.le two_ne_zero).1 hs
  have hj := h.radius_pos (i + 1); have hk := h.radius_pos (i + 2)
  have hsb := Real.sin_nonneg_of_mem_Icc (h.bottom i)
  refine ⟨sqj, sqk, ?_, ?_, by rw [dist]; linear_combination (sqj + sqk) / 2⟩
  · by_contra hn
    push Not at hn
    have e : δk ^ 2 ≤ (r (i + 2) + sin (b i)) ^ 2 := by
      linarith [mul_nonneg hk.le hsb, add_sq (r (i + 2)) (sin (b i))]
    have h1 := (abs_le_of_sq_le_sq' e (add_nonneg hk.le hsb)).2
    have e' : sin (b i) ^ 2 ≤ (-δj) ^ 2 := by rw [neg_sq, sqj]; linarith [sq_nonneg (r (i + 1))]
    have h2 := (abs_le_of_sq_le_sq' e' (neg_nonneg.2 hn)).2
    linarith
  · by_contra hn
    push Not at hn
    have e : δj ^ 2 ≤ (r (i + 1) + sin (b i)) ^ 2 := by
      linarith [mul_nonneg hj.le hsb, add_sq (r (i + 1)) (sin (b i))]
    have h1 := (abs_le_of_sq_le_sq' e (add_nonneg hj.le hsb)).2
    have e' : sin (b i) ^ 2 ≤ (-δk) ^ 2 := by rw [neg_sq, sqk]; linarith [sq_nonneg (r (i + 2))]
    have h2 := (abs_le_of_sq_le_sq' e' (neg_nonneg.2 hn)).2
    linarith

/-- The distance functions at the `i`-th corner along its two sides. -/
theorem corner (i : Fin 3) :
    footDistance (a i) (b (i + 1)) (b (i + 2)) ^ 2 = r i ^ 2 + sin (b (i + 1)) ^ 2 ∧
    footDistance (a i) (b (i + 2)) (b (i + 1)) ^ 2 = r i ^ 2 + sin (b (i + 2)) ^ 2 ∧
    0 < footDistance (a i) (b (i + 1)) (b (i + 2)) ∧
    0 < footDistance (a i) (b (i + 2)) (b (i + 1)) := by
  obtain ⟨e1, e2, e3, e4⟩ := fin_three_succ i
  obtain ⟨-, h1, -, h2, -⟩ := h.side (i + 1)
  obtain ⟨h3, -, h4, -, -⟩ := h.side (i + 2)
  rw [e2, e1] at h1 h2
  rw [e3, e4] at h3 h4
  exact ⟨h1, h3, h2, h4⟩

/-- At each corner the three angles have sum below `π`: the vertex is hyperideal. -/
theorem triad_lt_pi (i : Fin 3) : a i + b (i + 1) + b (i + 2) < π := by
  obtain ⟨σ, -, hc⟩ := h.exists_orientation
  have hs := (hc i).2
  have key : ∀ y z, footDistance (a i) y z ^ 2 = r i ^ 2 + sin y ^ 2 →
      0 < footDistance (a i) y z → 0 ≤ sin y → 0 < cos (a i + y) + cos z := by
    intro y z h1 h2 h3
    have h4 : sin y < footDistance (a i) y z :=
      lt_of_pow_lt_pow_left₀ 2 h2.le (by linarith [pow_pos (h.radius_pos i) 2])
    rw [footDistance, lt_div_iff₀ hs] at h4
    rw [Real.cos_add]
    linarith
  have b1 := h.bottom (i + 1); have b2 := h.bottom (i + 2); have ha := (h.angle i).1
  obtain ⟨h1, h2, h3, h4⟩ := h.corner i
  have k1 := key _ _ h1 h3 (Real.sin_nonneg_of_mem_Icc b1)
  have k2 := key _ _ h2 h4 (Real.sin_nonneg_of_mem_Icc b2)
  have aux : ∀ x z, 0 ≤ z → z ≤ π → 0 ≤ x → x ≤ 2 * π → 0 < cos x + cos z →
      x + z < π ∨ π + z < x := by
    intro x z z0 z1 x0 x1 hp
    by_contra hn
    push Not at hn
    rcases le_total x π with hx | hx
    · have := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π - z by linarith) hx (by linarith)
      rw [Real.cos_pi_sub] at this; linarith
    · have := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π - z by linarith)
        (show 2 * π - x ≤ π by linarith) (by linarith)
      rw [Real.cos_pi_sub, Real.cos_two_pi_sub] at this; linarith
  rcases aux _ _ b2.1 b2.2 (add_nonneg ha.1 b1.1) (by linarith [ha.2, b1.2]) k1 with c | c
  · linarith
  rcases aux _ _ b1.1 b1.2 (add_nonneg ha.1 b2.1) (by linarith [ha.2, b2.2]) k2 with c' | c'
  · linarith
  · linarith [ha.2]

/-- The length of a side between its two truncations. -/
theorem arcosh_side (i : Fin 3) :
    log ((footDistance (a (i + 1)) (b i) (b (i + 2)) + sin (b i)) / r (i + 1)) +
      log ((footDistance (a (i + 2)) (b i) (b (i + 1)) + sin (b i)) / r (i + 2)) =
    arcosh ((Complex.normSq (A (i + 1) - A (i + 2)) - r (i + 1) ^ 2 - r (i + 2) ^ 2) /
      (2 * r (i + 1) * r (i + 2))) := by
  obtain ⟨sj, sk, pj, pk, hX⟩ := h.side i
  have hj := h.radius_pos (i + 1); have hk := h.radius_pos (i + 2)
  have hb := Real.sin_nonneg_of_mem_Icc (h.bottom i)
  set δ := footDistance (a (i + 1)) (b i) (b (i + 2))
  set δ' := footDistance (a (i + 2)) (b i) (b (i + 1))
  have one_le : ∀ d r' : ℝ, d ^ 2 = r' ^ 2 + sin (b i) ^ 2 → 0 < d → 0 < r' →
      1 ≤ (d + sin (b i)) / r' := fun d r' e hd hr => by
    rw [one_le_div hr]
    nlinarith
  have h1 := one_le δ _ sj pj hj
  have h2 := one_le δ' _ sk pk hk
  have hE : 0 < (δ + sin (b i)) / r (i + 1) * ((δ' + sin (b i)) / r (i + 2)) := by positivity
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine (Real.arcosh_cosh (Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 h2))).symm.trans ?_
  congr 1
  rw [Real.cosh_log hE, show (Complex.normSq (A (i + 1) - A (i + 2)) - r (i + 1) ^ 2 -
    r (i + 2) ^ 2) = 2 * (δ * δ' + sin (b i) ^ 2) by linarith]
  have hne : δ + sin (b i) ≠ 0 := by positivity
  have hne' : δ' + sin (b i) ≠ 0 := by positivity
  field_simp
  have e1 : r (i + 1) ^ 2 = (δ - sin (b i)) * (δ + sin (b i)) := by linear_combination -sj
  have e2 : r (i + 2) ^ 2 = (δ' - sin (b i)) * (δ' + sin (b i)) := by linear_combination -sk
  linear_combination r (i + 2) ^ 2 * e1 + (δ - sin (b i)) * (δ + sin (b i)) * e2

omit h in
/-- A differentiable value of the Lobachevsky function. -/
theorem hasDerivAt_lobachevsky_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (hs : 0 < sin (f t)) :
    HasDerivAt (fun s => lobachevsky (f s)) (-log (2 * sin (f t)) * f') t :=
  (FigureEightLongitude.hasDerivAt_lobachevsky_of_sin_pos hs).comp t hf

/-- The derivative of the term of one vertical edge. -/
theorem hasDerivAt_verticalEdgeTerm (i : Fin 3) {α β γ : ℝ → ℝ} {α' β' γ' t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) (hγ : HasDerivAt γ γ' t)
    (ea : α t = a i) (eb : β t = b (i + 1)) (ec : γ t = b (i + 2)) :
    HasDerivAt (fun s => verticalEdgeTerm (α s) (β s) (γ s))
      (log (r i) / 2 * α' -
        log ((footDistance (a i) (b (i + 1)) (b (i + 2)) + sin (b (i + 1))) / r i) / 2 * β' -
        log ((footDistance (a i) (b (i + 2)) (b (i + 1)) + sin (b (i + 2))) / r i) / 2 * γ') t := by
  obtain ⟨σ, -, hc⟩ := h.exists_orientation
  have hs := (hc i).2
  obtain ⟨d1, d2, p1, p2⟩ := h.corner i
  have hr := h.radius_pos i
  have b1 := h.bottom (i + 1); have b2 := h.bottom (i + 2); have ha := (h.angle i).1
  have htri := h.triad_lt_pi i
  have ha0 : 0 < a i := ha.1.lt_of_ne fun e => by simp [← e] at hs
  have s1 : 0 < sin ((π - a i + b (i + 1) + b (i + 2)) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [b1.1, b2.1]) (by linarith)
  have s2 : 0 < sin ((π - a i + b (i + 1) - b (i + 2)) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [b1.1]) (by linarith [b2.1])
  have s3 : 0 < sin ((π - a i - b (i + 1) + b (i + 2)) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [b2.1]) (by linarith [b1.1])
  have s4 : 0 < sin ((π - a i - b (i + 1) - b (i + 2)) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [b1.1, b2.1])
  have D1 := hasDerivAt_lobachevsky_comp ((((hα.const_sub π).add hβ).add hγ).div_const 2)
    (by simpa [ea, eb, ec] using s1)
  have D2 := hasDerivAt_lobachevsky_comp ((((hα.const_sub π).add hβ).sub hγ).div_const 2)
    (by simpa [ea, eb, ec] using s2)
  have D3 := hasDerivAt_lobachevsky_comp ((((hα.const_sub π).sub hβ).add hγ).div_const 2)
    (by simpa [ea, eb, ec] using s3)
  have D4 := hasDerivAt_lobachevsky_comp ((((hα.const_sub π).sub hβ).sub hγ).div_const 2)
    (by simpa [ea, eb, ec] using s4)
  have D0 := hasDerivAt_lobachevsky_comp hα (by rw [ea]; exact hs)
  simp only [Pi.add_apply, Pi.sub_apply, ea, eb, ec] at D0 D1 D2 D3 D4
  refine ((D0.add (((D1.add D2).add D3).add D4)).div_const 2).congr_deriv ?_
  set L1 := log (2 * sin ((π - a i + b (i + 1) + b (i + 2)) / 2))
  set L2 := log (2 * sin ((π - a i + b (i + 1) - b (i + 2)) / 2))
  set L3 := log (2 * sin ((π - a i - b (i + 1) + b (i + 2)) / 2))
  set L4 := log (2 * sin ((π - a i - b (i + 1) - b (i + 2)) / 2))
  -- twice the product of two sines is a sum of two cosines
  have two : ∀ x y : ℝ, 0 < sin x → 0 < sin y →
      log (2 * sin x) + log (2 * sin y) = log (2 * (cos (x - y) - cos (x + y))) :=
    fun x y hx hy => by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.two_mul_sin_mul_sin]
    congr 1; ring
  set δ := footDistance (a i) (b (i + 1)) (b (i + 2)) with hδ
  set δ' := footDistance (a i) (b (i + 2)) (b (i + 1)) with hδ'
  have cδ : cos (a i) * cos (b (i + 1)) + cos (b (i + 2)) = δ * sin (a i) := by
    rw [hδ, footDistance, div_mul_cancel₀ _ hs.ne']
  have cδ' : cos (a i) * cos (b (i + 2)) + cos (b (i + 1)) = δ' * sin (a i) := by
    rw [hδ', footDistance, div_mul_cancel₀ _ hs.ne']
  have m1 : L1 + L2 = log (2 * sin (a i)) + log (δ + sin (b (i + 1))) := by
    rw [two _ _ s1 s2, ← Real.log_mul (by positivity)
      (by linarith [Real.sin_nonneg_of_mem_Icc b1])]
    congr 1
    rw [show (π - a i + b (i + 1) + b (i + 2)) / 2 - (π - a i + b (i + 1) - b (i + 2)) / 2 =
      b (i + 2) by ring, show (π - a i + b (i + 1) + b (i + 2)) / 2 +
      (π - a i + b (i + 1) - b (i + 2)) / 2 = π - (a i - b (i + 1)) by ring, Real.cos_pi_sub,
      Real.cos_sub]
    linear_combination 2 * cδ
  have m2 : L1 + L3 = log (2 * sin (a i)) + log (δ' + sin (b (i + 2))) := by
    rw [two _ _ s1 s3, ← Real.log_mul (by positivity)
      (by linarith [Real.sin_nonneg_of_mem_Icc b2])]
    congr 1
    rw [show (π - a i + b (i + 1) + b (i + 2)) / 2 - (π - a i - b (i + 1) + b (i + 2)) / 2 =
      b (i + 1) by ring, show (π - a i + b (i + 1) + b (i + 2)) / 2 +
      (π - a i - b (i + 1) + b (i + 2)) / 2 = π - (a i - b (i + 2)) by ring, Real.cos_pi_sub,
      Real.cos_sub]
    linear_combination 2 * cδ'
  have hlow : ∀ d y, d ^ 2 = r i ^ 2 + sin y ^ 2 → 0 < d → 0 ≤ sin y →
      0 < d + sin y ∧ 0 < d - sin y ∧ log (d - sin y) = 2 * log (r i) - log (d + sin y) :=
    fun d y e hd hy => by
      have hp : 0 < d + sin y := by linarith
      have hm : 0 < d - sin y :=
        sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 hd.le (by linarith [pow_pos hr 2]))
      refine ⟨hp, hm, ?_⟩
      rw [eq_sub_iff_add_eq, ← Real.log_mul hm.ne' hp.ne', ← Real.log_rpow hr]
      congr 1
      rw [Real.rpow_two]
      linear_combination e
  obtain ⟨u1, v1, w1⟩ := hlow δ _ d1 p1 (Real.sin_nonneg_of_mem_Icc b1)
  obtain ⟨u2, v2, w2⟩ := hlow δ' _ d2 p2 (Real.sin_nonneg_of_mem_Icc b2)
  have m3 : L3 + L4 = log (2 * sin (a i)) + log (δ - sin (b (i + 1))) := by
    rw [two _ _ s3 s4, ← Real.log_mul (by positivity) v1.ne']
    congr 1
    rw [show (π - a i - b (i + 1) + b (i + 2)) / 2 - (π - a i - b (i + 1) - b (i + 2)) / 2 =
      b (i + 2) by ring, show (π - a i - b (i + 1) + b (i + 2)) / 2 +
      (π - a i - b (i + 1) - b (i + 2)) / 2 = π - (a i + b (i + 1)) by ring, Real.cos_pi_sub,
      Real.cos_add]
    linear_combination 2 * cδ
  have m4 : L2 + L4 = log (2 * sin (a i)) + log (δ' - sin (b (i + 2))) := by
    rw [two _ _ s2 s4, ← Real.log_mul (by positivity) v2.ne']
    congr 1
    rw [show (π - a i + b (i + 1) - b (i + 2)) / 2 - (π - a i - b (i + 1) - b (i + 2)) / 2 =
      b (i + 1) by ring, show (π - a i + b (i + 1) - b (i + 2)) / 2 +
      (π - a i - b (i + 1) - b (i + 2)) / 2 = π - (a i + b (i + 2)) by ring, Real.cos_pi_sub,
      Real.cos_add]
    linear_combination 2 * cδ'
  rw [Real.log_div u1.ne' hr.ne', Real.log_div u2.ne' hr.ne']
  linear_combination (α' / 4 - β' / 4) * m1 + (α' / 4 + β' / 4) * m3 - γ' / 4 * m2 +
    γ' / 4 * m4 + (α' / 4 + β' / 4) * w1 + γ' / 4 * w2

/-- **The derivative of the volume expression.** -/
theorem hasDerivAt_volume {α β : Fin 3 → ℝ → ℝ} {α' β' : Fin 3 → ℝ} {t : ℝ}
    (hα : ∀ i, HasDerivAt (α i) (α' i) t) (hβ : ∀ i, HasDerivAt (β i) (β' i) t)
    (ea : ∀ i, α i t = a i) (eb : ∀ i, β i t = b i) :
    HasDerivAt (fun s => oneIdealVertexVolume (fun i => α i s) fun i => β i s)
      (∑ i, (log (r i) / 2 * α' i -
        arcosh ((Complex.normSq (A (i + 1) - A (i + 2)) - r (i + 1) ^ 2 - r (i + 2) ^ 2) /
          (2 * r (i + 1) * r (i + 2))) / 2 * β' i)) t := by
  refine (((h.hasDerivAt_verticalEdgeTerm 0 (hα 0) (hβ 1) (hβ 2) (ea 0) (eb 1) (eb 2)).add
    (h.hasDerivAt_verticalEdgeTerm 1 (hα 1) (hβ 2) (hβ 0) (ea 1) (eb 2) (eb 0))).add
    (h.hasDerivAt_verticalEdgeTerm 2 (hα 2) (hβ 0) (hβ 1) (ea 2) (eb 0) (eb 1))).congr_deriv ?_
  rw [Fin.sum_univ_three, ← h.arcosh_side 0, ← h.arcosh_side 1, ← h.arcosh_side 2]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

end OneIdealVertexPicture

end Hyperbolic
