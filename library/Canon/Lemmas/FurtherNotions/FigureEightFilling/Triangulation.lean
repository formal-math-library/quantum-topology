/-
A degree-one ideal triangulation with a filled cusp.
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.FurtherNotions.FigureEightFilling.Gluing
import Canon.Lemmas.FurtherNotions.IdealDegree.CountOfDegreeOne
import Canon.Lemmas.FurtherNotions.IdealDegree.EdgeIdealization
import Canon.Lemmas.FurtherNotions.IdealDegree.FilledCusps

/-!
# A degree-one ideal triangulation with a filled cusp

The gluing of four tetrahedra for the Whitehead link is the gluing of a degree-one ideal
triangulation of the complement of the figure-eight knot, which is a Dehn filling of that of the
link. The ideal simplices cover the complement with a constant degree. As their volumes are at most
that of the regular one, and there are only twice as many as in the triangulation by two regular
ones, the degree is one. At the vertex of the filled cusp the map is not continuous.

## Main results

* `FurtherNotions.FigureEightFilling.abs_wignerShape_le`: the volumes of ideal tetrahedra.
* `FurtherNotions.FigureEightFilling.ae_coveringDegree_eq_one`
* `FurtherNotions.FigureEightFilling.exists_degreeOneTriangulation`
-/

noncomputable section

open Hyperbolic FiniteTypeFoundations FiniteTypeFoundations.Whitehead FurtherTheorems.FigureEight
open CompleteStructure Filter Topology
open scoped Real MatrixGroups OnePoint

namespace FurtherNotions.FigureEightFilling

/-! ### Volumes -/

/-- The Lobachevsky function is positive between zero and a right angle. -/
theorem lobachevsky_pos {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) : 0 < lobachevsky x := by
  have h := sum_lobachevsky_pos (α := π / 2 - x) (β := π / 2 - x) (γ := 2 * x) (by linarith)
    (by linarith) (by linarith) (by ring)
  have h2 := two_mul_lobachevsky_sub_two_mul (π / 2 - x)
  rw [show π / 2 - (π / 2 - x) = x by ring, show 2 * (π / 2 - x) = π - 2 * x by ring,
    lobachevsky_pi_sub] at h2
  linarith

/-- An obtuse ideal tetrahedron has less than the greatest volume. -/
theorem sum_lobachevsky_lt {α β γ : ℝ} (hα : π / 2 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) :
    lobachevsky α + lobachevsky β + lobachevsky γ < 3 * lobachevsky (π / 3) := by
  have hp := lobachevsky_pos (x := π - α) (by linarith) (by linarith)
  rw [lobachevsky_pi_sub] at hp
  have h1 := lobachevsky_add_le_two_mul_midpoint hβ.le hγ.le (by linarith)
  have h2 := lobachevsky_le_lobachevsky_pi_div_six (θ := (β + γ) / 2) (by linarith) (by linarith)
  have h3 := lobachevsky_pi_div_six
  linarith

/-- **The volume of an ideal tetrahedron** is at most that of the regular one, and less if the
shape has negative real part. -/
theorem abs_wignerShape_le (z : PreBloch.Shape) (hz : z.1.im ≠ 0) :
    |wignerShape z| ≤ 3 * lobachevsky (π / 3) ∧
      (z.1.re < 0 → |wignerShape z| < 3 * lobachevsky (π / 3)) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h, hre, hw⟩ : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = π ∧
      (angleVertex α β γ).re = z.1.re ∧
        |wignerShape z| = lobachevsky α + lobachevsky β + lobachevsky γ := by
    rcases hz.lt_or_gt with him | him
    · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq (w := (starRingEnd ℂ) z.1)
        (by simpa using him)
      exact ⟨α, β, γ, hα, hβ, hγ, h, by rw [hw, Complex.conj_re], by
        rw [wignerShape_eq_neg_sum_lobachevsky hα hβ hγ h him hw.symm, abs_neg,
          abs_of_pos (sum_lobachevsky_pos hα hβ hγ h)]⟩
    · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq him
      exact ⟨α, β, γ, hα, hβ, hγ, h, by rw [hw], by
        rw [wignerShape_eq_sum_lobachevsky hα hβ hγ h hw.symm,
          abs_of_pos (sum_lobachevsky_pos hα hβ hγ h)]⟩
  rw [hw]
  refine ⟨lobachevsky_add_add_le hα hβ hγ h, fun hz => sum_lobachevsky_lt ?_ hβ hγ h⟩
  by_contra! hle
  rw [← hre, angleVertex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hz
  exact hz.not_ge (mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hβ.le (by linarith))
    (Real.sin_nonneg_of_nonneg_of_le_pi hγ.le (by linarith)))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩))

/-- Ideal tetrahedra, one of them obtuse, have less volume than as many regular ones. -/
theorem sum_abs_wignerShape_lt {n : ℕ} (s : Fin n → PreBloch.Shape) (h : ∀ t, (s t).1.im ≠ 0)
    {t₀ : Fin n} (h₀ : (s t₀).1.re < 0) :
    0 < ∑ t, |wignerShape (s t)| ∧ ∑ t, |wignerShape (s t)| < n * (3 * lobachevsky (π / 3)) := by
  refine ⟨(abs_pos.2 fun e => h t₀ ?_).trans_le (Finset.single_le_sum
    (f := fun t => |wignerShape (s t)|) (fun t _ => abs_nonneg _) (Finset.mem_univ t₀)), ?_⟩
  · have h1 := sign_blochWignerHom_symbol (s t₀)
    rwa [blochWignerHom_symbol, e, sign_zero, eq_comm, sign_eq_zero_iff] at h1
  · refine (Finset.sum_lt_sum (fun t _ => (abs_wignerShape_le (s t) (h t)).1)
      ⟨t₀, Finset.mem_univ _, (abs_wignerShape_le _ (h t₀)).2 h₀⟩).trans_eq ?_
    simp

/-! ### Shapes -/

variable {b : ℂ}

/-- The parameter of the points at infinity. -/
theorem parameter_ne (hb : b ^ 2 = 3 * omega * (1 - b)) : b ≠ 0 ∧ omega + 2 - b ≠ 0 := by
  have ho := omega_sq
  refine ⟨?_, fun e => ?_⟩
  · rintro rfl
    grind
  · obtain rfl : b = omega + 2 := by linear_combination -e
    grind

/-- The four corners of each tetrahedron have different points at infinity. -/
theorem injective_points (hb : b ^ 2 = 3 * omega * (1 - b)) (t : Fin 4) :
    Function.Injective (points b t) := by
  have ho := omega_sq
  obtain ⟨h0, h1⟩ := parameter_ne hb
  have h2 : 2 * b ≠ omega + 2 := by intro h; grind
  have h3 : omega ≠ -2 := by intro h; grind
  intro i j h
  fin_cases t <;> fin_cases i <;> fin_cases j <;> simp [points] at h ⊢ <;> grind

/-- The cross-ratios of the four tetrahedra. -/
theorem crossRatio_points (h : b ≠ 0 ∧ omega + 2 - b ≠ 0) (t : Fin 4) :
    PreBloch.crossRatio (points b t 0) (points b t 1) (points b t 2) (points b t 3) =
      ![((omega + 2 - b) / b)⁻¹, (omega + 2 - b) / b, -((omega + 2 - b) / b)⁻¹,
        -((omega + 2 - b) / b)] t := by
  obtain ⟨h0, h1⟩ := h
  have e0 : -omega - 1 - (1 - b) = b - (omega + 2) := by ring
  have e1 : b - (omega + 2) ≠ 0 := fun e => h1 (by linear_combination -e)
  have e2 : -omega - (b - omega) = -b := by ring
  fin_cases t <;> simp [points, PreBloch.crossRatio, PreBloch.det, PreBloch.coord, e0, e2] <;>
    field_simp <;> ring

/-- The shape of the second tetrahedron. -/
theorem shape_spec (hb : b ^ 2 = 3 * omega * (1 - b)) :
    0 < ((omega + 2 - b) / b).im ∧ ((omega + 2 - b) / b)⁻¹.im < 0 ∧
      ((omega + 2 - b) / b).re ≠ 0 := by
  have ho := omega_sq
  obtain ⟨h0, h1⟩ := parameter_ne hb
  have hz0 : (omega + 2 - b) / b ≠ 0 := div_ne_zero h1 h0
  have hz : (omega + 2 - b) / b - ((omega + 2 - b) / b)⁻¹ = omega := by
    rw [inv_div]
    field_simp
    grind
  generalize (omega + 2 - b) / b = z at hz0 hz
  have hn := Complex.normSq_pos.2 hz0
  have him : 0 < z.im := by
    have h2 := congrArg Complex.im hz
    have h3 : (0 : ℝ) < √3 := by positivity
    simp only [Complex.sub_im, Complex.inv_im, omega] at h2
    by_contra! hle
    have := div_nonneg (neg_nonneg.2 hle) hn.le
    linarith
  refine ⟨him, ?_, fun e => ?_⟩
  · rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos him) hn
  · have h2 : z ^ 2 = omega * z + 1 := by
      rw [← hz, sub_mul, inv_mul_cancel₀ hz0]
      ring
    have h3 := congrArg Complex.im h2
    simp [sq, omega, e] at h3
    exact him.ne' h3

/-! ### The triangulation -/

/-- **The four tetrahedra cover the complement of the figure-eight knot once.** -/
theorem ae_coveringDegree_eq_one (hb : b ^ 2 = 3 * omega * (1 - b))
    {f : octGluing.Space → CuspCompactification model.Γ} (I : IdealizationData model.Γ octGluing f)
    (hI : I.point = points b) :
    ∀ᵐ p : Hyperbolic.UpperHalfSpace, I.coveringDegree (fun t => -octSign t) p = 1 := by
  obtain ⟨m, l, g, a, b', h⟩ := exists_isCuspCoordinates
  obtain ⟨c, hc, hD⟩ := IdealDegree.exists_ae_coveringDegree_eq isOriented_model h
    (ε := fun t => -octSign t) ⟨by decide, by decide⟩ I
  obtain ⟨him, hinv, hre⟩ := shape_spec hb
  have hs (t : Fin 4) : (I.shape t).1 = ![((omega + 2 - b) / b)⁻¹, (omega + 2 - b) / b,
      -((omega + 2 - b) / b)⁻¹, -((omega + 2 - b) / b)] t := by
    rw [← crossRatio_points (parameter_ne hb), ← hI]
    rfl
  have hsign (t : Fin 4) : ((SignType.sign (I.shape t).1.im : ℤ) : ℝ) = -octSign t := by
    rw [hs]
    generalize (omega + 2 - b) / b = z at him hinv
    fin_cases t <;> simp [octSign, him, hinv, -Complex.inv_im]
  -- the volumes add up to a multiple of the volume of the complement
  have hL := lobachevsky_pi_div_three_bounds.1
  have hval : ∑ t : Fin 4, |wignerShape (I.shape t)| = c * (6 * lobachevsky (π / 3)) := by
    rw [volume_model, ENNReal.toReal_ofReal (by linarith), map_sum] at hD
    rw [← hD]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul, zsmul_eq_mul, Int.cast_neg, ← hsign, ← sign_blochWignerHom_symbol,
      blochWignerHom_symbol, SignType.intCast_cast, sign_mul_self]
  have him' (t : Fin 4) : (I.shape t).1.im ≠ 0 := fun e => by
    have h1 := hsign t
    rw [e] at h1
    fin_cases t <;> simp [octSign] at h1
  have hlt : ∃ t : Fin 4, (I.shape t).1.re < 0 := by
    rcases hre.lt_or_gt with hz | hz
    · exact ⟨1, by rw [hs]; exact hz⟩
    · exact ⟨3, by rw [hs]; simpa using hz⟩
  obtain ⟨h0, h2⟩ := sum_abs_wignerShape_lt I.shape him' hlt.choose_spec
  rw [hval] at h0 h2
  have h0' : (0 : ℝ) < c := pos_of_mul_pos_left h0 (by linarith)
  have h2' : (c : ℝ) < 2 := by
    by_contra! hc
    norm_num at h2
    nlinarith
  have h0'' : 0 < c := by exact_mod_cast h0'
  have h2'' : c < 2 := by exact_mod_cast h2'
  obtain rfl : c = 1 := by omega
  exact hc

/-- **A degree-one ideal triangulation with a filled cusp.** The complement of the figure-eight knot
has one with the gluing of the Whitehead link, and no continuous map agrees with its map off the
vertices. -/
theorem exists_degreeOneTriangulation :
    ∃ R : DegreeOneTriangulation model.Γ, R.gluing = octGluing ∧
      ¬ ∃ φ : R.gluing.Space → CuspCompactification model.Γ, Continuous φ ∧
        ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
          φ (R.gluing.toSpace t x) = R.map (R.gluing.toSpace t x) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (9 * omega ^ 2 + 12 * omega) two_pos
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b ^ 2 = 3 * omega * (1 - b) :=
    ⟨(s - 3 * omega) / 2, by linear_combination hs / 4⟩
  obtain ⟨f, I, hI, hmem, hlim⟩ := IdealDegree.exists_idealizationData isOriented_model
    (K := octGluing) (injective_points hb) (y := edgePoint) (isGlued hb)
  refine ⟨⟨octGluing, fun t => -octSign t, ⟨by decide, by decide⟩, f, I, by rwa [hI], by rwa [hI],
    ae_coveringDegree_eq_one hb I hI⟩, rfl, ?_⟩
  rintro ⟨φ, hφ, hf⟩
  obtain ⟨m, l, g, a, b', h⟩ := exists_isCuspCoordinates
  have hp := IdealDegree.isParabolicFixedPoint_of_continuous isOriented_model h I hφ hf
    (t := (1 : Fin 4)) (i := 1) (by rw [hI]; exact hlim _ _)
  rw [hI] at hp
  have := IdealDegree.trace_im_eq_zero isOriented_model hp (A := matH)
    ⟨[3, 2], by decide, fun p => (coord_smul p).2.2⟩ (moebiusAtInfinity_matH hb).2.1
  have h3 : (0 : ℝ) < √3 := by positivity
  simp [Matrix.trace_fin_two, matH, omega] at this
  linarith

end FurtherNotions.FigureEightFilling

end
