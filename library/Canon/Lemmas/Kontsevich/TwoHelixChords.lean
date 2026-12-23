import Canon.Lemmas.Tangle.StrandExamples
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Prod.Lex

/-!
# The horizontal chords of a twist of two strands

The two strands of `TangleB.twoHelix` turn around a common axis through the angle `a` while they
descend at constant speed.  This file collects what the Kontsevich integral needs to know about
this curve: the complex coordinate `x + i y` and the height along the strands with their
derivatives, the one horizontal chord at each level, the logarithmic derivative of the difference
of the complex coordinates of its end points, and the integral over the levels.
-/

open Set MeasureTheory

namespace TangleB

variable (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)

/-- The complex coordinate `x + i y` along a strand of `TangleB.twoHelix`. -/
theorem twoHelix_planar (i : Fin 2) (s : ℝ) :
    (⟨((twoHelix h hh a ha).arc i s).1, ((twoHelix h hh a ha).arc i s).2.1⟩ : ℂ) =
      (1 / 2 : ℂ) +
        (twoHelixRadius i : ℂ) * Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) := by
  rw [twoHelix_arc]
  have e : (a : ℂ) * Complex.I * (s : ℂ) = ((a * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, e2]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]

/-- The height along a strand of `TangleB.twoHelix` decreases at constant speed. -/
theorem twoHelix_arc_height (i : Fin 2) (s : ℝ) :
    ((twoHelix h hh a ha).arc i s).2.2 = h * (1 - s) :=
  rfl

/-- The derivative of the height along a strand of `TangleB.twoHelix`. -/
theorem hasDerivAt_twoHelix_height (i : Fin 2) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((twoHelix h hh a ha).arc i s).2.2) (-h) s :=
  (((hasDerivAt_id' s).const_sub 1).const_mul h).congr_deriv (by ring)

/-- The derivative of the complex coordinate along a strand of `TangleB.twoHelix`. -/
theorem hasDerivAt_twoHelix_planar (i : Fin 2) (s : ℝ) :
    HasDerivAt (fun s : ℝ =>
        (⟨((twoHelix h hh a ha).arc i s).1, ((twoHelix h hh a ha).arc i s).2.1⟩ : ℂ))
      ((twoHelixRadius i : ℂ) * ((a : ℂ) * Complex.I) *
        Complex.exp ((a : ℂ) * Complex.I * (s : ℂ))) s := by
  have e : (fun s : ℝ =>
      (⟨((twoHelix h hh a ha).arc i s).1, ((twoHelix h hh a ha).arc i s).2.1⟩ : ℂ)) =
      fun s : ℝ => (1 / 2 : ℂ) +
        (twoHelixRadius i : ℂ) * Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) :=
    funext fun s => twoHelix_planar h hh a ha i s
  rw [e]
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have h2 := (h1.const_mul ((a : ℂ) * Complex.I)).cexp
  exact ((h2.const_mul (twoHelixRadius i : ℂ)).const_add (1 / 2 : ℂ)).congr_deriv (by ring)

/-- The coefficient of `dt` in `(dz₀ - dz₁) / (z₀ - z₁)` for the two points of `TangleB.twoHelix`
of parameter `s`, both moving with the height `t`: the derivatives with respect to the parameter
divided by the derivative `-h` of the height, over the difference of the complex coordinates. -/
theorem twoHelix_chordForm (s : ℝ) :
    ((twoHelixRadius 0 : ℂ) * ((a : ℂ) * Complex.I) *
          Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) / ((-h : ℝ) : ℂ) -
        (twoHelixRadius 1 : ℂ) * ((a : ℂ) * Complex.I) *
          Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) / ((-h : ℝ) : ℂ)) /
      ((⟨((twoHelix h hh a ha).arc 0 s).1, ((twoHelix h hh a ha).arc 0 s).2.1⟩ : ℂ) -
        ⟨((twoHelix h hh a ha).arc 1 s).1, ((twoHelix h hh a ha).arc 1 s).2.1⟩) =
      -((a : ℂ) * Complex.I) / (h : ℂ) := by
  rw [twoHelix_planar, twoHelix_planar]
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he : Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hr : (twoHelixRadius 0 : ℂ) - (twoHelixRadius 1 : ℂ) ≠ 0 := by
    rw [sub_ne_zero, Ne, Complex.ofReal_inj]
    exact fun h' => absurd (twoHelixRadius_injective h') (by decide)
  have hden : (1 / 2 : ℂ) + (twoHelixRadius 0 : ℂ) *
      Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) -
      ((1 / 2 : ℂ) + (twoHelixRadius 1 : ℂ) *
        Complex.exp ((a : ℂ) * Complex.I * (s : ℂ))) =
      ((twoHelixRadius 0 : ℂ) - (twoHelixRadius 1 : ℂ)) *
        Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) := by
    ring
  rw [hden]
  push_cast
  field_simp
  ring

/-- The horizontal chords of `TangleB.twoHelix` at the height `τ`: a pair of points of the
strands at that height, listed in the lexicographic order, is the pair of the points of
parameter `1 - τ / h` on the first and on the second strand. -/
theorem twoHelix_chord_iff (τ : ℝ) (q : (Fin 2 × ℝ) × (Fin 2 × ℝ)) :
    (q.1.2 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 ∧
        ((twoHelix h hh a ha).arc q.1.1 q.1.2).2.2 = τ ∧
        ((twoHelix h hh a ha).arc q.2.1 q.2.2).2.2 = τ ∧ toLex q.1 < toLex q.2) ↔
      τ ∈ Icc (0 : ℝ) h ∧ q = ((0, 1 - τ / h), (1, 1 - τ / h)) := by
  simp only [twoHelix_arc_height]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have e1 : q.1.2 = 1 - τ / h := by
      rw [← h3]
      field_simp
      ring
    have e2 : q.2.2 = 1 - τ / h := by
      rw [← h4]
      field_simp
      ring
    have hτ : τ ∈ Icc (0 : ℝ) h := by
      rw [← h3]
      constructor
      · exact mul_nonneg hh.le (by linarith [h1.2])
      · nlinarith [h1.1]
    refine ⟨hτ, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex] at h5
    have h6 : q.1.1 < q.2.1 := by
      rcases h5 with h5 | ⟨-, h5⟩
      · exact h5
      · rw [e1, e2] at h5
        exact absurd h5 (lt_irrefl _)
    have h7 : q.1.1 = 0 ∧ q.2.1 = 1 := by
      have := q.1.1.2
      have := q.2.1.2
      have h8 : (q.1.1 : ℕ) < q.2.1 := h6
      constructor <;> ext <;> simp <;> omega
    exact Prod.ext (Prod.ext h7.1 e1) (Prod.ext h7.2 e2)
  · rintro ⟨hτ, rfl⟩
    have hs : 1 - τ / h ∈ Icc (0 : ℝ) 1 := by
      constructor
      · rw [sub_nonneg, div_le_one hh]
        exact hτ.2
      · have := div_nonneg hτ.1 hh.le
        linarith
    refine ⟨hs, hs, ?_, ?_, ?_⟩
    · show h * (1 - (1 - τ / h)) = τ
      field_simp
      ring
    · show h * (1 - (1 - τ / h)) = τ
      field_simp
      ring
    · rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl (show (0 : Fin 2) < 1 by decide)

/-- The integral of a function with the constant value `c` over a set of single levels `τ` that
consists of the levels strictly between `0` and `h`. -/
theorem setIntegral_level_eq (hh : 0 < h) {S : Set (Fin 1 → ℝ)}
    (hS : ∀ τ, τ ∈ S ↔ 0 < τ 0 ∧ τ 0 < h) {F : (Fin 1 → ℝ) → ℂ} {c : ℂ}
    (hF : ∀ τ ∈ S, F τ = c) : ∫ τ in S, F τ = (h : ℂ) * c := by
  have hSe : S = Set.pi Set.univ fun _ : Fin 1 => Ioo (0 : ℝ) h := by
    ext τ
    rw [hS, Set.mem_univ_pi]
    constructor
    · intro hτ j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact hτ
    · intro hτ
      exact hτ 0
  have hmeas : MeasurableSet S := by
    rw [hSe]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [setIntegral_congr_fun hmeas hF, setIntegral_const, Complex.real_smul]
  congr 2
  rw [hSe, Measure.real, Real.volume_pi_Ioo]
  simp [hh.le]

/-- The coefficient of the chord between the two strands of `TangleB.twoHelix` in degree one:
`1 / (2πi)` times the length `h` of the interval of levels times the value of the integrand,
which is the product of the two signs `-1` and of the form `-(a i) / h` of the chord. -/
theorem twoHelix_coefficient_value (hh : 0 < h) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 1 *
        ((h : ℂ) * (-1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ)))) =
      -(a : ℂ) / (2 * (Real.pi : ℂ)) := by
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [pow_one]
  field_simp

/-- The area of the triangle `0 < y < x < h` of the plane is `h² / 2`. -/
theorem volume_triangle (hh : 0 < h) :
    volume {p : ℝ × ℝ | p.2 < p.1 ∧ 0 < p.2 ∧ p.1 < h} = ENNReal.ofReal (h ^ 2 / 2) := by
  have e : {p : ℝ × ℝ | p.2 < p.1 ∧ 0 < p.2 ∧ p.1 < h} =
      regionBetween (fun _ => (0 : ℝ)) (fun x => x) (Ioo 0 h) := by
    ext p
    simp only [regionBetween, Set.mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h2.trans h1, h3⟩, h2, h1⟩
    · rintro ⟨⟨-, h3⟩, h2, h1⟩
      exact ⟨h1, h2, h3⟩
  have h1 := volume_regionBetween_eq_integral (μ := (volume : Measure ℝ))
    (f := fun _ => (0 : ℝ)) (g := fun x => x) (s := Ioo 0 h)
    (integrableOn_const (by simp)) (continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo (fun x hx => hx.1.le)
  rw [e, Measure.volume_eq_prod, h1]
  congr 1
  have h2 : ∫ y in Ioo 0 h, ((fun x : ℝ => x) - fun _ : ℝ => (0 : ℝ)) y =
      ∫ y in (0 : ℝ)..h, y := by
    rw [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
    simp
  rw [h2, integral_id]
  ring

/-- The set of the pairs of levels `h > τ 0 > τ 1 > 0` has the volume `h² / 2`. -/
theorem volume_two_levels (hh : 0 < h) :
    volume {τ : Fin 2 → ℝ | τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h} = ENNReal.ofReal (h ^ 2 / 2) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 ∧ 0 < p.2 ∧ p.1 < h} :=
    (measurableSet_lt measurable_snd measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_fst measurable_const))
  have h1 := (volume_preserving_finTwoArrow ℝ).measure_preimage hm.nullMeasurableSet
  rw [← volume_triangle h hh, ← h1]
  rfl

/-- The integral of a function with the constant value `c` over a set of pairs of levels that
consists of the pairs `h > τ 0 > τ 1 > 0`. -/
theorem setIntegral_two_levels_eq (hh : 0 < h) {S : Set (Fin 2 → ℝ)}
    (hS : ∀ τ, τ ∈ S ↔ τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h) {F : (Fin 2 → ℝ) → ℂ} {c : ℂ}
    (hF : ∀ τ ∈ S, F τ = c) : ∫ τ in S, F τ = ((h : ℂ) ^ 2 / 2) * c := by
  have hSe : S = {τ : Fin 2 → ℝ | τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h} := Set.ext hS
  have hmeas : MeasurableSet S := by
    rw [hSe]
    exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
        (measurableSet_lt (measurable_pi_apply 0) measurable_const))
  rw [setIntegral_congr_fun hmeas hF, setIntegral_const, Complex.real_smul]
  congr 1
  rw [hSe, Measure.real, volume_two_levels h hh, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

/-- The coefficient of the two parallel chords between the two strands of `TangleB.twoHelix` in
degree two: `1 / (2πi)²` times the area `h² / 2` of the triangle of the pairs of levels times
the value of the integrand, the square of the product of the two signs `-1` and of the form
`-(a i) / h` of a chord. -/
theorem twoHelix_coefficient_value_two (hh : 0 < h) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 *
        ((h : ℂ) ^ 2 / 2 * ((-1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ))) *
          (-1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ))))) =
      ((a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2 := by
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp

end TangleB
