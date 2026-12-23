/-
An equation in space and time whose zeros are two discs joined by half-twisted bands.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.MovieCobordism
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot

/-!
# The equation of two discs with `k` bands

In the half-plane at the angle `θ` about the third axis take the complex coordinate
`ζ = r² - s - i z` around a point that moves away from the axis with the parameter `s`.  The
equation `ζ² = λ (1 - e^{i k θ}) - 1`, with a weight `λ` that grows from `0` to `1`, cuts out two
parallel circles for small `s` and a torus link for large `s`.

## Main definitions

* `FurtherProofs.HaydenSundberg.restTime`: a time at rest near the ends of the unit interval.
* `FurtherProofs.HaydenSundberg.axisDir`: the direction about the third axis.
* `FurtherProofs.HaydenSundberg.bandEq`: the equation.
-/

open scoped ContDiff
open Set Filter Topology
open Braid.ClosedBraid (cyl)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A time at rest near and beyond the ends of the unit interval, the time itself away from
them. -/
def restTime : ℝ → ℝ :=
  (Knot.exists_restTime (show (0 : ℝ) < 1 / 8 by norm_num)).choose

theorem contDiff_restTime : ContDiff ℝ ∞ restTime :=
  (Knot.exists_restTime (show (0 : ℝ) < 1 / 8 by norm_num)).choose_spec.1

theorem exists_restTime_eq : ∃ ε > 0, (∀ t < ε, restTime t = 0) ∧ ∀ t > 1 - ε, restTime t = 1 := by
  obtain ⟨-, h0, h1, ⟨ε, hε, h, h'⟩, -⟩ :=
    (Knot.exists_restTime (show (0 : ℝ) < 1 / 8 by norm_num)).choose_spec
  exact ⟨ε, hε, fun t ht => (h t ht).trans h0, fun t ht => (h' t ht).trans h1⟩

theorem restTime_mem (t : ℝ) : restTime t ∈ Icc (0 : ℝ) 1 :=
  (Knot.exists_restTime (show (0 : ℝ) < 1 / 8 by norm_num)).choose_spec.2.2.2.2.1 t

theorem restTime_cases (t : ℝ) : restTime t = t ∨ (t ≤ 1 / 8 ∧ restTime t ≤ 1 / 8) ∨
    (1 - 1 / 8 ≤ t ∧ 1 - 1 / 8 ≤ restTime t) :=
  (Knot.exists_restTime (show (0 : ℝ) < 1 / 8 by norm_num)).choose_spec.2.2.2.2.2 t

theorem restTime_of_nonpos {t : ℝ} (h : t ≤ 0) : restTime t = 0 :=
  let ⟨_, hε, h', _⟩ := exists_restTime_eq
  h' t (h.trans_lt hε)

theorem restTime_of_one_le {t : ℝ} (h : 1 ≤ t) : restTime t = 1 :=
  let ⟨_, hε, _, h'⟩ := exists_restTime_eq
  h' t (by linarith)

theorem restTime_eq_self {t : ℝ} (h : 1 / 8 < t) (h' : t < 7 / 8) : restTime t = t := by
  rcases restTime_cases t with e | e | e
  · exact e
  · linarith [e.1]
  · linarith [e.1]

theorem restTime_le {t : ℝ} (h : t ≤ 1 / 8) : restTime t ≤ 1 / 8 := by
  rcases restTime_cases t with e | e | e
  · linarith
  · exact e.2
  · linarith [e.1]

theorem le_restTime {t : ℝ} (h : 7 / 8 ≤ t) : 7 / 8 ≤ restTime t := by
  rcases restTime_cases t with e | e | e
  · linarith
  · linarith [e.1]
  · linarith [e.2]

/-- The direction of a point about the third axis, zero on the axis. -/
def axisDir (x : E3) : ℂ := ‖(⟨x 0, x 1⟩ : ℂ)‖⁻¹ • (⟨x 0, x 1⟩ : ℂ)

theorem axisDir_cyl {r z θ : ℝ} (hr : 0 < r) :
    axisDir (cyl (r, z) θ) = Complex.exp (θ * Complex.I) := by
  have h : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = r • Complex.exp (θ * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  show ‖(⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ)‖⁻¹ • (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) = _
  rw [h, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.le,
    inv_smul_smul₀ hr.ne']

/-- The coordinate in the half-plane at a point, around the point at the distance `√s`. -/
def pageCoord (p : ℝ × E3) : ℂ := ⟨p.2 0 ^ 2 + p.2 1 ^ 2 - p.1, -p.2 2⟩

/-- The equation of two discs with `k` bands. -/
def bandEq (k : ℕ) (p : ℝ × E3) : ℂ :=
  pageCoord p ^ 2 + 1 - restTime (p.1 - 2) * (1 - axisDir p.2 ^ k)

/-- Every point in cylindrical coordinates. -/
theorem exists_cyl_eq (x : E3) :
    ∃ r, ∃ θ ∈ Ioc (-Real.pi) Real.pi, 0 ≤ r ∧ cyl (r, x 2) θ = x := by
  refine ⟨‖(⟨x 0, x 1⟩ : ℂ)‖, Complex.arg ⟨x 0, x 1⟩, Complex.arg_mem_Ioc _, norm_nonneg _, ?_⟩
  ext i
  fin_cases i
  · exact Complex.norm_mul_cos_arg ⟨x 0, x 1⟩
  · exact Complex.norm_mul_sin_arg ⟨x 0, x 1⟩
  · rfl

theorem pageCoord_cyl (s r z θ : ℝ) : pageCoord (s, cyl (r, z) θ) = ⟨r ^ 2 - s, -z⟩ := by
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  show (⟨(r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 - s, -z⟩ : ℂ) = _
  rw [h]

theorem bandEq_cyl {k : ℕ} {s r z θ : ℝ} (hr : 0 < r) : bandEq k (s, cyl (r, z) θ) =
    ⟨r ^ 2 - s, -z⟩ ^ 2 + 1 - restTime (s - 2) * (1 - Complex.exp (k * θ * Complex.I)) := by
  rw [bandEq, pageCoord_cyl, axisDir_cyl hr, ← Complex.exp_nat_mul, mul_assoc]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_complex_mk {f g : E → ℝ} {p : E} (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) : ContDiffAt ℝ ∞ (fun q => (⟨f q, g q⟩ : ℂ)) p :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p (hf.prodMk hg)

/-- The equation is smooth off the part of the axis above the level `2`. -/
theorem contDiffAt_bandEq (k : ℕ) {p : ℝ × E3} (h : p.1 < 2 ∨ (⟨p.2 0, p.2 1⟩ : ℂ) ≠ 0) :
    ContDiffAt ℝ ∞ (bandEq k) p := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => pageCoord q ^ 2 + 1) p :=
    ((contDiffAt_complex_mk ((((hc 0).pow 2).add ((hc 1).pow 2)).sub contDiff_fst).contDiffAt
      (hc 2).neg.contDiffAt).pow 2).add contDiffAt_const
  rcases h with h | h
  · refine hp.congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with q hq
    have hq' : q.1 < 2 := hq
    rw [bandEq, restTime_of_nonpos (by linarith), Complex.ofReal_zero, zero_mul, sub_zero]
  · have hw : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => (⟨q.2 0, q.2 1⟩ : ℂ)) p :=
      contDiffAt_complex_mk (hc 0).contDiffAt (hc 1).contDiffAt
    have hl : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => ((restTime (q.1 - 2) : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiff_restTime.comp (contDiff_fst.sub contDiff_const)).contDiffAt
    exact hp.sub (hl.mul (contDiffAt_const.sub
      ((((hw.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hw).pow k)))

/-- A differential that takes two independent values along curves is surjective. -/
theorem surjective_fderiv_of_curves {g : E → ℂ} {p : E} (hg : DifferentiableAt ℝ g p)
    {c₁ c₂ : ℝ → E} (h₁ : DifferentiableAt ℝ c₁ 0) (h₂ : DifferentiableAt ℝ c₂ 0) (e₁ : c₁ 0 = p)
    (e₂ : c₂ 0 = p) {a b : ℂ} (ha : HasDerivAt (g ∘ c₁) a 0) (hb : HasDerivAt (g ∘ c₂) b 0)
    (hab : a.re * b.im - a.im * b.re ≠ 0) : Function.Surjective (fderiv ℝ g p) := by
  have ha' : fderiv ℝ g p (deriv c₁ 0) = a := by
    subst e₁
    exact (hg.hasFDerivAt.comp_hasDerivAt 0 h₁.hasDerivAt).unique ha
  have hb' : fderiv ℝ g p (deriv c₂ 0) = b :=
    ((e₂ ▸ hg : DifferentiableAt ℝ g (c₂ 0)).hasFDerivAt.comp_hasDerivAt 0 h₂.hasDerivAt).unique
      hb |> fun h => e₂ ▸ h
  intro y
  set D := a.re * b.im - a.im * b.re
  refine ⟨((y.re * b.im - y.im * b.re) / D) • deriv c₁ 0 +
    ((a.re * y.im - a.im * y.re) / D) • deriv c₂ 0, ?_⟩
  rw [map_add, map_smul, map_smul, ha', hb']
  apply Complex.ext <;> simp <;> field_simp <;> simp only [D] <;> ring

end Smooth

variable {k : ℕ} {p : ℝ × E3}

theorem norm_axisDir_le_one (x : E3) : ‖axisDir x‖ ≤ 1 := by
  rw [axisDir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- The zeros stay close to the circle of radius `√s`. -/
theorem norm_pageCoord_le_one (h : bandEq k p = 0) : ‖pageCoord p‖ ≤ 1 := by
  set w := restTime (p.1 - 2)
  have hw := restTime_mem (p.1 - 2)
  have h' : pageCoord p ^ 2 + 1 - (w : ℂ) * (1 - axisDir p.2 ^ k) = 0 := h
  have e : pageCoord p ^ 2 = -(((1 - w : ℝ) : ℂ) + (w : ℂ) * axisDir p.2 ^ k) := by
    push_cast
    linear_combination h'
  have h1 : ‖pageCoord p‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg hw.1,
      Real.norm_of_nonneg (sub_nonneg.2 hw.2)]
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (norm_axisDir_le_one p.2)
      (n := k)) hw.1
    linarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

/-- The zeros on the axis are at the level `0`. -/
theorem level_eq_zero_of_axis (h : bandEq k p = 0) (hx : (⟨p.2 0, p.2 1⟩ : ℂ) = 0) :
    p.1 = 0 := by
  obtain ⟨h0, h1⟩ := Complex.mk.inj (hx : (⟨p.2 0, p.2 1⟩ : ℂ) = ⟨0, 0⟩)
  have hp : pageCoord p = ⟨-p.1, -p.2 2⟩ := by simp [pageCoord, h0, h1]
  have hle := (Complex.abs_re_le_norm _).trans (norm_pageCoord_le_one h)
  rw [hp, abs_neg] at hle
  rw [bandEq, restTime_of_nonpos (by linarith [(abs_le.1 hle).2]), Complex.ofReal_zero, zero_mul,
    sub_zero, hp] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two] at hr hi
  nlinarith [mul_self_nonneg p.1, mul_self_nonneg (p.2 2)]

end FurtherProofs.HaydenSundberg

end
