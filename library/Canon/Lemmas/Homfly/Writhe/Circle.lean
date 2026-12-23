/-
The writhe of a framed link with a flat circle added.
-/
import Canon.Lemmas.Homfly.Writhe.Basic
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.VerticalFraming
import Canon.Homfly.BallSkein
import Canon.Knot.Standard

/-!
# The writhe and a flat circle

A flat circle with the vertical field, added to framed curves that miss the standard cube, does not
change the writhe.

## Main results

* `Homfly.Writhe.IsFramed.snoc_circle`: the curves with the circle are framed curves.
* `Homfly.Writhe.writhe_snoc_circle`: their writhe.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter Topology Skein GaussLinking
open Knot (coords3 coords3_apply)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit circle of the horizontal plane, with period `1`. -/
def circleCurve (u : ℝ) : R3 :=
  Knot.unknot 0 (2 * Real.pi * u)

/-- The coordinates of the circle. -/
theorem circleCurve_eq (u : ℝ) :
    circleCurve u = !₂[Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u), 0] := rfl

/-- The velocity of the circle. -/
theorem deriv_circleCurve (u : ℝ) :
    deriv circleCurve u = (2 * Real.pi) • deriv (Knot.unknot 0) (2 * Real.pi * u) :=
  deriv_comp_mul_left (2 * Real.pi) (fun t => Knot.unknot 0 t) u

/-- The circle lies in the standard cube. -/
theorem circleCurve_mem (u : ℝ) : circleCurve u ∈ standardBall := by
  intro k
  rw [circleCurve_eq]
  fin_cases k <;> simp <;>
    linarith [Real.abs_cos_le_one (2 * Real.pi * u), Real.abs_sin_le_one (2 * Real.pi * u)]

variable {n : ℕ} {c v : Fin n → ℝ → R3}

/-- Framed curves that miss the cube, with the circle and its vertical field, are framed. -/
theorem IsFramed.snoc_circle (h : IsFramed c v) (hout : ∀ i t, c i t ∉ standardBall) :
    IsFramed (Fin.snoc c circleCurve) (Fin.snoc v fun _ => vertical) := by
  have hO : ContDiff ℝ ∞ circleCurve :=
    (Knot.unknot.contDiff 0).comp (contDiff_const.mul contDiff_id)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j s t e => ?_, fun i t => ?_⟩
  · induction i using Fin.lastCases <;> simp [hO, h.contDiff]
  · induction i using Fin.lastCases <;> simp [contDiff_const, h.contDiff_field]
  · induction i using Fin.lastCases
    · intro u
      simp [circleCurve_eq, mul_add]
    · simpa using h.periodic _
  · induction i using Fin.lastCases
    · intro u
      simp
    · simpa using h.periodic_field _
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at e
        obtain ⟨-, k, hk⟩ := Knot.unknot.injective e
        exact ⟨rfl, k, mul_left_cancel₀ (Real.two_pi_pos.ne') (by linarith)⟩
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd (e ▸ circleCurve_mem s) (hout j t)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd (e ▸ circleCurve_mem t) (hout i s)
      | cast j =>
        simp only [Fin.snoc_castSucc] at e
        obtain ⟨rfl, hk⟩ := h.inj i j s t e
        exact ⟨rfl, hk⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, deriv_circleCurve]
      have hd : deriv (Knot.unknot 0) (2 * Real.pi * t) =
          !₂[-Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t), 0] :=
        (Knot.hasDerivAt_unknotCurve _).deriv
      rw [hd, LinearIndependent.pair_iff]
      intro a b hab
      have h0 := congrArg (fun p : R3 => p 0) hab
      have h1 := congrArg (fun p : R3 => p 1) hab
      have h2 := congrArg (fun p : R3 => p 2) hab
      simp [vertical, Real.pi_ne_zero] at h0 h1 h2
      refine ⟨?_, h2⟩
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rcases h0 with ha | hs
      · exact ha
      rcases h1 with ha | hc
      · exact ha
      rw [hs, hc] at this
      norm_num at this
    | cast i => simpa using h.indep i t

/-- The circle, shrunk by `ρ` and raised by `b`, in coordinates. -/
private def movedCircle (b ρ u : ℝ) : ℝ × ℝ × ℝ :=
  (ρ * Real.cos (2 * Real.pi * u), ρ * Real.sin (2 * Real.pi * u), b)

/-- The side curve of the added circle is a moved circle. -/
private theorem sideCurve_snoc_last (a : ℝ) :
    sideCurve (Fin.snoc c circleCurve) (Fin.snoc v fun _ => vertical) a (Fin.last n) =
      movedCircle a 1 := by
  funext u
  simp [sideCurve, movedCircle, coords3_apply, circleCurve_eq, vertical]

/-- Adding the circle keeps the side curves of the other components. -/
private theorem sideCurve_snoc_castSucc (a : ℝ) (i : Fin n) :
    sideCurve (Fin.snoc c circleCurve) (Fin.snoc v fun _ => vertical) a i.castSucc =
      sideCurve c v a i := by
  funext u
  simp [sideCurve]

/-- The circle is not linked with the pushed curves. -/
private theorem gaussLinking_movedCircle (h : IsFramed c v) {a b : ℝ} (hb : |b| ≤ 1)
    (hout : ∀ i t, c i t ∉ standardBall) (ha : ∀ i t, |a| * ‖v i t‖ < 2) (i : Fin n) :
    gaussLinking 1 (sideCurve c v a i) (movedCircle b 1) = 0 ∧
      gaussLinking 1 (movedCircle b 1) (sideCurve c v a i) = 0 := by
  have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => sideCurve c v a i p.2 :=
    ((h.contDiff_sideCurve a i).of_le (by norm_cast)).comp contDiff_snd
  have hm : ContDiff ℝ 2 fun p : ℝ × ℝ => movedCircle b p.1 p.2 := by
    unfold movedCircle
    fun_prop
  have hper : ∀ ρ u, movedCircle b ρ (u + 1) = movedCircle b ρ u := fun ρ u => by
    simp [movedCircle, mul_add]
  have hne : ∀ ρ ∈ uIcc (1 : ℝ) 0, ∀ s t, sideCurve c v a i s ≠ movedCircle b ρ t := by
    intro ρ hρ s t e
    rw [uIcc_of_ge zero_le_one] at hρ
    simp only [sideCurve, movedCircle, coords3_apply, Prod.mk.injEq] at e
    apply hout i s
    have hρ1 : ∀ r : ℝ, |r| ≤ 1 → |ρ * r| ≤ 1 := fun r hr => by
      rw [abs_mul, abs_of_nonneg hρ.1]
      exact mul_le_one₀ hρ.2 (abs_nonneg _) hr
    have hk : ∀ k, |(c i s + a • v i s) k| ≤ 1 := fun k => by
      fin_cases k
      · exact e.1 ▸ hρ1 _ (Real.abs_cos_le_one _)
      · exact e.2.1 ▸ hρ1 _ (Real.abs_sin_le_one _)
      · exact e.2.2 ▸ hb
    intro k
    have h1 : |(a • v i s) k| ≤ |a| * ‖v i s‖ := by
      rw [← Real.norm_eq_abs a, ← norm_smul]
      exact PiLp.norm_apply_le (a • v i s) k
    have h2 : c i s k = (c i s + a • v i s) k - (a • v i s) k := by simp
    rw [h2]
    linarith [abs_sub ((c i s + a • v i s) k) ((a • v i s) k), hk k, ha i s]
  have hzero : ∀ g : ℝ → ℝ × ℝ × ℝ, gaussLinking 1 g (movedCircle b 0) = 0 ∧
      gaussLinking 1 (movedCircle b 0) g = 0 := fun g => by
    have e : movedCircle b 0 = fun _ => ((0 : ℝ), (0 : ℝ), b) := by
      funext u; simp [movedCircle]
    constructor <;> simp [gaussLinking, e, gaussIntegrand, det3]
  refine ⟨(gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ => sideCurve c v a i)
      (c₂ := movedCircle b) hc hm (fun _ => h.periodic_sideCurve a i) hper hne).trans
        (hzero _).1, (gaussLinking_eq_of_disjoint_on_uIcc (c₁ := movedCircle b)
      (c₂ := fun _ => sideCurve c v a i) hm hc hper (fun _ => h.periodic_sideCurve a i)
      fun ρ hρ s t => (hne ρ hρ t s).symm).trans (hzero _).2⟩

/-- **A flat circle outside does not change the writhe.** -/
theorem writhe_snoc_circle (h : IsFramed c v) (hout : ∀ i t, c i t ∉ standardBall) :
    writhe (Fin.snoc c circleCurve) (Fin.snoc v fun _ => vertical) = writhe c v := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i t, ‖v i t‖ ≤ M := by
    choose M hM using fun i => ((h.periodic_field i).compact_of_continuous one_ne_zero
      (h.contDiff_field i).continuous).isBounded.exists_norm_le
    exact ⟨∑ i, |M i|, fun i t => (hM i _ ⟨t, rfl⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))⟩
  apply writhe_eq
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ε * |M| < 2 :=
    (eventually_nhdsWithin_of_forall fun ε hε => hε).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds one_pos)).and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _) |>.eventually
          (eventually_lt_nhds two_pos))))
  filter_upwards [h.eventually_bandLinking, hsmall] with ε he ⟨hε, hε1, hεM⟩
  rw [← he]
  have ha : ∀ i t, |ε| * ‖v i t‖ < 2 := fun i t => by
    rw [abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ((hM i t).trans (le_abs_self M)) hε.le).trans_lt hεM
  have ha' : ∀ i t, |-ε| * ‖v i t‖ < 2 := fun i t => by rw [abs_neg]; exact ha i t
  have hb : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hb' : |-ε| ≤ 1 := by rwa [abs_neg]
  have hself : gaussLinking 1 (movedCircle (-ε) 1) (movedCircle ε 1) = 0 := by
    have hm : ∀ b, ContDiff ℝ 2 (movedCircle b 1) := fun b => by unfold movedCircle; fun_prop
    have hp : ∀ b, Periodic (movedCircle b 1) 1 := fun b u => by simp [movedCircle, mul_add]
    exact (gaussLinking_eq_zero_of_lt_of_le (hm _) (hm _) (hp _) (hp _) (h := 0)
      (fun s => neg_neg_of_pos hε) (fun t => hε.le)).1
  simp only [bandLinking, Fin.sum_univ_castSucc, sideCurve_snoc_last, sideCurve_snoc_castSucc,
    hself, (gaussLinking_movedCircle h hb hout ha' _).1,
    (gaussLinking_movedCircle h hb' hout ha _).2, Finset.sum_const_zero, add_zero]

end Homfly.Writhe
