/-
Gauge equivalence of pairs of a one-form and a spinor on four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Gauge equivalence

Smooth maps to the unit circle act on the pairs of a one-form and a positive spinor on a
four-manifold.

## Main definition

* `FurtherProofs.MonopoleKnot.IsGaugeEquivalent`: the pairs differ by such a map.

## Main results

* `FurtherProofs.MonopoleKnot.gauge_gauge`: the transform under a product.
* `FurtherProofs.MonopoleKnot.equivalence_isGaugeEquivalent`: gauge equivalence is an equivalence
  relation.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {g h : M → ℂ} {x : M}

theorem gaugeForm_mul (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hh : MDifferentiableAt I 𝓘(ℝ, ℂ) h x)
    (h0 : g x ≠ 0) (h1 : h x ≠ 0) :
    gaugeForm T (fun y => g y * h y) x = gaugeForm T g x + gaugeForm T h x := by
  ext i
  refine Eq.trans ?_ (Complex.add_im _ _)
  refine congrArg Complex.im ?_
  rw [frameDeriv_fun_mul T.frame i hg hh]
  field_simp
  exact add_comm _ _

/-- **The transform under a product.** -/
theorem gauge_gauge (hg : MDifferentiable I 𝓘(ℝ, ℂ) g) (hh : MDifferentiable I 𝓘(ℝ, ℂ) h)
    (h0 : ∀ x, g x ≠ 0) (h1 : ∀ x, h x ≠ 0) (v : M → PairSpace) :
    gauge T g (gauge T h v) = gauge T (fun x => g x * h x) v := by
  funext x
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (phase_mul _ _ _).symm)
  refine Eq.trans ?_ (congrArg ((v x).fst - ·) (gaugeForm_mul (hg x) (hh x) (h0 x) (h1 x))).symm
  exact (sub_sub _ _ _).trans (congrArg ((v x).fst - ·) (add_comm _ _))

theorem gauge_one (v : M → PairSpace) : gauge T (fun _ => 1) v = v := by
  funext x
  have h : gaugeForm T (fun _ : M => (1 : ℂ)) x = 0 := by
    ext i
    simp [gaugeForm, frameDeriv_fun_const]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (by simp [gauge, phase_apply]))
  exact (congrArg ((v x).fst - ·) h).trans (sub_zero _)

variable (T) in
/-- Gauge equivalence of pairs. -/
def IsGaugeEquivalent (v w : M → PairSpace) : Prop :=
  ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, ‖g x‖ = 1) ∧ gauge T g v = w

variable (T) in
/-- **Gauge equivalence is an equivalence relation.** -/
theorem equivalence_isGaugeEquivalent : Equivalence (IsGaugeEquivalent T) := by
  have h0 {g : M → ℂ} (h : ∀ x, ‖g x‖ = 1) (x : M) : g x ≠ 0 :=
    norm_ne_zero_iff.1 ((h x).trans_ne one_ne_zero)
  refine ⟨fun v => ⟨fun _ => 1, contMDiff_const, by simp, gauge_one v⟩, ?_, ?_⟩
  · rintro v - ⟨g, hg, h1, rfl⟩
    have hi (x : M) : (starRingEnd ℂ) (g x) * g x = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
      simp
    have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (starRingEnd ℂ) (g x) :=
      Complex.conjCLE.contDiff.contMDiff.comp hg
    have h2 (x : M) : ‖(starRingEnd ℂ) (g x)‖ = 1 := (RCLike.norm_conj _).trans (h1 x)
    refine ⟨_, hs, h2, ?_⟩
    rw [gauge_gauge (hs.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) (h0 h2) (h0 h1)]
    simp only [hi, gauge_one]
  · rintro v - - ⟨g, hg, h1, rfl⟩ ⟨h, hh, h2, rfl⟩
    exact ⟨fun x => h x * g x, contDiff_mul.comp_contMDiff (hh.prodMk_space hg),
      fun x => by rw [norm_mul, h1, h2, one_mul],
      (gauge_gauge (hh.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) (h0 h2) (h0 h1)
        v).symm⟩

end FurtherProofs.MonopoleKnot
