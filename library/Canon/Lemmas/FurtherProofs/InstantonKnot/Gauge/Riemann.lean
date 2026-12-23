/-
The Riemannian curvature, and the curvature of bundles of one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature

/-!
# The Riemannian curvature

The bundle of one-forms with values in a metric bundle has the connection made of that of the bundle
and of the Levi-Civita connection.  So its curvature is the sum of that of the bundle and of the
Riemannian curvature.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.riemann`: the Riemannian curvature in a gauge.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.forms_gaugeForm_apply`: the potentials of the bundle
  of one-forms.
* `FurtherProofs.InstantonKnot.MetricBundle.forms_gaugeCurvature_apply`: its curvature.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M} {k : T.Index}

/-- The Riemannian curvature in a gauge, on two vectors of the frame of the gauge, as a matrix which
acts on the components of one-forms. -/
def MetricFrame.riemann (T : MetricFrame I M n) (k : T.Index) (i j : Fin n) (x : M) :
    Matrix (Fin n) (Fin n) ℝ := fun m l =>
  frameDeriv (T.gauge k) j (T.leviCivita k i m l) x -
    frameDeriv (T.gauge k) i (T.leviCivita k j m l) x +
    (∑ p, (T.leviCivita k i m p x * T.leviCivita k j p l x -
      T.leviCivita k j m p x * T.leviCivita k i p l x) +
    ∑ p, T.bracket k i j p x * T.leviCivita k p m l x)

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V)

/-- The potentials of the bundle of one-forms. -/
theorem forms_gaugeForm_apply (k : T.Index) (i : Fin n) (x : M) (a : PiLp 2 fun _ : Fin n => V)
    (j : Fin n) : F.forms.gaugeForm k i x a j =
      F.gaugeForm k i x (a j) - ∑ m, T.leviCivita k i j m x • a m := by
  simp only [gaugeForm_apply, ← T.sum_turn_mul_connection, Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  simp only [← Finset.smul_sum, ← smul_sub, ← forms_form_apply]
  simp

/-- **The curvature of the bundle of one-forms.** -/
theorem forms_gaugeCurvature_apply (hk : x ∈ T.source k) (i j : Fin n)
    (a : PiLp 2 fun _ : Fin n => V) (m : Fin n) : F.forms.gaugeCurvature k i j x a m =
      F.gaugeCurvature k i j x (a m) + ∑ l, T.riemann k i j x m l • a l := by
  have hΓ (i j m : Fin n) : MDifferentiableAt I 𝓘(ℝ) (T.leviCivita k i j m) x :=
    (T.contMDiffAt_leviCivita hk i j m).mdifferentiableAt (by simp)
  have hφ (i : Fin n) := (F.contMDiffAt_gaugeForm hk i).mdifferentiableAt (by simp)
  have hΦ (i : Fin n) := (F.forms.contMDiffAt_gaugeForm hk i).mdifferentiableAt (by simp)
  have h1 (i j : Fin n) : frameDeriv (T.gauge k) i (F.forms.gaugeForm k j) x a m =
      frameDeriv (T.gauge k) i (F.gaugeForm k j) x (a m) -
        ∑ l, frameDeriv (T.gauge k) i (T.leviCivita k j m l) x • a l := by
    have h2 := frameDeriv_clm_apply (T.gauge k) i ((PiLp.proj 2 (fun _ : Fin n => V) m).comp
      (ContinuousLinearMap.apply ℝ (PiLp 2 fun _ : Fin n => V) a)) (hΦ j)
    refine h2.symm.trans ?_
    have h3 : (fun y => ((PiLp.proj 2 (fun _ : Fin n => V) m).comp
        (ContinuousLinearMap.apply ℝ (PiLp 2 fun _ : Fin n => V) a)) (F.forms.gaugeForm k j y)) =
        fun y => F.gaugeForm k j y (a m) + ∑ l, T.leviCivita k j m l y • (-a l) := by
      funext y
      refine (F.forms_gaugeForm_apply k j y a m).trans ?_
      simp [sub_eq_add_neg]
    have h4 (l : Fin n) :
        MDifferentiableAt I 𝓘(ℝ, V) (fun y => T.leviCivita k j m l y • (-a l)) x :=
      (hΓ j m l).smul mdifferentiableAt_const
    have h5 : MDifferentiableAt I 𝓘(ℝ, V) (fun y => ∑ l, T.leviCivita k j m l y • (-a l)) x := by
      have h := MDifferentiableAt.sum (t := Finset.univ) fun l _ => h4 l
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp
    have h6 (l : Fin n) : frameDeriv (T.gauge k) i (fun y => T.leviCivita k j m l y • (-a l)) x =
        frameDeriv (T.gauge k) i (T.leviCivita k j m l) x • (-a l) :=
      frameDeriv_clm_apply _ _ ((ContinuousLinearMap.id ℝ ℝ).smulRight (-a l)) (hΓ j m l)
    have h7 := frameDeriv_clm_apply (T.gauge k) i (ContinuousLinearMap.apply ℝ V (a m)) (hφ j)
    rw [h3, frameDeriv_fun_add _ _ ((hφ j).clm_apply mdifferentiableAt_const) h5,
      frameDeriv_finsetSum _ _ _ fun l _ => h4 l, Finset.sum_congr rfl fun l _ => h6 l]
    simp only [smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact congrArg (fun v => v - ∑ l, frameDeriv (T.gauge k) i (T.leviCivita k j m l) x • a l) h7
  have h2 (i j : Fin n) : (F.forms.gaugeForm k i x (F.forms.gaugeForm k j x a)) m =
      F.gaugeForm k i x (F.gaugeForm k j x (a m)) -
        ∑ l, T.leviCivita k j m l x • F.gaugeForm k i x (a l) -
        ∑ l, T.leviCivita k i m l x • F.gaugeForm k j x (a l) +
        ∑ l, (∑ p, T.leviCivita k i m p x * T.leviCivita k j p l x) • a l := by
    rw [forms_gaugeForm_apply]
    simp only [forms_gaugeForm_apply, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
      Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm (f := fun l p => (T.leviCivita k i m p x * T.leviCivita k j p l x) • a l)]
    abel
  have h3 : F.forms.gaugeCurvature k i j x a m =
      frameDeriv (T.gauge k) i (F.forms.gaugeForm k j) x a m -
        frameDeriv (T.gauge k) j (F.forms.gaugeForm k i) x a m +
        ((F.forms.gaugeForm k i x (F.forms.gaugeForm k j x a)) m -
          (F.forms.gaugeForm k j x (F.forms.gaugeForm k i x a)) m) -
        ∑ p, T.bracket k i j p x • F.forms.gaugeForm k p x a m := by
    simp [gaugeCurvature, Ring.lie_def]
  have h4 (v : V) : F.gaugeCurvature k i j x v =
      frameDeriv (T.gauge k) i (F.gaugeForm k j) x v -
        frameDeriv (T.gauge k) j (F.gaugeForm k i) x v +
        (F.gaugeForm k i x (F.gaugeForm k j x v) - F.gaugeForm k j x (F.gaugeForm k i x v)) -
        ∑ p, T.bracket k i j p x • F.gaugeForm k p x v := by
    simp [gaugeCurvature, Ring.lie_def]
  rw [h3, h4, h1, h1, h2, h2]
  simp only [forms_gaugeForm_apply, MetricFrame.riemann, add_smul, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_sub, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun p l => (T.bracket k i j p x * T.leviCivita k p m l x) • a l)]
  abel

end MetricBundle

end FurtherProofs.InstantonKnot
