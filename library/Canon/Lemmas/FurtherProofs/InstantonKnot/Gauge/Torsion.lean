/-
The exterior derivative and the divergence of one-forms with values in a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient

/-!
# Exterior derivative and divergence

The covariant derivative of a one-form with values in a bundle is made with the Levi-Civita
connection.  This has no torsion, so the exterior derivative is the antisymmetric part, and the
divergence is the trace.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.extDeriv`: the exterior covariant derivative.
* `FurtherProofs.InstantonKnot.MetricBundle.divergence`: the divergence.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_gradient`: the covariant derivative of a
  smooth section is a smooth one-form.
* `FurtherProofs.InstantonKnot.MetricBundle.sum_turn_extDeriv`,
  `FurtherProofs.InstantonKnot.MetricBundle.turn_divergence`: both in a gauge.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {a : M → PiLp 2 fun _ : Fin n => V} {f : M → V}

/-- A one-form is smooth if its components in the gauges are. -/
theorem isSmooth_forms_iff : F.forms.IsSmooth a ↔ ∀ k i,
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => ∑ j, T.turn k x i j • F.turn k x (a x j)) (T.source k) := by
  refine ⟨fun h k i x hx => ?_, fun h k x hx => ?_⟩
  · exact ((PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).contMDiff.contMDiffAt.comp x
      (h.contMDiffAt hx)).contMDiffWithinAt
  · exact ((PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2
      fun i => (h k i).contMDiffAt ((T.isOpen_source k).mem_nhds hx))).contMDiffWithinAt

/-- The covariant derivative of a smooth section is a smooth one-form. -/
theorem isSmooth_gradient [FiniteDimensional ℝ E] (hf : F.IsSmooth f) :
    F.forms.IsSmooth (F.gradient f) :=
  isSmooth_forms_iff.2 fun k i => hf.contMDiffOn_deriv k i

/-- The covariant derivative of a one-form along the frame of a gauge, in the gauge. -/
theorem sum_turn_forms_deriv (hk : x ∈ T.source k) (ha : F.forms.IsDiffAt a x) (i j : Fin n) :
    ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x (F.forms.deriv p a x q) =
      frameDeriv (T.gauge k) i (fun y => F.forms.read k a y j) x +
        ∑ p, T.turn k x i p • F.form k p x (F.forms.read k a x j) -
        ∑ m, T.leviCivita k i j m x • F.forms.read k a x m := by
  have h1 (p : Fin n) : ∑ q, T.turn k x j q • F.turn k x (F.forms.deriv p a x q) =
      frameDeriv T.frame p (F.forms.read k a) x j + (F.form k p x (F.forms.read k a x j) -
        ∑ m, T.connection k p x j m • F.forms.read k a x m) :=
    congrArg (fun v : PiLp 2 fun _ : Fin n => V => v j) (turn_deriv hk ha p)
  have h2 : frameDeriv (T.gauge k) i (fun y => F.forms.read k a y j) x =
      ∑ p, T.turn k x i p • frameDeriv T.frame p (F.forms.read k a) x j := by
    have h := frameDeriv_clm_apply (T.gauge k) i (PiLp.proj 2 (fun _ : Fin n => V) j)
      ((isDiffAt_iff hk).1 ha)
    refine h.trans ?_
    have h' : frameDeriv (T.gauge k) i (F.forms.read k a) x =
        ∑ p, T.turn k x i p • frameDeriv T.frame p (F.forms.read k a) x :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => map_smul _ _ _)
    rw [h', map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  have h3 : ∑ m, T.leviCivita k i j m x • F.forms.read k a x m =
      ∑ p, T.turn k x i p • ∑ m, T.connection k p x j m • F.forms.read k a x m := by
    simp only [← T.sum_turn_mul_connection, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  simp only [← smul_smul, ← Finset.smul_sum, h1, h2, h3, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

variable (F) in
/-- The exterior covariant derivative of a one-form. -/
def extDeriv (a : M → PiLp 2 fun _ : Fin n => V) (i j : Fin n) (x : M) : V :=
  F.forms.deriv i a x j - F.forms.deriv j a x i

variable (F) in
/-- The divergence of a one-form. -/
def divergence (a : M → PiLp 2 fun _ : Fin n => V) (x : M) : V := ∑ i, F.forms.deriv i a x i

/-- **The exterior covariant derivative in a gauge.** -/
theorem sum_turn_extDeriv (hk : x ∈ T.source k) (ha : F.forms.IsDiffAt a x) (i j : Fin n) :
    ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x (F.extDeriv a p q x) =
      frameDeriv (T.gauge k) i (fun y => F.forms.read k a y j) x -
        frameDeriv (T.gauge k) j (fun y => F.forms.read k a y i) x -
        ∑ m, T.bracket k i j m x • F.forms.read k a x m +
        (∑ p, T.turn k x i p • F.form k p x (F.forms.read k a x j) -
          ∑ p, T.turn k x j p • F.form k p x (F.forms.read k a x i)) := by
  have h1 := sum_turn_forms_deriv hk ha i j
  have h2 := sum_turn_forms_deriv hk ha j i
  have h3 : ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x (F.forms.deriv q a x p) =
      ∑ p, ∑ q, (T.turn k x j p * T.turn k x i q) • F.turn k x (F.forms.deriv p a x q) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  simp only [extDeriv, map_sub, smul_sub, Finset.sum_sub_distrib, h1, h3, h2,
    ← T.leviCivita_sub k i j, sub_smul]
  abel

/-- **The divergence in a gauge.** -/
theorem turn_divergence (hk : x ∈ T.source k) (ha : F.forms.IsDiffAt a x) :
    F.turn k x (F.divergence a x) =
      ∑ i, (frameDeriv (T.gauge k) i (fun y => F.forms.read k a y i) x +
        (∑ m, T.bracket k m i m x) • F.forms.read k a x i +
        ∑ p, T.turn k x i p • F.form k p x (F.forms.read k a x i)) := by
  have h1 : F.turn k x (F.divergence a x) =
      ∑ i, ∑ p, ∑ q, (T.turn k x i p * T.turn k x i q) • F.turn k x (F.forms.deriv p a x q) := by
    have h (p q : Fin n) : ∑ i, T.turn k x i p * T.turn k x i q =
      (1 : Matrix (Fin n) (Fin n) ℝ) p q := congrFun (congrFun (T.transpose_mul_turn k x) p) q
    rw [Finset.sum_comm, divergence, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h, Matrix.one_apply]
  have h2 : ∑ i, ∑ m, T.leviCivita k i i m x • F.forms.read k a x m =
      -∑ i, (∑ m, T.bracket k m i m x) • F.forms.read k a x i := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, ← neg_smul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MetricFrame.leviCivita, T.bracket_swap k i m m]
    linarith [T.bracket_swap k m m i x]
  rw [h1]
  simp only [sum_turn_forms_deriv hk ha, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2]
  abel

end FurtherProofs.InstantonKnot.MetricBundle
