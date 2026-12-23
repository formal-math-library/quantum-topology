/-
One-forms that no cylinder function sees.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CoclosedExact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CurveComplement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CylinderFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopVariation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.NoParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.RemoveCurve

/-!
# Cylinder functions detect one-forms

At a connection without parallel sections, a one-form orthogonal to the gauge orbit along which all
official cylinder functions have derivative zero vanishes: in a frame of the lift off the curve it
does not change the transports round loops, so it is a covariant derivative there, and the section
extends over the curve.

## Main results

* `FurtherProofs.InstantonKnot.isIrreducible_form`: connections without parallel sections are
  irreducible off the curve.
* `FurtherProofs.InstantonKnot.exists_covDeriv_eq_of_deriv_eval`: the detection of forms which
  are not exact.
* `FurtherProofs.InstantonKnot.eq_zero_of_deriv_eval`: the detection of forms orthogonal to the
  gauge orbit.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame Form gaugeGroup gaugeTransform IsIrreducible)
open FarTopology.InstantonClosed (curveTransport curveVariation loopVariation IsFlatPath)
open FarTopology.Excision.ParallelFrame FurtherProofs.InstantonKnot.Official

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] starModule_quaternion_real

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {θ : M → ℂ} {w : Set M}
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A : BifoldAtlas 3 (𝓡 3) M ∅}
  {P : BifoldBundle A} (hw : IsClosed w) {L : SpinLift P (offCurve hw)} (σ : LiftFrame L)
  {B b : FrameOneForm A}

/-- **A connection without parallel sections is irreducible in the frame of the lift.** -/
theorem isIrreducible_form [ConnectedSpace M] (hwθ : IsTransverseCurve (𝓡 3) θ w)
    (hB : P.IsConnection B) (hirr : HasNoParallel P B) :
    IsIrreducible (openFrame e (offCurve hw)) (σ.form e B) := by
  intro h hh heq
  have := preconnectedSpace_offCurve hw hwθ
  have him := isConnection_form e σ hB
  let T : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.id ℝ ℍ[ℝ] - (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ])
  have hT : ∀ q, T q = q - star q := fun q => rfl
  have hd : ∀ a u, (openFrame e (offCurve hw)).deriv a h u =
      h u * σ.form e B a u - σ.form e B a u * h u := fun a u => by
    have h0 : h u ≠ 0 := norm_ne_zero_iff.1 (by rw [hh.2 u]; exact one_ne_zero)
    have h1 := congrArg (h u * ·) (congrFun (congrFun heq a) u)
    simp only [gaugeTransform, mul_add, ← mul_assoc, mul_inv_cancel₀ h0, one_mul] at h1
    rw [← h1, add_sub_cancel_left]
  obtain ⟨γ, hγ, hγ0, hγξ⟩ := exists_isZeroForm_of_covDeriv e hw σ hwθ hB isOneForm_zero
    (ξ := fun u => T (h u)) (T.contDiff.comp_contMDiff hh.1) (fun u => by simp [hT]) (by
      funext a u
      have h2 : (openFrame e (offCurve hw)).deriv a (fun u => T (h u)) u =
          T ((openFrame e (offCurve hw)).deriv a h u) :=
        Manifold.frameDeriv_clm_apply _ a T (hh.1.mdifferentiable (by simp) u)
      rw [InstantonFloer.Closed.covDeriv, h2, hd, hT, hT, star_sub, star_mul, star_mul,
        Quaternion.star_eq_neg.2 ((him a).2 u), Ring.lie_def]
      have h3 : σ.read e (0 : FrameOneForm A) a u = 0 := by
        simp [LiftFrame.read, ← spinCLM_apply]
      rw [h3]
      noncomm_ring)
  have hγ' := hirr γ hγ hγ0
  have hreal : ∀ u, h u = ((h u).re : ℍ[ℝ]) := fun u => by
    obtain ⟨hp, hx, hpx⟩ := LiftFrame.piece_mem L u
    have hu := unit_mul_star (σ.norm_eq_one _ hp _ hx)
    have h1 := hγξ _ hp _ hx u hpx
    rw [hγ', Pi.zero_apply, Pi.zero_apply, ← spinCLM_apply, map_zero] at h1
    have h2 : T (h u) = 0 := by
      rw [← one_mul (T (h u)), ← hu.2, ← mul_one (_ * T (h u)), ← hu.2, mul_assoc, mul_assoc,
        ← mul_assoc (T (h u)), ← mul_assoc (σ.toFun _ _), ← mul_assoc (σ.toFun _ _), ← h1]
      simp
    exact Quaternion.star_eq_self.1 (sub_eq_zero.1 h2).symm
  have hsq : EqOn (fun u => (h u).re ^ 2) 1 univ := fun u _ => by
    have h1 := hh.2 u
    rw [hreal u, Quaternion.norm_coe] at h1
    exact (sq_abs _).symm.trans (by rw [← Real.norm_eq_abs, h1]; exact one_pow 2)
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq
    (Quaternion.continuous_re.comp hh.1.continuous).continuousOn hsq with h1 | h1
  · refine Or.inl (funext fun u => ?_)
    rw [hreal u, show (h u).re = 1 from h1 (mem_univ u)]
    rfl
  · refine Or.inr (funext fun u => ?_)
    rw [hreal u, show (h u).re = -1 from h1 (mem_univ u)]
    simp

/-- **A form along which the derivatives of all cylinder functions vanish is exact off the curve**
at an irreducible connection.  Loops whose holonomy is taken in the lift are enough. -/
theorem exists_covDeriv_eq_of_deriv_eval [CompactSpace M] [PreconnectedSpace (offCurve hw)]
    (hB : P.IsConnection B) (hirr : IsIrreducible (openFrame e (offCurve hw)) (σ.form e B))
    (hb : P.IsOneForm b) (h0 : ∀ D : CylinderDatum A univ w, (∀ k, D.marked k = true) →
      deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) :
    ∃ ξ : offCurve hw → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      InstantonFloer.Closed.covDeriv (openFrame e (offCurve hw)) (σ.form e B) ξ = σ.read e b := by
  let T : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℝ := (innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj 0)
  have hT : ∀ v, T v = (v 0).re := fun v => by simp [T, Quaternion.inner_def]
  refine FarTopology.InstantonClosed.exists_covDeriv_eq_of_re_mul_eq_zero
    (openFrame e (offCurve hw)) (isConnection_form e σ hB) hirr (isConnection_read e σ hb)
    fun x₀ c hc => ?_
  obtain ⟨D, hDm, hD, -, -⟩ := exists_seq_cylinderDatum e σ (c := fun _ : Fin 1 => c)
    (fun _ => hc) T.contDiff fun q v hq => by rw [hT, hT, re_conj_unit hq]
  have h1 := hD B b hB hb
  rw [loopVariation, T.fderiv, hT, Quaternion.re_neg] at h1
  exact neg_eq_zero.1 (tendsto_nhds_unique h1
    (tendsto_const_nhds.congr fun n => (h0 (D n) (hDm n)).symm))

include e σ in
/-- **A form orthogonal to the gauge orbit on which the derivatives of all cylinder functions vanish
is zero**, for a lift with a frame.  Loops whose holonomy is taken in the lift are enough. -/
theorem eq_zero_of_deriv_eval_of_frame [CompactSpace M] [ConnectedSpace M] (g : BifoldMetric A)
    (hA : A.IsOriented) (hwθ : IsTransverseCurve (𝓡 3) θ w) (hB : P.IsConnection B)
    (hirr : HasNoParallel P B) (hb : P.IsOneForm b)
    (hslice : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0)
    (h0 : ∀ D : CylinderDatum A univ w, (∀ k, D.marked k = true) →
      deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) :
    b = 0 := by
  have := preconnectedSpace_offCurve hw hwθ
  obtain ⟨ξ, hξ, hξre, hξb⟩ := exists_covDeriv_eq_of_deriv_eval e hw σ hB
    (isIrreducible_form e hw σ hwθ hB hirr) hb h0
  obtain ⟨γ, hγ, hγb, -⟩ := exists_isZeroForm_of_covDeriv e hw σ hwθ hB hb hξ hξre hξb
  exact eq_zero_of_covAdjoint_covDeriv g hA hB hγ hb
    (fun i x hx => funext fun μ => (hγb i x hx μ).symm) hslice

include e in
/-- **A form orthogonal to the gauge orbit on which the derivatives of all cylinder functions vanish
is zero.** -/
theorem eq_zero_of_deriv_eval [CompactSpace M] [ConnectedSpace M] (g : BifoldMetric A)
    (hA : A.IsOriented) (hwθ : IsTransverseCurve (𝓡 3) θ w) {L : SpinLift P (univ \ (∅ ∪ w))}
    (hB : P.IsConnection B) (hirr : HasNoParallel P B) (hb : P.IsOneForm b)
    (hslice : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0)
    (h0 : ∀ D : CylinderDatum A univ w, deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) :
    b = 0 := by
  have hw := (isClosed_and_isLocallyStraight hwθ).1
  obtain ⟨σ⟩ := nonempty_liftFrame (U := offCurve hw) L
  exact eq_zero_of_deriv_eval_of_frame e hw σ g hA hwθ hB hirr hb hslice fun D _ => h0 D

end FurtherProofs.InstantonKnot
