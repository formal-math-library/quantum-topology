/-
The trivial bundle over a framed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame

/-!
# The trivial bundle over a framed manifold

The operators of the trivial bundle of quaternion algebras over a manifold with the metric of a
frame are those of functions with values in the quaternions.

## Main results

* `FurtherProofs.InstantonKnot.divergence_ofFrame`,
  `FurtherProofs.InstantonKnot.extDeriv_ofFrame`: the derivatives of one-forms.
* `FurtherProofs.InstantonKnot.curvature_ofFrame`: the curvature.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {e : Fin n → (x : N) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)

omit [FiniteDimensional ℝ E] in
theorem gauge_ofFrame : (MetricFrame.ofFrame he).gauge () = e := by
  funext i x
  show ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • e j x = e i x
  simp [Matrix.one_apply]

omit [FiniteDimensional ℝ E] in
/-- The structure functions of the frame. -/
theorem bracket_ofFrame (i j m : Fin n) (x : N) :
    (MetricFrame.ofFrame he).bracket () i j m x = structureFunction he i j m x := by
  have h (f : Fin n → (x : N) → TangentSpace I x) (hf : IsLocalFrameOn I E ∞ f univ) (h : f = e) :
      hf.coeff m x (VectorField.mlieBracket I (f i) (f j) x) =
        he.coeff m x (VectorField.mlieBracket I (e i) (e j) x) := by
    subst h
    rfl
  exact h _ ((MetricFrame.ofFrame he).isLocalFrameOn_gauge ()) (gauge_ofFrame he)

section Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : N → PiLp 2 fun _ : Fin n => V} {x : N}

theorem forms_read_ofFrame (a : N → PiLp 2 fun _ : Fin n => V) :
    (MetricBundle.trivial (MetricFrame.ofFrame he) V).forms.read () a = a := by
  funext x
  ext i
  show ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • a x j = a x i
  simp [Matrix.one_apply]

/-- Smooth one-forms at a point. -/
theorem isSmoothAt_forms_ofFrame :
    (MetricBundle.trivial (MetricFrame.ofFrame he) V).forms.IsSmoothAt a x ↔
      ∀ i, ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => a y i) x := by
  rw [MetricBundle.isSmoothAt_iff (k := ()) (mem_univ x), forms_read_ofFrame]
  refine ⟨fun h i =>
    (PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).contMDiff.contMDiffAt.comp x h, fun h => ?_⟩
  exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2 h)

variable (ha : (MetricBundle.trivial (MetricFrame.ofFrame he) V).forms.IsDiffAt a x)
include ha

/-- **The exterior derivative.** -/
theorem extDeriv_ofFrame (i j : Fin n) :
    (MetricBundle.trivial (MetricFrame.ofFrame he) V).extDeriv a i j x =
      frameDeriv e i (fun y => a y j) x - frameDeriv e j (fun y => a y i) x -
        ∑ m, structureFunction he i j m x • a x m := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := MetricBundle.sum_turn_extDeriv (k := ()) (mem_univ x) ha i j
  rw [gauge_ofFrame, forms_read_ofFrame] at h
  simp only [bracket_ofFrame] at h
  have h1 : ∑ p, ∑ q, ((1 : Matrix (Fin n) (Fin n) ℝ) i p * (1 : Matrix (Fin n) (Fin n) ℝ) j q) •
      (MetricBundle.trivial (MetricFrame.ofFrame he) V).extDeriv a p q x =
        (MetricBundle.trivial (MetricFrame.ofFrame he) V).extDeriv a i j x := by
    simp [Matrix.one_apply, ite_smul]
  refine h1.symm.trans (h.trans ?_)
  have h2 (i : Fin n) (v : V) : ∑ p, (MetricFrame.ofFrame he).turn () x i p •
      (MetricBundle.trivial (MetricFrame.ofFrame he) V).form () p x v = 0 :=
    Finset.sum_eq_zero fun p _ => smul_zero _
  rw [h2, h2, sub_zero, add_zero]

/-- **The divergence.** -/
theorem divergence_ofFrame : (MetricBundle.trivial (MetricFrame.ofFrame he) V).divergence a x =
    ∑ i, (frameDeriv e i (fun y => a y i) x + frameDivergence he i x • a x i) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := MetricBundle.turn_divergence (k := ()) (mem_univ x) ha
  rw [gauge_ofFrame, forms_read_ofFrame] at h
  simp only [bracket_ofFrame] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  have h2 : ∑ p, (MetricFrame.ofFrame he).turn () x i p •
      (MetricBundle.trivial (MetricFrame.ofFrame he) V).form () p x (a x i) = 0 :=
    Finset.sum_eq_zero fun p _ => smul_zero _
  rw [h2, add_zero]
  rfl

end Forms

/-- **The curvature.** -/
theorem curvature_ofFrame [BoundarylessManifold I N] {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : N}
    (hA : (QuaternionBundle.trivial (MetricFrame.ofFrame he)).forms.IsDiffAt A x) (i j : Fin n) :
    (QuaternionBundle.trivial (MetricFrame.ofFrame he)).curvature A i j x =
      PropertyP.curvature he (fun i y => A y i) i j x := by
  set T := MetricFrame.ofFrame he
  set Q := QuaternionBundle.trivial T
  have h0 : Q.localForm () 0 = 0 := by
    have h : innerPart (0 : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 0 := by
      show (⟨0, (0 : ℍ[ℝ]).imK / 2, (0 : ℍ[ℝ]).imI / 2, (0 : ℍ[ℝ]).imJ / 2⟩ : ℍ[ℝ]) = 0
      ext <;> simp
    funext i y
    refine Finset.sum_eq_zero fun j _ => ?_
    show (1 : Matrix (Fin n) (Fin n) ℝ) i j • (innerPart (0 : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) + 0) = 0
    rw [h, add_zero, smul_zero]
  have h1 (a b : Fin n) (y : T.piece ()) : PropertyP.curvature (T.isLocalFrameOn_gaugeFrame ())
      (Q.localForm () 0) a b y = 0 := by
    have hd (i : Fin n) : frameDeriv (T.gaugeFrame ()) i (0 : T.piece () → ℍ[ℝ]) y = 0 :=
      frameDeriv_fun_const _ i 0 y
    rw [h0]
    simp [PropertyP.curvature, PropertyP.extDeriv, Ring.lie_def, hd]
  have h2 : Q.curvature 0 i j x = 0 := (congrArg (Q.turn () x).symm (Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => (congrArg _ (h1 a b ⟨x, mem_univ x⟩)).trans
      (smul_zero _))).trans (map_zero _)
  rw [QuaternionBundle.curvature_eq hA, h2, zero_add]
  exact congrArg (· + ⁅A x i, A x j⁆) (extDeriv_ofFrame he hA i j)

end FurtherProofs.InstantonKnot
