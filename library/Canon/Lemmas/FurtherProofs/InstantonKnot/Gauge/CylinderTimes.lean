/-
Changes of the times on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch

/-!
# Longer cylinders

A cylinder whose lines of the time are made longer is a cylinder for another time.

## Main definition

* `FurtherProofs.InstantonKnot.changeTime`: the map which changes the times.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_changeTime`: it identifies the
  bundles.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {G : T.cylinder.Stretch} {f : ℝ ≃ₜ ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A change of the times on a cylinder. -/
def changeTime (N : Type*) [TopologicalSpace N] (f : ℝ ≃ₜ ℝ) :
    OpenPartialHomeomorph (ℝ × N) (ℝ × N) :=
  (f.prodCongr (Homeomorph.refl N)).toOpenPartialHomeomorph

/-- A matrix which multiplies the first vector by `c`. -/
private theorem sum_smul_eq {X : Type*} [AddCommGroup X] [Module ℝ X] {c : ℝ}
    (v : Fin (n + 1) → X) (i : Fin (n + 1)) :
    ∑ l, (1 + (c - 1) • Matrix.single 0 0 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i l • v l =
      (Fin.cons c fun _ => 1 : Fin (n + 1) → ℝ) i • v i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.one_apply, Matrix.single_apply, sub_smul]
  · simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]

variable (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm) (h0 : ∀ t, _root_.deriv f t ≠ 0)
  (hG : ∀ p, G.toFun p = 1 + ((_root_.deriv f p.1)⁻¹ - 1) • Matrix.single 0 0 1)
include hf hf' h0 hG

/-- **A change of the times** makes a cylinder longer. -/
theorem MetricFrame.isIdentification_changeTime :
    (T.cylinder.stretch G).IsIdentification T.cylinder (changeTime N f) where
  contMDiffOn := (hf.contMDiff.prodMap contMDiff_id).contMDiffOn
  contMDiffOn_symm := (hf'.contMDiff.prodMap contMDiff_id).contMDiffOn
  mfderiv_frame i p _ := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p.1
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv f p.1)) :=
      (hf.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have h2 := (h1.prodMap (hasMFDerivAt_id (I := I) p.2)).mfderiv
    rw [h1.mfderiv, mfderiv_id] at h2
    have h3 : (T.cylinder.stretch G).frame i p =
        (Fin.cons (deriv f p.1)⁻¹ fun _ => 1 : Fin (n + 1) → ℝ) i • T.cylinder.frame i p := by
      refine Eq.trans ?_ (sum_smul_eq (fun l => (T.cylinder.frame l p : ℝ × E)) i)
      rw [← hG]
      rfl
    rw [h3]
    refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L _) h2).trans ?_
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show (deriv f p.1)⁻¹ * 1 * deriv f p.1 = 1
      rw [mul_one, inv_mul_cancel₀ (h0 _)]
    · exact smul_zero (M := ℝ) (A := E) _
    · show (1 * 0 : ℝ) * deriv f p.1 = 0
      simp
    · exact one_smul ℝ (T.frame i p.2 : E)

/-- **Bundles** over a cylinder which is made longer. -/
theorem MetricBundle.isIdentification_changeTime [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    (F.cylinder.stretch G).IsIdentification F.cylinder (changeTime N f) := by
  refine isIdentification_of_gauge (MetricFrame.isIdentification_changeTime hf hf' h0 hG) id
    (fun _ _ _ hk => hk) (fun _ _ _ => rfl) fun k i p _ => ?_
  have h1 := sum_smul_eq (c := (_root_.deriv f p.1)⁻¹) (fun l => F.cylinder.form k l p) i
  rw [← hG] at h1
  refine Eq.trans ?_ h1.symm
  exact Fin.cases (smul_zero _).symm (fun i => (one_smul ℝ _).symm) i

end FurtherProofs.InstantonKnot
