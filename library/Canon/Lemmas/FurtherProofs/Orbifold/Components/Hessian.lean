/-
The extended Hessian over closed and open parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed

/-!
# The extended Hessian over closed and open parts

The extended Hessian of a local perturbation at a connection over an orbifold is, over a closed and
open part, that of the restricted perturbation.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.imaginaryPairs`: the pairs over the part.
* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.hessian_comp`: the extended Hessian.
-/

open scoped Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsClopenPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} {F : QuaternionBundle T}
  {G : QuaternionBundle T'} (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j)

include h in
omit [I.Boundaryless] [I'.Boundaryless] in
/-- The pairs over the part. -/
theorem imaginaryPairs : F.imaginaryPairs.IsClopenPart G.imaginaryPairs j where
  isIdentification := MetricBundle.IsIdentification.restrict
    (fun x hx => (h.isIdentification x hx).imp fun _ h => h.prod h.forms) _ _
  source_eq := h.source_eq
  isClosed_target := h.isClosed_target

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X'] {S : SliceTerm F}
  [CompactSpace X] [CompactSpace X'] {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The extended Hessian** over the part. -/
theorem hessian_comp (hS : S.IsLocal) (hA : F.IsConnection A) {v : SmoothSection F.imaginaryPairs}
    {w : SmoothSection G.imaginaryPairs} (hw : ∀ y, w y = v (j y)) (y : X') :
    (h.restrictTerm S).hessian (h.isConnection_comp hA) w y = S.hessian hA v (j y) := by
  have hv := QuaternionBundle.isSmooth_imaginaryPairs.1 v.isSmooth
  have h1 : (fun y => (w y).1.fst) = (fun x => (v x).1.fst) ∘ j :=
    funext fun y => congrArg (fun p => p.1.fst) (hw y)
  have h2 : (fun y => (w y).1.snd) = (fun x => (v x).1.snd) ∘ j :=
    funext fun y => congrArg (fun p => p.1.snd) (hw y)
  have hj := h.mem_source y
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_)))
  · refine congrArg (· + (0 : ℍ[ℝ])) ((QuaternionBundle.hessian_fst _ w y).trans
      (Eq.trans ?_ (QuaternionBundle.hessian_fst hA.1 v (j y)).symm))
    rw [h2, MetricBundle.IsIdentification.divergence_comp h.isIdentification hj (hv.2.isDiffAt _),
      hw]
    rfl
  · refine congrArg₂ (· + ·) ((QuaternionBundle.hessian_snd _ w y i).trans
      (Eq.trans ?_ (QuaternionBundle.hessian_snd hA.1 v (j y) i).symm)) ?_
    · rw [QuaternionBundle.covExtDeriv, QuaternionBundle.covExtDeriv, h1, h2,
        MetricBundle.IsIdentification.extDeriv_comp h.isIdentification hj (hv.2.isDiffAt _),
        QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply,
        h.deriv_comp (hv.1.isDiffAt _), hw]
      rfl
    · have h3 := h.restrictTerm_deriv hS hA (a := fun x => (v x).1.snd)
        ⟨hv.2, fun x i => (v x).2.2 i⟩
      rw [← h2] at h3
      exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (congrFun h3 y)

end FurtherProofs.Orbifold.MetricBundle.IsClopenPart
