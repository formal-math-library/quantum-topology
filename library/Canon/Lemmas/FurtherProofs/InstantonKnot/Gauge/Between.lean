/-
The bundle of homomorphisms between two connections of a bundle of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.DefectForm

/-!
# Homomorphisms between two connections

Let `A` and `B` be connections of a bundle of quaternion algebras.  The sections `f` of this bundle
are homomorphisms from `B` to `A`, with the covariant derivative `∇f + A f - f B`, which is the
defect of `f`.  They form a metric bundle.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.between hA hB`: the bundle.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.gradient_between`: the covariant derivative.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallelPairing_between`: products with sections
  and forms for the connection `B`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvatureMap_between`: the curvature.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]} {x : M}

/-- Products with imaginary quaternions are skew. -/
private theorem inner_mul_add_inner_mul {a b : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0) (p q : ℍ[ℝ]) :
    ⟪a * p - p * b, q⟫ + ⟪p, a * q - q * b⟫ = 0 := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_sub,
    Quaternion.re_star, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, ha, hb]
  ring

/-- Products with connections from both sides are a form with values in the skew maps. -/
theorem isSkewForm_between [CompleteSpace E] (hA : F.IsConnection A) (hB : F.IsConnection B) :
    F.IsSkewForm fun i x => LinearMap.mulLeft ℝ (A x i) - LinearMap.mulRight ℝ (B x i) where
  contMDiffOn k i p := by
    have h1 := MetricBundle.isSmooth_forms_iff.1 hA.1 k i
    have h2 := MetricBundle.isSmooth_forms_iff.1 hB.1 k i
    have h (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) {a : M → ℍ[ℝ]}
        (ha : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ a (T.source k)) :
        ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => L (a x) p) (T.source k) :=
      (ContinuousLinearMap.contMDiff _).comp_contMDiffOn ha |>.clm_apply contMDiffOn_const
    refine ((h (LinearMap.mul ℝ ℍ[ℝ]).toContinuousBilinearMap h1).sub
      (h (LinearMap.mul ℝ ℍ[ℝ]).flip.toContinuousBilinearMap h2)).congr fun x _ => ?_
    show ∑ j, T.turn k x i j • F.turn k x (A x j * (F.turn k x).symm p -
      (F.turn k x).symm p * B x j) = (∑ j, T.turn k x i j • F.turn k x (A x j)) * p -
        p * ∑ j, T.turn k x i j • F.turn k x (B x j)
    simp only [map_sub, F.turn_mul, LinearIsometryEquiv.apply_symm_apply, Finset.sum_mul,
      Finset.mul_sum, smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
  inner i x p q := inner_mul_add_inner_mul (hA.2 x i) (hB.2 x i) p q

/-- **The homomorphisms from the connection `B` to the connection `A`.** -/
def between [CompleteSpace E] (hA : F.IsConnection A) (hB : F.IsConnection B) :
    MetricBundle T ℍ[ℝ] :=
  F.toMetricBundle.twist (isSkewForm_between hA hB)

variable [FiniteDimensional ℝ E] (hA : F.IsConnection A) (hB : F.IsConnection B)

/-- The covariant derivative along a vector of the frame. -/
theorem deriv_between (i : Fin n) (f : M → ℍ[ℝ]) (x : M) :
    (F.between hA hB).deriv i f x = F.defect A B f x i := by
  refine (MetricBundle.deriv_twist (isSkewForm_between hA hB) i f x).trans ?_
  exact (add_sub_assoc _ _ _).symm

/-- **The covariant derivative** is the defect. -/
theorem gradient_between (f : M → ℍ[ℝ]) : (F.between hA hB).gradient f = F.defect A B f :=
  funext fun x => PiLp.ext fun i => deriv_between hA hB i f x

/-- **Products** of homomorphisms with sections and forms for the connection `B`. -/
theorem isParallelPairing_between : IsParallelPairing (F.between hA hB)
    (F.recentre hB.1).toMetricBundle (F.between hA hB) (LinearMap.mul ℝ ℍ[ℝ]) where
  turn hk p q := F.turn_mul _ _ p q
  form {k x} hk i p q := by
    have h1 (p : ℍ[ℝ]) : (F.between hA hB).form k i x p = F.form k i x p +
        F.turn k x (A x i * (F.turn k x).symm p - (F.turn k x).symm p * B x i) := rfl
    have h2 (q : ℍ[ℝ]) : (F.recentre hB.1).form k i x q = F.form k i x q +
        F.turn k x (B x i * (F.turn k x).symm q - (F.turn k x).symm q * B x i) := rfl
    rw [h1]
    show _ = (F.between hA hB).form k i x p * q + p * (F.recentre hB.1).form k i x q
    rw [h1, h2]
    simp only [LinearMap.mul_apply', F.form_mul, map_sub, F.turn_mul,
      LinearIsometryEquiv.apply_symm_apply]
    noncomm_ring

variable [BoundarylessManifold I M]

/-- **The curvature.** -/
theorem curvatureMap_between (i j : Fin n) (x : M) (p : ℍ[ℝ]) :
    (F.between hA hB).curvatureMap i j x p = F.curvature A i j x * p - p * F.curvature B i j x := by
  set u : M → ℍ[ℝ] := fun y => (F.turn (T.index x) y).symm (F.turn (T.index x) x p)
  have hu : F.IsSmoothAt u x :=
    (contMDiffAt_const (c := F.turn (T.index x) x p)).congr_of_eventuallyEq
      (.of_forall fun y => (F.turn (T.index x) y).apply_symm_apply _)
  have hu' : (F.between hA hB).IsSmoothAt u x := hu
  have hp : u x = p := (F.turn (T.index x) x).symm_apply_apply p
  have h1 := extDeriv_defect (hA.1.isDiffAt x) (hB.1.isDiffAt x) hu i j
  have h2 (i j : Fin n) : (F.between hA hB).forms.deriv i (F.defect A B u) x j =
      F.forms.deriv i (F.defect A B u) x j +
        (A x i * F.defect A B u x j - F.defect A B u x j * B x i) :=
    MetricBundle.forms_deriv_twist (isSkewForm_between hA hB) i _ x j
  rw [← hp, ← MetricBundle.extDeriv_gradient hu', gradient_between, MetricBundle.extDeriv, h2, h2]
  rw [MetricBundle.extDeriv] at h1
  rw [curvature_eq (hA.1.isDiffAt x), curvature_eq (hB.1.isDiffAt x)]
  simp only [defect_apply, Ring.lie_def] at h1 ⊢
  linear_combination (norm := noncomm_ring) h1

end FurtherProofs.InstantonKnot.QuaternionBundle
