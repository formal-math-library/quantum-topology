/-
Maps which keep the orientation act on the quaternions made of functions and self-dual forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RotationPart
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.SmoothTurn

/-!
# The quaternions of self-dual forms are natural

A partial diffeomorphism of oriented Riemannian manifolds of dimension four which keeps the
orientation has a derivative, and the rotation in its polar decomposition acts on the quaternions
made of functions and self-dual two-forms.

## Main definition

* `FurtherProofs.InstantonKnot.polarTurn A`: the rotation in the polar decomposition of `A` acts
  on the quaternions.

## Main results

* `FurtherProofs.InstantonKnot.isCovered_polarTurn`: fields of matrices give isomorphisms.
* `FurtherProofs.InstantonKnot.isCovered_selfDualAlgebra`: the derivative gives one.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set Manifold Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (valueTurn quaternionTurn leftMatrix)

variable {R S : Matrix (Fin 4) (Fin 4) ℝ}

/-- Rotations of the frame are multiplied. -/
theorem quaternionTurn_mul_apply (hR : R ∈ specialOrthogonalGroup (Fin 4) ℝ)
    (hS : S ∈ specialOrthogonalGroup (Fin 4) ℝ) (p : ℍ[ℝ]) :
    quaternionTurn (R * S) p = quaternionTurn R (quaternionTurn S p) := by
  have h1 : leftMatrix (quaternionTurn (R * S) p) * (R * S) =
      leftMatrix (quaternionTurn R (quaternionTurn S p)) * (R * S) := by
    rw [← PropertyP.mul_leftMatrix (mul_mem hR hS), mul_assoc, PropertyP.mul_leftMatrix hS,
      ← mul_assoc, PropertyP.mul_leftMatrix hR, mul_assoc]
  have h2 := congrArg (fun T => T * (R * S)ᵀ) h1
  simp only [mul_assoc _ (R * S), (mem_orthogonalGroup_iff (Fin 4) ℝ).1
    (mem_specialOrthogonalGroup_iff.1 (mul_mem hR hS)).1, mul_one] at h2
  have h3 (i) := congrFun (congrFun h2 i) 0
  exact Quaternion.ext _ _ (h3 0) (h3 1) (h3 2) (h3 3)

theorem quaternionTurn_one (p : ℍ[ℝ]) : quaternionTurn 1 p = p := by
  refine (quaternionRotation 1).injective ?_
  rw [quaternionRotation_apply, quaternionRotation_apply]
  show quaternionTurn 1 (quaternionTurn 1 p) = quaternionTurn 1 p
  rw [← quaternionTurn_mul_apply (one_mem _) (one_mem _), mul_one]

/-- The rotation in the polar decomposition of the matrix `A` acts on the quaternions. -/
def polarTurn (A : Matrix (Fin 4) (Fin 4) ℝ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionRotation ⟨(rotationPart A)ᵀ, transpose_mem (rotationPart_mem A)⟩

private theorem polarTurn_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (p : ℍ[ℝ]) :
    polarTurn A p = quaternionTurn (rotationPart A)ᵀ p :=
  quaternionRotation_apply _ p

theorem polarTurn_mul (A : Matrix (Fin 4) (Fin 4) ℝ) (p q : ℍ[ℝ]) :
    polarTurn A (p * q) = polarTurn A p * polarTurn A q := by
  simp only [polarTurn_apply, PropertyP.quaternionTurn_mul (transpose_mem (rotationPart_mem A))]

theorem polarTurn_eq_refl {A : Matrix (Fin 4) (Fin 4) ℝ} (h : A.PosDef) :
    polarTurn A = .refl ℝ ℍ[ℝ] := LinearIsometryEquiv.ext fun p => by
  rw [polarTurn_apply, rotationPart_eq_one h, transpose_one, quaternionTurn_one]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Turned quaternions depend smoothly on the rotation. -/
theorem contMDiffAt_quaternionTurn {S : M → Matrix (Fin 4) (Fin 4) ℝ} {x : M}
    (hS : ∀ i k, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => S y i k) x) (p : ℍ[ℝ]) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => quaternionTurn (S y) p) x := by
  have h1 := PropertyP.contMDiffAt_valueTurn hS
  have h2 (i : Fin 3) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∑ j : Fin 3,
      PropertyP.selfDualTurn (S y) i j * ![p.imI, p.imJ, p.imK] j) x :=
    contMDiffAt_finsetSum fun j _ => (h1 i.succ j.succ).mul contMDiffAt_const
  have h3 : ContMDiffAt I 𝓘(ℝ, Fin 4 → ℝ) ∞ (fun y => (Fin.cons p.re
      (PropertyP.selfDualTurn (S y) *ᵥ ![p.imI, p.imJ, p.imK]) : Fin 4 → ℝ)) x :=
    contMDiffAt_pi_space.2 fun i => Fin.cases contMDiffAt_const h2 i
  exact (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
    PiLp.contDiff_toLp.contDiffAt).comp_contMDiffAt h3

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] [CompleteSpace E] [CompleteSpace E']
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {j : OpenPartialHomeomorph N M}

/-- **Fields of matrices** of positive determinant along `j` which are smooth in the gauges give
isomorphisms of the bundles of functions and self-dual forms. -/
theorem isCovered_polarTurn {B : N → Matrix (Fin 4) (Fin 4) ℝ} (h0 : ∀ x ∈ j.source, 0 < (B x).det)
    (hB : ∀ k l, ∀ x ∈ j.source, j x ∈ T.source k → x ∈ T'.source l → ∀ a b,
      ContMDiffAt I' 𝓘(ℝ) ∞ (fun y => (T'.turn l y * B y * (T.turn k (j y))ᵀ) a b) x) :
    T'.selfDualAlgebra.IsCovered T.selfDualAlgebra.toMetricBundle j fun x => polarTurn (B x) := by
  intro k l x hx hk hl
  refine contMDiffAt_clm_of_apply fun p => ?_
  refine (contMDiffAt_quaternionTurn
    (S := fun y => (rotationPart (T'.turn l y * B y * (T.turn k (j y))ᵀ))ᵀ) (fun a b =>
      contMDiffAt_rotationPart (hB k l x hx hk hl) ?_ b a) p).congr_of_eventuallyEq ?_
  · rw [det_mul, det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.1 (T'.turn_mem l x)).2,
      (mem_specialOrthogonalGroup_iff.1 (T.turn_mem k _)).2, one_mul, mul_one]
    exact h0 x hx
  filter_upwards [j.open_source.eventually_mem hx] with y hy
  obtain ⟨q, rfl⟩ := (T'.selfDualAlgebra.turn l y).surjective p
  have hR := transpose_mem (rotationPart_mem (B y))
  have h2 : T'.selfDualAlgebra.readMap T.selfDualAlgebra.toMetricBundle j
      (fun x => polarTurn (B x)) k l y (T'.selfDualAlgebra.turn l y q) =
        T.selfDualAlgebra.turn k (j y) (polarTurn (B y) q) :=
    congrArg (fun q => T.selfDualAlgebra.turn k (j y) (polarTurn (B y) q))
      ((T'.selfDualAlgebra.turn l y).symm_apply_apply q)
  rw [h2, polarTurn_apply, T.selfDualAlgebra_turn, T'.selfDualAlgebra_turn,
    rotationPart_mul_mul (h0 y hy) (T'.turn_mem l y) (transpose_mem (T.turn_mem k _)),
    transpose_mul, transpose_mul, transpose_transpose, quaternionTurn_mul_apply (T.turn_mem k _)
      (mul_mem hR (transpose_mem (T'.turn_mem l y))),
    quaternionTurn_mul_apply hR (transpose_mem (T'.turn_mem l y)),
    ← quaternionTurn_mul_apply (transpose_mem (T'.turn_mem l y)) (T'.turn_mem l y),
    T'.transpose_mul_turn, quaternionTurn_one]

omit [CompleteSpace E] [CompleteSpace E'] in
/-- The derivative is smooth in the gauges. -/
theorem MetricFrame.contMDiffAt_turn_derivMatrix {n : ℕ} {T : MetricFrame I M n}
    {T' : MetricFrame I' N n} (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) {k : T.Index} {l : T'.Index} {x : N}
    (hx : x ∈ j.source) (hk : j x ∈ T.source k) (hl : x ∈ T'.source l) (a b : Fin n) :
    ContMDiffAt I' 𝓘(ℝ) ∞
      (fun y => (T'.turn l y * T'.derivMatrix T j y * (T.turn k (j y))ᵀ) a b) x := by
  have h1 : ∀ᶠ y in 𝓝 x, T'.pushMatrix T j k l (j y) =
      T'.turn l y * T'.derivMatrix T j y * (T.turn k (j y))ᵀ := by
    filter_upwards [j.open_source.eventually_mem hx,
      (j.continuousAt hx).eventually ((T.isOpen_source k).mem_nhds hk)] with y hy hy'
    rw [MetricFrame.pushMatrix_eq l hy' fun i => (push_apply (T'.frame i) hy).trans
      (MetricFrame.mfderiv_frame_eq_sum T' T j y i), j.left_inv hy]
  have h2 : j.target ∩ j.symm ⁻¹' T'.source l ∩ T.source k ∈ 𝓝 (j x) :=
    ((j.isOpen_inter_preimage_symm (T'.isOpen_source l)).inter (T.isOpen_source k)).mem_nhds
      ⟨⟨j.map_source hx, by rwa [mem_preimage, j.left_inv hx]⟩, hk⟩
  exact (((MetricFrame.contMDiffOn_pushMatrix hj hj' k l a b).contMDiffAt h2).comp x
    (hj.contMDiffAt (j.open_source.mem_nhds hx))).congr_of_eventuallyEq
      (h1.mono fun y hy => congrFun (congrFun hy.symm a) b)

/-- **The quaternions of functions and self-dual forms are natural.** -/
theorem isCovered_selfDualAlgebra (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (h0 : ∀ x ∈ j.source, 0 < (T'.derivMatrix T j x).det) :
    T'.selfDualAlgebra.IsCovered T.selfDualAlgebra.toMetricBundle j
      fun x => polarTurn (T'.derivMatrix T j x) :=
  isCovered_polarTurn h0 fun _ _ _ hx hk hl =>
    MetricFrame.contMDiffAt_turn_derivMatrix hj hj' hx hk hl

end FurtherProofs.InstantonKnot
