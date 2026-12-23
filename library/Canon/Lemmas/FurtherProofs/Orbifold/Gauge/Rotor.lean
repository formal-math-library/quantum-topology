/-
The frames of a manifold under an orbifold, as quaternions.
-/
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveOver

/-!
# Framings of the functions and one-forms

Near a point where it is a local diffeomorphism, a map from an orbifold of dimension three to a
framed manifold gives a frame of the orbifold, which becomes orthonormal by the polar decomposition.
So the functions and one-forms are framed near the point, and the frame is given by conjugations of
the quaternions.

## Main definition

* `FurtherProofs.Orbifold.rotor B`: a unit quaternion which acts as the rotation nearest to `B`.

## Main results

* `FurtherProofs.Orbifold.exists_forall_conj_eq`: rotations of the imaginary quaternions.
* `FurtherProofs.Orbifold.MetricFrame.isSmoothAt_rotor`: the framing is smooth.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (cylinderTurn quaternionTurn_cylinderTurn rotationPart rotationPart_mem)
open PropertyP (quaternionTurn)
open SingularInstanton (imUnit sum_smul_imUnit_components)

/-- Rotations of the imaginary quaternions are conjugations. -/
theorem exists_forall_conj_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧
      ∀ v : Fin 3 → ℝ, p * (∑ a, v a • imUnit a) * p⁻¹ = ∑ a, (R *ᵥ v) a • imUnit a := by
  obtain ⟨p, hp, rfl⟩ := Gauge.exists_rotationMatrix_eq hR
  refine ⟨p, hp, fun v => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := sum_smul_imUnit_components v
  obtain ⟨h0', h1', h2', h3'⟩ := sum_smul_imUnit_components (Gauge.rotationMatrix p *ᵥ v)
  rw [inv_eq_of_mul_eq_one_right (SingularInstanton.mul_star_of_norm_eq_one hp)]
  generalize ∑ a, v a • imUnit a = w at *
  refine Quaternion.ext _ _ (.trans ?_ h0'.symm) (.trans ?_ h1'.symm) (.trans ?_ h2'.symm)
    (.trans ?_ h3'.symm) <;>
  · simp [h0, h1, h2, h3, Gauge.rotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- A unit quaternion, conjugation by which is the rotation nearest to the matrix `B`. -/
def rotor (B : Matrix (Fin 3) (Fin 3) ℝ) : ℍ[ℝ] :=
  (exists_forall_conj_eq (rotationPart_mem B)).choose

theorem norm_rotor (B : Matrix (Fin 3) (Fin 3) ℝ) : ‖rotor B‖ = 1 :=
  (exists_forall_conj_eq (rotationPart_mem B)).choose_spec.1

/-- It depends on the nearest rotation only. -/
theorem rotor_congr {B B' : Matrix (Fin 3) (Fin 3) ℝ} (h : rotationPart B = rotationPart B') :
    rotor B = rotor B' := by
  have h1 {R R' : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (hR' : R' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : R = R') :
      (exists_forall_conj_eq hR).choose = (exists_forall_conj_eq hR').choose := by
    subst h
    rfl
  exact h1 (rotationPart_mem B) (rotationPart_mem B') h

/-- Conjugation by it. -/
theorem rotor_conj (B : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) :
    rotor B * q * (rotor B)⁻¹ = quaternionTurn (cylinderTurn (rotationPart B)) q := by
  set v := ![q.imI, q.imJ, q.imK]
  have h : rotor B * (∑ a, v a • imUnit a) * (rotor B)⁻¹ = _ :=
    (exists_forall_conj_eq (rotationPart_mem B)).choose_spec.2 v
  obtain ⟨h0, h1, h2, h3⟩ := sum_smul_imUnit_components v
  obtain ⟨h0', h1', h2', h3'⟩ := sum_smul_imUnit_components (rotationPart B *ᵥ v)
  have hB : rotor B ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_rotor])
  have hq : q = q.re + ∑ a, v a • imUnit a := by
    generalize ∑ a, v a • imUnit a = w at *
    ext <;> simp [h0, h1, h2, h3, v]
  rw [quaternionTurn_cylinderTurn (rotationPart_mem B)]
  nth_rw 1 [hq]
  rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_inv_cancel_right₀ hB, h]
  generalize ∑ a, (rotationPart B *ᵥ v) a • imUnit a = w at *
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
  simp [h0', h1', h2', h3', v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M] {r : X → M}

/-- The derivative of a smooth map to a manifold with a smooth frame is smooth in the gauges. -/
theorem contMDiffAt_turn_mul {n : ℕ} {S : InstantonKnot.MetricFrame J M n}
    (hS : ∀ x, ∃ k, x ∈ S.source k ∧ ∀ y ∈ S.source k, S.turn k y = 1)
    (T : InstantonKnot.MetricFrame I (Cover I X) n) {f : Cover I X → M} {c : Cover I X}
    (hf : ∀ᶠ y in 𝓝 c, ContMDiffAt I J ∞ f y) {m : T.Index} (hm : c ∈ T.source m) (i j : Fin n) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (T.turn m y * T.derivMatrix S f y) i j) c := by
  obtain ⟨k, hk, hk'⟩ := hS (f c)
  have : FiniteDimensional ℝ E' := .of_basis ((S.isLocalFrameOn k).toBasisAt hk)
  obtain ⟨U, hU, hUo, hcU⟩ := eventually_nhds_iff.1 hf
  have h1 : ContMDiffAt I J.tangent ∞ (fun y => (⟨f y, mfderiv I J f y
      (∑ l, T.turn m y i l • T.frame l y)⟩ : TangentBundle J M)) c := by
    have h2 : ContMDiffAt I.tangent J.tangent ∞ (tangentMapWithin I J f U)
        ⟨c, ∑ l, T.turn m c i l • T.frame l c⟩ :=
      (ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (fun y hy => (hU y hy).contMDiffWithinAt)
        (by simp) hUo.uniqueMDiffOn).contMDiffAt
          ((hUo.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hcU)
    have h3 := h2.comp c (((T.isLocalFrameOn m).contMDiffOn i).contMDiffAt
      ((T.isOpen_source m).mem_nhds hm))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hcU] with y hy
    exact (tangentMapWithin_eq_tangentMap (p := ⟨y, ∑ l, T.turn m y i l • T.frame l y⟩)
      (hUo.uniqueMDiffWithinAt hy) ((hU y hy).mdifferentiableAt (by simp))).symm
  refine (InstantonKnot.contMDiffAt_coeff_comp (S.isLocalFrameOn k) (S.isOpen_source k)
    (q := f) hk h1 j).congr_of_eventuallyEq ?_
  filter_upwards [hf.self_of_nhds.continuousAt.preimage_mem_nhds
    ((S.isOpen_source k).mem_nhds hk)] with y hy
  rw [S.coeff_gauge hy, hk' _ hy, Matrix.mul_apply, map_sum]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, map_sum, map_smul]
  rfl

/-- **Framings.**  The functions and one-forms are framed by a smooth frame `S` of a manifold where
the derivative of the map `r` to this manifold keeps the orientation. -/
theorem MetricFrame.isSmoothAt_rotor {S : InstantonKnot.MetricFrame J M 3}
    (hS : ∀ x, ∃ k, x ∈ S.source k ∧ ∀ y ∈ S.source k, S.turn k y = 1) (T : MetricFrame I X 3)
    {x : X} (hr : ∀ᶠ y in 𝓝 (lift x : Cover I X), ContMDiffAt I J ∞ (r ∘ proj) y ∧
      0 < (T.cover.derivMatrix S (r ∘ proj) y).det) (q : ℍ[ℝ]) :
    T.formAlgebra.IsSmoothAt (fun y => rotor (T.cover.derivMatrix S (r ∘ proj) (lift y)) * q *
      (rotor (T.cover.derivMatrix S (r ∘ proj) (lift y)))⁻¹) x := by
  have hm := T.cover.mem_source_index (lift x)
  set m := T.cover.index (lift x)
  set B := T.cover.derivMatrix S (r ∘ proj)
  have hR (y : Cover I X) := T.cover.turn_mem m y
  have h1 := InstantonKnot.contMDiffAt_rotationPart (f := fun y => T.cover.turn m y * B y)
    (contMDiffAt_turn_mul hS T.cover (hr.mono fun _ h => h.1) hm) (by
      rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hR _)).2, one_mul]
      exact hr.self_of_nhds.2)
  refine (InstantonKnot.contMDiffAt_quaternionTurn
    (S := fun y => cylinderTurn (rotationPart (T.cover.turn m y * B y)))
    (fun i j => ?_) q).congr_of_eventuallyEq ?_
  · refine Fin.cases (Fin.cases contMDiffAt_const (fun j => contMDiffAt_const) j) (fun i => ?_) i
    exact Fin.cases contMDiffAt_const (fun j => h1 i j) j
  filter_upwards [hr] with y hy
  have h2 : B (lift (proj y)) = B y := by
    have h := T.derivMatrix_move S (isMatched_base y) (by
      rw [move_base]
      exact hy.1.mdifferentiableAt (by simp))
    rwa [move_base, eq_comm] at h
  have h3 : rotationPart (T.cover.turn m y * B y) = T.cover.turn m y * rotationPart (B y) := by
    simpa using InstantonKnot.rotationPart_mul_mul hy.2 (hR y) (one_mem _)
  refine (T.cover.formAlgebra_turn m y _).trans ?_
  simp only [Function.comp_apply, rotor_conj, h2, h3]
  rw [quaternionTurn_cylinderTurn (hR y),
    quaternionTurn_cylinderTurn (mul_mem (hR y) (rotationPart_mem _)),
    quaternionTurn_cylinderTurn (rotationPart_mem _)]
  refine Quaternion.ext _ _ rfl ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end FurtherProofs.Orbifold
