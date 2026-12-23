/-
A retraction of a neighbourhood of the rotations of three-space onto them, equivariant on both
sides.
-/
import Canon.InstantonFloer.Webs.BifoldConnection
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# The polar retraction near the rotations

Near the identity an endomorphism `S` of three-space has one square root near the identity, and
`X (√(X⋆ X))⁻¹` is the rotation nearest to an endomorphism `X` near a rotation.  This map is
smooth, fixes the rotations and commutes with multiplication by rotations on either side; it
makes averages of nearby intertwiners of bundles into intertwiners.

## Main results

* `GaugeAnalysis.exists_rotationRetraction`.
-/

open Set Filter Metric InstantonWeb
open scoped ContDiff Topology Ring

noncomputable section

namespace GaugeAnalysis

/-- A rotation is unitary. -/
theorem mem_unitary_of_isRotation {R : End3} (h : IsRotation R) : R ∈ unitary End3 := by
  refine Unitary.mem_iff.2 ⟨h.1, ?_⟩
  have hinj : Function.Injective R := fun v w hvw => by
    simpa [← mul_apply_eq_comp, h.1] using congrArg (star R : End3) hvw
  ext v : 1
  obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj v
  simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, one_apply_eq_self]
  exact congrArg R (by simp [← mul_apply_eq_comp, h.1])

/-- The determinant is multiplicative. -/
theorem det_mul_end (P Q : End3) : (P * Q).det = P.det * Q.det :=
  map_mul LinearMap.det P.toLinearMap Q.toLinearMap

/-- The determinant of the identity. -/
theorem det_one_end : (1 : End3).det = 1 :=
  map_one (LinearMap.det (M := EuclideanSpace ℝ (Fin 3)) (A := ℝ))

/-- The adjoint has the same determinant. -/
theorem det_star_end (P : End3) : (star P).det = P.det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ)
  rw [ContinuousLinearMap.star_eq_adjoint]
  show LinearMap.det (ContinuousLinearMap.adjoint P).toLinearMap = LinearMap.det P.toLinearMap
  rw [show (ContinuousLinearMap.adjoint P).toLinearMap = LinearMap.adjoint P.toLinearMap from rfl,
    ← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
  simp

/-- The square root near the identity: smooth, unique there and positive. -/
theorem exists_sqrtNearOne : ∃ (ε ε' : ℝ) (f : End3 → End3), 0 < ε ∧ 0 < ε' ∧
    ContDiffOn ℝ ∞ f (ball 1 ε') ∧ (∀ S ∈ ball (1 : End3) ε', f S ∈ ball 1 ε ∧ f S * f S = S) ∧
    (∀ p ∈ ball (1 : End3) ε, IsUnit p ∧ 0 < p.det) ∧
    ∀ p ∈ ball (1 : End3) ε, ∀ q ∈ ball (1 : End3) ε, p * p = q * q → p = q := by
  have hsm : ContDiff ℝ ∞ fun p : End3 => p * p := contDiff_id.mul contDiff_id
  set e : End3 ≃L[ℝ] End3 := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) with he
  have hd : HasFDerivAt (fun p : End3 => p * p) (e : End3 →L[ℝ] End3) 1 := by
    refine ((hasFDerivAt_id (1 : End3)).mul' (hasFDerivAt_id 1)).congr_fderiv ?_
    ext p v : 2
    simp [he, two_smul, Units.smul_def]
  set P := hsm.contDiffAt.toOpenPartialHomeomorph _ hd (by simp) with hP
  have h1 : (1 : End3) ∈ P.source :=
    hsm.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hP1 : P 1 = (1 : End3) := by simp [hP]
  set D : End3 → End3 →L[ℝ] End3 := fun p => fderiv ℝ (fun q : End3 => q * q) p
  have hD : Continuous D := hsm.continuous_fderiv (by simp)
  have hD1 : D 1 = e := hd.fderiv
  have hopen : IsOpen ({p : End3 | IsUnit p} ∩ {p : End3 | 0 < p.det} ∩ P.source ∩
      D ⁻¹' range ((↑) : (End3 ≃L[ℝ] End3) → End3 →L[ℝ] End3)) :=
    ((Units.isOpen.inter (isOpen_lt continuous_const ContinuousLinearMap.continuous_det)).inter
      P.open_source).inter (ContinuousLinearEquiv.isOpen.preimage hD)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 1
    ⟨⟨⟨isUnit_one, show (0 : ℝ) < (1 : End3).det by rw [det_one_end]; exact one_pos⟩, h1⟩,
      ⟨e, hD1.symm⟩⟩
  obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1
    (P.symm.isOpen_inter_preimage (isOpen_ball (x := (1 : End3)) (ε := ε))) 1
    ⟨hP1 ▸ P.map_source h1, by
      rw [mem_preimage, show P.symm 1 = 1 by
        conv_lhs => rw [← hP1]
        exact P.left_inv h1]
      exact mem_ball_self hε⟩
  refine ⟨ε, ε', P.symm, hε, hε', fun S hS => ?_, fun S hS => ⟨(hball' hS).2,
    P.right_inv (hball' hS).1⟩, fun p hp => (hball hp).1.1,
    fun p hp q hq hpq => P.injOn (hball hp).1.2 (hball hq).1.2 hpq⟩
  obtain ⟨e', he'⟩ := (hball (hball' hS).2).2
  refine (P.contDiffAt_symm (n := ∞) (f₀' := e') (hball' hS).1 ?_ hsm.contDiffAt).contDiffWithinAt
  rw [he']
  exact (hsm.differentiable (by simp) _).hasFDerivAt

/-- The nearest rotation, on the endomorphisms near the rotations. -/
theorem isRotation_mul_inverse {X : End3} {w : End3ˣ} (hXd : 0 < X.det)
    (hwd : 0 < (w : End3).det) (hsa : star (w : End3) = w) (h2 : (w : End3) * w = star X * X) :
    IsRotation (X * ((w⁻¹ : End3ˣ) : End3)) := by
  have hwi : star ((w⁻¹ : End3ˣ) : End3) = ((w⁻¹ : End3ˣ) : End3) := by
    refine left_inv_eq_right_inv (a := (w : End3)) ?_ w.mul_inv
    calc star ((w⁻¹ : End3ˣ) : End3) * w = star (star (w : End3) * ((w⁻¹ : End3ˣ) : End3)) := by
          rw [star_mul, star_star]
      _ = 1 := by rw [hsa, Units.mul_inv, star_one]
  refine ⟨?_, ?_⟩
  · rw [star_mul, hwi, mul_assoc, ← mul_assoc (star X), ← h2]
    simp [mul_assoc]
  · have hXX : X.det * X.det = (w : End3).det * (w : End3).det := by
      have h := congrArg ContinuousLinearMap.det h2
      rw [det_mul_end, det_mul_end, det_star_end] at h
      exact h.symm
    have hwX : X.det = (w : End3).det := by nlinarith
    rw [det_mul_end, hwX, ← det_mul_end, Units.mul_inv, det_one_end]

/-- **The retraction.** -/
theorem exists_rotationRetraction : ∃ (N : Set End3) (r : End3 → End3) (ε : ℝ),
    IsOpen N ∧ 0 < ε ∧ (∀ R, IsRotation R → ball R ε ⊆ N) ∧ ContDiffOn ℝ ∞ r N ∧
    (∀ X ∈ N, IsRotation (r X)) ∧ (∀ R, IsRotation R → r R = R) ∧
    ∀ R, IsRotation R → ∀ X ∈ N,
      R * X ∈ N ∧ r (R * X) = R * r X ∧ X * R ∈ N ∧ r (X * R) = r X * R := by
  obtain ⟨ε, ε', f, hε, hε', hf, hsq, hpos, huniq⟩ := exists_sqrtNearOne
  have hstar : ∀ p : End3, ‖star p - 1‖ = ‖p - 1‖ := fun p => by
    rw [← norm_star, star_sub, star_star, star_one]
  -- equivariance and symmetry of the square root
  have hfstar : ∀ S ∈ ball (1 : End3) ε', star S = S → star (f S) = f S := fun S hS hsa => by
    obtain ⟨h1, h2⟩ := hsq S hS
    refine huniq _ (mem_ball_iff_norm.2 (by rw [hstar]; exact mem_ball_iff_norm.1 h1)) _ h1 ?_
    rw [← star_mul, h2, hsa]
  have hconj : ∀ R ∈ unitary End3, ∀ p : End3, ‖star R * p * R - 1‖ = ‖p - 1‖ := fun R hR p => by
    rw [show star R * p * R - 1 = star R * (p - 1) * R by
      simp [mul_sub, sub_mul, (Unitary.mem_iff.1 hR).1], CStarRing.norm_mul_mem_unitary _ hR,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hR)]
  have hfconj : ∀ R ∈ unitary End3, ∀ S ∈ ball (1 : End3) ε',
      f (star R * S * R) = star R * f S * R := fun R hR S hS => by
    obtain ⟨h1, h2⟩ := hsq S hS
    obtain ⟨h3, h4⟩ := hsq (star R * S * R)
      (mem_ball_iff_norm.2 ((hconj R hR S).trans_lt (mem_ball_iff_norm.1 hS)))
    refine huniq _ h3 _ (mem_ball_iff_norm.2 ((hconj R hR _).trans_lt (mem_ball_iff_norm.1 h1))) ?_
    rw [h4]
    conv_lhs => rw [← h2]
    simp [mul_assoc, ← mul_assoc R (star R), (Unitary.mem_iff.1 hR).2]
  obtain ⟨N, hN⟩ : ∃ N : Set End3, N = {X | star X * X ∈ ball (1 : End3) ε' ∧ 0 < X.det} :=
    ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : End3 → End3, r = fun X => X * (f (star X * X))⁻¹ʳ := ⟨_, rfl⟩
  have hq : ContDiff ℝ ∞ fun X : End3 => star X * X :=
    ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff).mul contDiff_id
  have hNo : IsOpen N := by
    rw [hN, Set.ofPred_and]
    refine IsOpen.inter ?_ (isOpen_lt continuous_const ContinuousLinearMap.continuous_det)
    exact (isOpen_ball (x := (1 : End3)) (ε := ε')).preimage hq.continuous
  have hmul : ∀ R, IsRotation R → ∀ X ∈ N,
      R * X ∈ N ∧ r (R * X) = R * r X ∧ X * R ∈ N ∧ r (X * R) = r X * R := by
    intro R hR X hmem
    obtain ⟨hX, hXd⟩ : star X * X ∈ ball (1 : End3) ε' ∧ 0 < X.det := by rwa [hN] at hmem
    have hu := mem_unitary_of_isRotation hR
    have e1 : star (R * X) * (R * X) = star X * X := by
      rw [star_mul, mul_assoc, ← mul_assoc (star R), hR.1, one_mul]
    have e2 : star (X * R) * (X * R) = star R * (star X * X) * R := by
      simp only [star_mul, mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hN, Set.mem_ofPred_eq, e1, det_mul_end, hR.2, one_mul]
      exact And.intro hX hXd
    rotate_left
    · rw [hN, Set.mem_ofPred_eq, mem_ball_iff_norm, e2, hconj R hu, det_mul_end, hR.2, mul_one]
      exact And.intro (mem_ball_iff_norm.1 hX) hXd
    rotate_left
    · simp only [hr, e1, mul_assoc]
    · obtain ⟨⟨w, hw⟩, -⟩ := hpos _ (hsq _ hX).1
      simp only [hr, e2, hfconj R hu _ hX]
      rw [show (star R * f (star X * X) * R)⁻¹ʳ = star R * (f (star X * X))⁻¹ʳ * R from ?_]
      · simp [mul_assoc, ← mul_assoc R (star R), (Unitary.mem_iff.1 hu).2]
      let v : End3ˣ := ⟨star R, R, hR.1, (Unitary.mem_iff.1 hu).2⟩
      rw [← hw, show star R * (w : End3) * R = ((v * w * v⁻¹ : End3ˣ) : End3) from rfl,
        Ring.inverse_unit, Ring.inverse_unit]
      simp [v, mul_assoc]
  have hfix : ∀ R, IsRotation R → R ∈ N ∧ r R = R := by
    intro R hR
    have h0 : star R * R ∈ ball (1 : End3) ε' := by rw [hR.1]; exact mem_ball_self hε'
    refine ⟨by rw [hN]; exact And.intro h0 (by rw [hR.2]; exact one_pos), ?_⟩
    obtain ⟨h1, h2⟩ := hsq 1 (mem_ball_self hε')
    have : f 1 = 1 := huniq _ h1 _ (mem_ball_self hε) (by rw [h2, one_mul])
    simp [hr, hR.1, this]
  have hone : IsRotation (1 : End3) := ⟨by simp, det_one_end⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hNo 1 (hfix 1 hone).1
  refine ⟨N, r, δ, hNo, hδ, fun R hR X hX => ?_, ?_, ?_, fun R hR => (hfix R hR).2, hmul⟩
  · have hu := mem_unitary_of_isRotation hR
    have h : star R * X ∈ N := hball (mem_ball_iff_norm.2 (by
      rw [← hR.1, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
      exact mem_ball_iff_norm.1 hX))
    simpa [← mul_assoc, (Unitary.mem_iff.1 hu).2] using (hmul R hR _ h).1
  · rw [hN, hr]
    refine contDiffOn_id.mul ?_
    have hinv : ContDiffOn ℝ ∞ Ring.inverse {a : End3 | IsUnit a} := by
      rintro a ⟨v, rfl⟩
      exact (contDiffAt_ringInverse ℝ v).contDiffWithinAt
    exact hinv.comp (hf.comp hq.contDiffOn fun X hX => hX.1) fun X hX => (hpos _ (hsq _ hX.1).1).1
  · intro X hmem
    obtain ⟨hX, hXd⟩ : star X * X ∈ ball (1 : End3) ε' ∧ 0 < X.det := by rwa [hN] at hmem
    obtain ⟨h1, h2⟩ := hsq _ hX
    obtain ⟨⟨w, hw⟩, hwd⟩ := hpos _ h1
    rw [show r X = X * ((w⁻¹ : End3ˣ) : End3) by simp [hr, ← hw]]
    exact isRotation_mul_inverse hXd (hw ▸ hwd) (hw ▸ hfstar _ hX (by simp))
      (by rw [hw, h2])

end GaugeAnalysis
