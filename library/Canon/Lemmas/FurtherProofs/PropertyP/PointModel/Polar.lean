/-
Polar coordinates of four-space as a product end.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RotationTerm
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime

/-!
# Polar coordinates

On a manifold which is identified with the quaternions let a frame be `|y|` times a constant
oriented orthonormal frame where `|y| ≥ 1`.  In the coordinates `log |y|` and `y / |y|` this part is
the product of a half line with the three-sphere.

## Main definitions

* `FurtherProofs.PropertyP.sphereTurn`: the rotation of the basis by a unit quaternion.

## Main results

* `FurtherProofs.PropertyP.exists_isProductEnd_polar`: the product end.
-/

open scoped Manifold ContDiff Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed InstantonFloer.Closed
open InstantonFloer (cylinderFrame)

theorem quaternionBasis_zero : quaternionBasis 0 = 1 := by
  have h := coe_quaternionBasis_repr (quaternionBasis 0)
  rw [Basis.repr_self] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp at h0 h1 h2 h3
  ext <;> simp [← h0, ← h1, ← h2, ← h3]

theorem quaternionBasis_succ (i : Fin 3) :
    quaternionBasis i.succ = SingularInstanton.imUnit i := by
  have h := coe_quaternionBasis_repr (quaternionBasis i.succ)
  rw [Basis.repr_self] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  fin_cases i <;> simp at h0 h1 h2 h3 <;>
    ext <;> simp [← h0, ← h1, ← h2, ← h3, SingularInstanton.imUnit]

/-- The rotation which carries the standard basis to its products with a unit quaternion. -/
def sphereTurn (p : RoundThree) : Matrix (Fin 4) (Fin 4) ℝ :=
  (quaternionBasis.toMatrix fun i => unitQuaternion p * quaternionBasis i)ᵀ

theorem sum_sphereTurn_smul (p : RoundThree) (i : Fin 4) :
    ∑ l, sphereTurn p i l • quaternionBasis l = unitQuaternion p * quaternionBasis i :=
  quaternionBasis.sum_repr _

theorem sphereTurn_mem (p : RoundThree) :
    sphereTurn p ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have hp := unitQuaternion_mem_gaugeGroup.2 p
  have hin : ∀ v w : ℍ[ℝ], ∑ l, quaternionBasis.repr v l * quaternionBasis.repr w l = ⟪v, w⟫ :=
    fun v w => by
      rw [coe_quaternionBasis_repr, coe_quaternionBasis_repr, Quaternion.inner_def]
      simp [Fin.sum_univ_four]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · ext i k
    have h1 : (sphereTurn p * (sphereTurn p)ᵀ) i k =
        ⟪unitQuaternion p * quaternionBasis i, unitQuaternion p * quaternionBasis k⟫ :=
      (Matrix.mul_apply).trans (hin _ _)
    have h2 : ⟪unitQuaternion p * quaternionBasis i, unitQuaternion p * quaternionBasis k⟫ =
        ⟪quaternionBasis i, quaternionBasis k⟫ := by
      have h3 : star (unitQuaternion p) * unitQuaternion p = 1 := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp, one_mul,
          Quaternion.coe_one]
      rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, re_mul_comm, mul_assoc,
        ← mul_assoc (star _) (unitQuaternion p), h3, one_mul, re_mul_comm]
    refine h1.trans (h2.trans ((hin _ _).symm.trans ?_))
    simp [Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  · rw [sphereTurn, Matrix.det_transpose]
    refine (det_quaternionBasis_mul (unitQuaternion p) quaternionBasis).trans ?_
    rw [hp, one_pow, one_mul, Basis.det_self]

/-- Changes of the basis. -/
private theorem sum_mul_transpose_smul (A : Matrix (Fin 4) (Fin 4) ℝ) {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : Oᵀ * O = 1) (i : Fin 4) (c : ℝ) :
    ∑ k, (A * Oᵀ) i k • (c • ∑ l, O k l • quaternionBasis l) =
      c • ∑ l, A i l • quaternionBasis l := by
  have h : ∀ l, ∑ k, (A * Oᵀ) i k * O k l = A i l := fun l => by
    rw [← Matrix.mul_apply, mul_assoc, hO, mul_one]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← h l]
  simp only [smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  exact congrArg (· • _) (Finset.sum_congr rfl fun k _ => by ring)

/-- A smooth positive function which is the identity from `1 / 2` on. -/
private theorem exists_positive : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, 0 < θ s) ∧
    (∀ s, 1 / 2 ≤ s → θ s = s) ∧ ∀ s, s ≤ 1 → θ s ≤ 1 := by
  refine ⟨fun s => 1 / 2 + (s - 1 / 2) * Real.smoothTransition (4 * s - 1), ?_, fun s => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  · have h0 := Real.smoothTransition.nonneg (4 * s - 1)
    have h1 := Real.smoothTransition.le_one (4 * s - 1)
    rcases le_or_gt s (1 / 4) with hs | hs
    · simp only [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s - 1 ≤ 0)]
      norm_num
    · show 0 < 1 / 2 + (s - 1 / 2) * _
      nlinarith
  · simp only [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * s - 1)]
    ring
  · have h0 := Real.smoothTransition.nonneg (4 * s - 1)
    have h1 := Real.smoothTransition.le_one (4 * s - 1)
    show 1 / 2 + (s - 1 / 2) * _ ≤ 1
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The logarithm of the norm, changed near the origin. -/
private theorem exists_time (Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ]) : ∃ τ : X → ℝ,
    ContMDiff I 𝓘(ℝ) ∞ τ ∧ (∀ x, 1 ≤ ‖Λ x‖ → τ x = Real.log ‖Λ x‖) ∧
      (∀ x, ‖Λ x‖ ≤ 1 → τ x ≤ 0) ∧ IsCompact {x | τ x ≤ 1} := by
  obtain ⟨θ, hθ, h0, h1, h2⟩ := exists_positive
  have hc : ContMDiff I 𝓘(ℝ) ∞ fun x => Real.log (θ (‖Λ x‖ ^ 2)) / 2 := by
    have h3 : ContDiff ℝ ∞ fun y : ℍ[ℝ] => Real.log (θ (‖y‖ ^ 2)) / 2 :=
      ((hθ.comp (contDiff_norm_sq ℝ)).log fun y => (h0 _).ne').div_const 2
    exact h3.comp_contMDiff Λ.contMDiff
  have h3 : ∀ x, 1 ≤ ‖Λ x‖ → Real.log (θ (‖Λ x‖ ^ 2)) / 2 = Real.log ‖Λ x‖ := fun x hx => by
    rw [h1 _ (by nlinarith), Real.log_pow]
    push_cast
    ring
  refine ⟨_, hc, h3, fun x hx => ?_, ?_⟩
  · have := Real.log_nonpos (h0 _).le (h2 (‖Λ x‖ ^ 2) (by nlinarith [norm_nonneg (Λ x)]))
    linarith
  · refine ((isCompact_closedBall (0 : ℍ[ℝ]) (Real.exp 1)).image
      Λ.symm.continuous).of_isClosed_subset (isClosed_le hc.continuous continuous_const)
        fun x hx => ?_
    refine ⟨Λ x, mem_closedBall_zero_iff.2 ?_, Λ.symm_apply_apply x⟩
    rcases le_or_gt ‖Λ x‖ 1 with h4 | h4
    · exact h4.trans (Real.one_le_exp zero_le_one)
    · rw [mem_ofPred_eq, h3 x h4.le] at hx
      rwa [← Real.log_le_iff_le_exp (by linarith)]

variable {G : Type*} [Group G] [Subsingleton G] [MulAction G X] [MulAction G RoundThree]
  {e : Fin 4 → (x : X) → TangentSpace I x}

/-- **Polar coordinates are a product end.** -/
theorem exists_isProductEnd_polar (Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ]) {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hend : ∀ x, 1 ≤ ‖Λ x‖ → ∀ i, (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (e i x) : ℍ[ℝ]) =
      ‖Λ x‖ • ∑ l, O i l • quaternionBasis l) :
    ∃ (τ : X → ℝ) (R : RoundThree → Matrix (Fin 4) (Fin 4) ℝ)
      (j : OpenPartialHomeomorph (ℝ × RoundThree) X),
      IsProductEnd G sphereModel.toFun e τ R j ∧ ContMDiff I 𝓘(ℝ) ∞ τ ∧ IsCompact {x | τ x ≤ 1} ∧
        ∀ p, Λ (j p) = Real.exp p.1 • unitQuaternion p.2 := by
  obtain ⟨τ, hτ, hτ1, hτ0, hc⟩ := exists_time Λ
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hpos : ∀ x, 0 < τ x ↔ 1 < ‖Λ x‖ := fun x => by
    refine ⟨fun h => lt_of_not_ge fun h1 => h.not_ge (hτ0 x h1), fun h => ?_⟩
    rw [hτ1 x h.le]
    exact Real.log_pos h
  have hu := unitQuaternion_mem_gaugeGroup.1
  have hu1 := unitQuaternion_mem_gaugeGroup.2
  let v : RoundThree := ⟨EuclideanSpace.single 0 1, by simp⟩
  let Φ : ℝ × RoundThree → ℍ[ℝ] := fun p => Real.exp p.1 • unitQuaternion p.2
  let ρ : X → RoundThree := fun x => SphereCone.radial v (Quaternion.linearIsometryEquivTuple (Λ x))
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ :=
    (Real.contDiff_exp.comp_contMDiff contMDiff_fst).smul (hu.comp contMDiff_snd)
  have hn : ∀ p, ‖Φ p‖ = Real.exp p.1 := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hu1, mul_one]
  have h0 : ∀ x, 0 < τ x → Λ x ≠ 0 := fun x hx h0 => by
    have := (hpos x).1 hx
    rw [h0, norm_zero] at this
    exact this.not_ge zero_le_one
  have hρ : ∀ x, 0 < τ x → unitQuaternion (ρ x) = ‖Λ x‖⁻¹ • Λ x := fun x hx => by
    rw [unitQuaternion, SphereCone.coe_radial v
      ((map_ne_zero_iff _ Quaternion.linearIsometryEquivTuple.injective).2 (h0 x hx)),
      LinearIsometryEquiv.norm_map, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hρΦ : ∀ p x, Λ x = Φ p → ρ x = p.2 := fun p x hx => by
    have h1 : Quaternion.linearIsometryEquivTuple (Λ x) =
        Real.exp p.1 • (p.2 : EuclideanSpace ℝ (Fin 4)) := by
      rw [hx, map_smul, unitQuaternion, LinearIsometryEquiv.apply_symm_apply]
    exact (congrArg (SphereCone.radial v) h1).trans
      (SphereCone.radial_smul v (Real.exp_pos _) p.2)
  have hsm : ContMDiffOn I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x => (Real.log ‖Λ x‖, ρ x))
      {x | 0 < τ x} := by
    have h1 : ContDiffOn ℝ ∞ (fun y : ℍ[ℝ] => Real.log ‖y‖) {y | y ≠ 0} := fun y hy =>
      ((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy)).contDiffWithinAt
    exact (h1.contMDiffOn.comp Λ.contMDiff.contMDiffOn h0).prodMk
      ((SphereCone.contMDiffOn_radial v).comp
        (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.comp_contMDiff
          Λ.contMDiff).contMDiffOn fun x hx =>
          (map_ne_zero_iff _ Quaternion.linearIsometryEquivTuple.injective).2 (h0 x hx))
  let j : OpenPartialHomeomorph (ℝ × RoundThree) X :=
    { toFun := fun p => Λ.symm (Φ p)
      invFun := fun x => (Real.log ‖Λ x‖, ρ x)
      source := Ioi 0 ×ˢ univ
      target := {x | 0 < τ x}
      map_source' := fun p hp => (hpos _).2 (by
        rw [Λ.apply_symm_apply, hn]
        exact Real.one_lt_exp_iff.2 hp.1)
      map_target' := fun x hx => ⟨Real.log_pos ((hpos x).1 hx), mem_univ _⟩
      left_inv' := fun p hp => by
        refine Prod.ext ?_ (hρΦ p _ (Λ.apply_symm_apply _))
        simp only [Λ.apply_symm_apply, hn, Real.log_exp]
      right_inv' := fun x hx => by
        have h1 := (hpos x).1 hx
        have h2 : Φ (Real.log ‖Λ x‖, ρ x) = Λ x := by
          simp only [Φ]
          rw [hρ x hx, Real.exp_log (by linarith), smul_smul, mul_inv_cancel₀ (by linarith),
            one_smul]
        rw [h2, Λ.symm_apply_apply]
      open_source := isOpen_Ioi.prod isOpen_univ
      open_target := isOpen_lt continuous_const hτ.continuous
      continuousOn_toFun := (Λ.symm.continuous.comp hΦ.continuous).continuousOn
      continuousOn_invFun := hsm.continuousOn }
  have hj : ∀ p, Λ (j p) = Φ p := fun p => Λ.apply_symm_apply _
  have hOO : Oᵀ * O = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hO).1
  have hjs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ j := Λ.symm.contMDiff.comp hΦ
  refine ⟨τ, fun p => sphereTurn p * Oᵀ, j,
    { source_eq := rfl
      target_eq := rfl
      contMDiffOn := hjs.contMDiffOn
      contMDiffOn_symm := hsm
      contMDiff_turn := fun i k => ?_
      turn_mem := fun y => ?_
      mfderiv_eq := fun p i hp => ?_
      height := fun p hp => ?_
      smul := fun g t y _ => ?_ }, hτ, hc, hj⟩
  · have h1 : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => sphereTurn y i l := fun l =>
      (LinearMap.toContinuousLinearMap (quaternionBasis.coord l ∘ₗ
        LinearMap.mulRight ℝ (quaternionBasis i))).contDiff.comp_contMDiff hu
    simp only [Matrix.mul_apply]
    exact ContMDiff.sum fun l _ => (h1 l).mul contMDiff_const
  · refine mul_mem (sphereTurn_mem y) (Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, ?_⟩)
    · refine (Matrix.mem_orthogonalGroup_iff _ _).2 ?_
      rw [Matrix.transpose_transpose]
      exact hOO
    · rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 hO).2]
  · refine (Λ.mfderivToContinuousLinearEquiv (by simp) (j p)).injective ?_
    have h1 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ (j p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I j p
        (cylinderFrame sphereModel.toFun i p)) =
          frameDeriv (cylinderFrame sphereModel.toFun) i Φ p := by
      have h1 := mfderiv_comp p (g := Λ) (f := j) (Λ.contMDiff.mdifferentiableAt (by simp))
        (hjs.mdifferentiableAt (by simp))
      rw [show Λ ∘ j = Φ from funext hj] at h1
      exact (DFunLike.congr_fun h1 _).symm
    have h2 : frameDeriv (cylinderFrame sphereModel.toFun) i Φ p =
        Real.exp p.1 • (unitQuaternion p.2 * quaternionBasis i) := by
      have h2 := hΦ.mdifferentiableAt (x := p) (by simp)
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [frameDeriv_cylinderFrame_zero h2]
        rw [quaternionBasis_zero, mul_one]
        exact ((Real.hasDerivAt_exp p.1).smul_const (unitQuaternion p.2)).deriv
      · rw [frameDeriv_cylinderFrame_succ h2]
        rw [quaternionBasis_succ, ← frameDeriv_unitQuaternion]
        exact frameDeriv_clm_apply _ i (Real.exp p.1 • ContinuousLinearMap.id ℝ ℍ[ℝ])
          (hu.mdifferentiableAt (by simp))
    have h3 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ (j p) (∑ k, (sphereTurn p.2 * Oᵀ) i k • e k (j p)) =
        Real.exp p.1 • (unitQuaternion p.2 * quaternionBasis i) := by
      have h3 : ∀ k, (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ (j p) (e k (j p)) : ℍ[ℝ]) =
          Real.exp p.1 • ∑ l, O k l • quaternionBasis l := fun k => by
        rw [hend (j p) (by rw [hj, hn]; exact Real.one_le_exp hp.le) k, hj, hn]
      rw [map_sum, ← sum_sphereTurn_smul, ← sum_mul_transpose_smul _ hOO]
      simp only [map_smul]
      exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (h3 k)
    exact (h1.trans h2).trans h3.symm
  · rw [hτ1 _ (by rw [hj, hn]; exact Real.one_le_exp hp.le), hj, hn, Real.log_exp]
  · rw [Subsingleton.elim g 1, one_smul, one_smul]

end FurtherProofs.PropertyP
