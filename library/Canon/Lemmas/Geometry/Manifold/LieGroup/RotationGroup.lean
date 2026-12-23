/-
The rotation group of three-space as a Lie group.
-/
import Canon.Lemmas.ChernSimons.FormUnique.Loop
import Canon.Lemmas.Geometry.Manifold.LieGroup.DiscreteQuotient
import Canon.Lemmas.Geometry.Manifold.LieGroup.HomBracket
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino

/-!
# The rotation group of three-space

The group `SO(3)` is the group of unit quaternions up to sign.  Its Lie algebra has a basis `e` with
`[e₀, e₁] = e₂` and the cyclic images, the images of `i/2`, `j/2`, `k/2`.  The rotations about the
first axis form a loop, which turns once around in unit time.

## Main definitions

* `RotationGroup`: the group.
* `RotationGroup.basis`: the basis of its Lie algebra.
* `RotationGroup.turnLoop`: the loop of the rotations about an axis.

## Main results

* `RotationGroup.lie_basis`: the brackets of the basis.
* `RotationGroup.velocity_turnLoop`: the velocity of the loop.
-/

open Metric Module Set Quaternion
open scoped Quaternion Manifold ContDiff Real Topology

noncomputable section

namespace RotationGroup

/-- The signs among the unit quaternions. -/
def signs : Subgroup (sphere (0 : ℍ[ℝ]) 1) where
  carrier := {x | (x : ℍ[ℝ]) = 1 ∨ (x : ℍ[ℝ]) = -1}
  mul_mem' {a b} ha hb := by
    rw [mem_ofPred_eq, Metric.unitSphere.coe_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by
    rw [mem_ofPred_eq, Metric.unitSphere.coe_inv]
    rcases ha with ha | ha <;> simp [ha, inv_neg]

instance : signs.Normal where
  conj_mem a ha g := by
    show ((g * a * g⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = 1 ∨
      ((g * a * g⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = -1
    have hg : (g : ℍ[ℝ]) ≠ 0 := ne_zero_of_mem_unit_sphere g
    rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_inv]
    rcases ha with ha | ha <;> simp [ha, hg]

instance : Finite signs :=
  Finite.of_injective (β := ({1, -1} : Set ℍ[ℝ])) (fun a => ⟨(a : ℍ[ℝ]), a.2⟩) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk_eq_mk.1 h))

end RotationGroup

/-- The rotation group `SO(3)` of three-space: the unit quaternions up to sign. -/
abbrev RotationGroup : Type := LieGroup.DiscreteQuotient RotationGroup.signs

namespace RotationGroup

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere
  lieGroup_three_unitSphere

/-- The derivative of the inclusion of the unit quaternions at the identity. -/
abbrev inclusionDeriv : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) →L[ℝ] ℍ[ℝ] :=
  LieGroup.algebraDeriv (𝓡 3) (unitSphereHom : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ])

/-- The derivative of the inclusion is injective. -/
theorem injective_inclusionDeriv : Function.Injective inclusionDeriv :=
  injective_mvfderiv_subtypeVal_sphere 1

/-- The tangent vectors at the identity are the imaginary quaternions. -/
theorem exists_inclusionDeriv_eq_iff {p : ℍ[ℝ]} : (∃ a, inclusionDeriv a = p) ↔ p.re = 0 := by
  have h : (∃ a, inclusionDeriv a = p) ↔
      p ∈ (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) 1).range := Iff.rfl
  rw [h, range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
    Quaternion.inner_def]
  simp

/-- The coordinates of an imaginary quaternion in `i/2`, `j/2`, `k/2`. -/
def halfCoord : ℍ[ℝ] →ₗ[ℝ] Fin 3 → ℝ where
  toFun p := ![2 * p.imI, 2 * p.imJ, 2 * p.imK]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

/-- The Lie algebra of the unit quaternions in the coordinates of `i/2`, `j/2`, `k/2`. -/
def quaternionCoord : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) ≃ₗ[ℝ] Fin 3 → ℝ :=
  LinearEquiv.ofBijective (halfCoord ∘ₗ inclusionDeriv.toLinearMap) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun v => ?_⟩
    · have h : inclusionDeriv a = 0 := by
        have h0 := congrFun ha 0
        have h1 := congrFun ha 1
        have h2 := congrFun ha 2
        simp [halfCoord] at h0 h1 h2
        exact Quaternion.ext _ _ (exists_inclusionDeriv_eq_iff.1 ⟨a, rfl⟩) h0 h1 h2
      exact injective_inclusionDeriv (h.trans (map_zero _).symm)
    · obtain ⟨a, ha⟩ := (exists_inclusionDeriv_eq_iff
        (p := ⟨0, v 0 / 2, v 1 / 2, v 2 / 2⟩)).2 rfl
      refine ⟨a, ?_⟩
      rw [LinearMap.comp_apply]
      refine (congrArg halfCoord ha).trans (funext fun i => ?_)
      fin_cases i <;> simp [halfCoord] <;> ring

/-- The tangent vector with given coordinates. -/
theorem inclusionDeriv_quaternionCoord_symm (v : Fin 3 → ℝ) :
    inclusionDeriv (quaternionCoord.symm v) = ⟨0, v 0 / 2, v 1 / 2, v 2 / 2⟩ := by
  have h : halfCoord (inclusionDeriv (quaternionCoord.symm v)) = v :=
    quaternionCoord.apply_symm_apply v
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [halfCoord] at h0 h1 h2
  refine Quaternion.ext _ _ (exists_inclusionDeriv_eq_iff.1 ⟨_, rfl⟩) ?_ ?_ ?_ <;> simp <;> linarith

/-- The cross product of two vectors. -/
abbrev cross (v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

/-- The commutator of two imaginary quaternions is given by the cross product. -/
theorem commutator_eq (v w : Fin 3 → ℝ) :
    (⟨0, v 0 / 2, v 1 / 2, v 2 / 2⟩ : ℍ[ℝ]) * (⟨0, w 0 / 2, w 1 / 2, w 2 / 2⟩ : ℍ[ℝ]) -
      (⟨0, w 0 / 2, w 1 / 2, w 2 / 2⟩ : ℍ[ℝ]) * (⟨0, v 0 / 2, v 1 / 2, v 2 / 2⟩ : ℍ[ℝ]) =
      ⟨0, cross v w 0 / 2, cross v w 1 / 2, cross v w 2 / 2⟩ := by
  have h : ∀ p q : ℍ[ℝ], p.re = 0 → q.re = 0 → p * q - q * p =
      ⟨0, 2 * (p.imJ * q.imK - p.imK * q.imJ), 2 * (p.imK * q.imI - p.imI * q.imK),
        2 * (p.imI * q.imJ - p.imJ * q.imI)⟩ := fun p q hp hq => by
    ext <;> simp [hp, hq] <;> ring
  refine (h _ _ rfl rfl).trans ?_
  ext <;> simp [cross] <;> ring

/-- The bracket of the Lie algebra of the unit quaternions is the cross product. -/
theorem lie_quaternionCoord_symm (v w : Fin 3 → ℝ) :
    ⁅(show GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) from quaternionCoord.symm v),
      (show GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) from quaternionCoord.symm w)⁆ =
      quaternionCoord.symm (cross v w) := by
  refine injective_inclusionDeriv ?_
  refine (LieGroup.algebraDeriv_lie unitSphereHom contMDiff_unitSphereHom _ _).trans ?_
  exact (congrArg₂ (fun p q : ℍ[ℝ] => p * q - q * p) (inclusionDeriv_quaternionCoord_symm v)
    (inclusionDeriv_quaternionCoord_symm w)).trans
      ((commutator_eq v w).trans (inclusionDeriv_quaternionCoord_symm (cross v w)).symm)

/-- The projection of the unit quaternions to the rotations. -/
abbrev mk : sphere (0 : ℍ[ℝ]) 1 →* RotationGroup := LieGroup.DiscreteQuotient.mk signs

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ mk :=
  LieGroup.DiscreteQuotient.isLocalDiffeomorph_mk (𝓡 3) signs

/-- The derivative of the projection at the identity. -/
def mkDeriv : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) ≃L[ℝ]
    GroupLieAlgebra (𝓡 3) RotationGroup :=
  (isLocalDiffeomorph_mk 1).mfderivToContinuousLinearEquiv (by simp)

/-- The Lie algebra of the rotation group in coordinates. -/
def coord : GroupLieAlgebra (𝓡 3) RotationGroup ≃ₗ[ℝ] Fin 3 → ℝ :=
  mkDeriv.symm.toLinearEquiv.trans quaternionCoord

/-- The basis of the Lie algebra by the rotations of unit speed about the axes. -/
def basis : Basis (Fin 3) ℝ (GroupLieAlgebra (𝓡 3) RotationGroup) := Basis.ofEquivFun coord

/-- The members of the basis. -/
theorem basis_apply (i : Fin 3) : basis i = coord.symm (Pi.single i 1) :=
  congrFun (Basis.coe_ofEquivFun coord) i

instance : LieGroup (𝓡 3) (minSmoothness ℝ 3) RotationGroup :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)

/-- The bracket is the cross product of the coordinates. -/
theorem lie_coord_symm (v w : Fin 3 → ℝ) :
    ⁅(show GroupLieAlgebra (𝓡 3) RotationGroup from coord.symm v),
      (show GroupLieAlgebra (𝓡 3) RotationGroup from coord.symm w)⁆ = coord.symm (cross v w) := by
  have h := GroupLieAlgebra.mfderiv_map_lie mk isLocalDiffeomorph_mk.contMDiff
    (quaternionCoord.symm v) (quaternionCoord.symm w)
  rw [lie_quaternionCoord_symm] at h
  exact h.symm

/-- The relations of `so(3)`. -/
theorem lie_basis : ⁅basis 0, basis 1⁆ = basis 2 ∧ ⁅basis 1, basis 2⁆ = basis 0 ∧
    ⁅basis 2, basis 0⁆ = basis 1 := by
  rw [basis_apply, basis_apply, basis_apply]
  refine ⟨(lie_coord_symm _ _).trans (congrArg coord.symm ?_),
    (lie_coord_symm _ _).trans (congrArg coord.symm ?_),
    (lie_coord_symm _ _).trans (congrArg coord.symm ?_)⟩ <;>
  · funext i
    fin_cases i <;> simp

/-- The complex numbers have the same norm among the quaternions. -/
theorem norm_ofComplex (z : ℂ) : ‖ofComplex z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    ← Complex.normSq_eq_norm_sq, Quaternion.normSq_def', Complex.normSq_apply]
  simp [sq]

/-- The phases `cos θ + i sin θ` among the unit quaternions. -/
def phase (θ : ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨ofComplex (Complex.exp (θ * Complex.I)), by
    rw [mem_sphere_zero_iff_norm, norm_ofComplex, Complex.norm_exp_ofReal_mul_I]⟩

/-- The complex numbers among the quaternions, as a continuous linear map. -/
def complexInclusion : ℂ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap ofComplex.toLinearMap

/-- The phases depend smoothly on the angle. -/
theorem contMDiff_phase : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ phase := by
  refine ContMDiff.codRestrict_sphere (f := fun θ => (phase θ : ℍ[ℝ])) ?_ fun θ => (phase θ).2
  exact (complexInclusion.contDiff.comp ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const))).contMDiff

/-- The phases multiply by adding the angles. -/
theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  refine Subtype.ext ?_
  rw [Metric.unitSphere.coe_mul]
  refine Eq.trans ?_ (map_mul ofComplex _ _)
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  rfl

/-- The phase at zero. -/
theorem phase_zero : phase 0 = 1 := by
  refine Subtype.ext ?_
  show ofComplex (Complex.exp ((0 : ℝ) * Complex.I)) = 1
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, map_one]

/-- The velocity at the identity of a phase that turns at the speed `c` is `c i`. -/
theorem inclusionDeriv_phase (c : ℝ) :
    inclusionDeriv (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => phase (c * t)) 0 (1 : ℝ)) =
      ⟨0, c, 0, 0⟩ := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (((c * t : ℝ) : ℂ) * Complex.I))
      (c * Complex.I) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul c).ofReal_comp).mul_const Complex.I).cexp
    simpa using h
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (unitSphereHom ∘ fun t => phase (c * t)) 0 (1 : ℝ) =
      complexInclusion (c * Complex.I) := by
    rw [mfderiv_eq_fderiv]
    have h3 : HasFDerivAt (unitSphereHom ∘ fun t => phase (c * t)) _ 0 :=
      complexInclusion.hasFDerivAt.comp (0 : ℝ) hd.hasFDerivAt
    rw [h3.fderiv]
    exact congrArg complexInclusion (one_smul ℝ (c * Complex.I : ℂ))
  refine (mfderiv_comp_apply_of_eq (g := unitSphereHom) (0 : ℝ)
    ((contMDiff_unitSphereHom 1).mdifferentiableAt (by simp))
    ((contMDiff_phase.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt (by simp))
      ((congrArg phase (mul_zero c)).trans phase_zero) (1 : ℝ)).symm.trans (h2.trans ?_)
  show ofComplex (c * Complex.I) = _
  ext <;> simp

/-- The loop of the rotations about the first axis, once around. -/
def turnLoop : ChernSimons.FormUnique.Loop (𝓡 3) RotationGroup where
  toFun t := mk (phase (π * t))
  contMDiff := isLocalDiffeomorph_mk.contMDiff.comp
    (contMDiff_phase.comp (contDiff_const.mul contDiff_id).contMDiff)
  map_add s t := by rw [mul_add, phase_add, map_mul]
  map_one := by
    refine (QuotientGroup.eq_one_iff (N := signs) _).2 (Or.inr ?_)
    show ofComplex (Complex.exp (((π * 1 : ℝ) : ℂ) * Complex.I)) = -1
    rw [mul_one, Complex.exp_pi_mul_I, map_neg, map_one]

/-- The loop turns at the speed `2π`. -/
theorem velocity_turnLoop : turnLoop.velocity = (2 * π) • basis 0 := by
  let u : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => phase (π * t)) 0 (1 : ℝ)
  have hu : quaternionCoord u = (2 * π) • Pi.single 0 1 := by
    refine (congrArg halfCoord (inclusionDeriv_phase π)).trans (funext fun i => ?_)
    fin_cases i <;> simp [halfCoord]
  have hv : turnLoop.velocity = mkDeriv u :=
    mfderiv_comp_apply_of_eq (g := mk) (0 : ℝ)
      ((isLocalDiffeomorph_mk.contMDiff 1).mdifferentiableAt (by simp))
      ((contMDiff_phase.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
        (by simp)) ((congrArg phase (mul_zero π)).trans phase_zero) (1 : ℝ)
  refine coord.injective ?_
  rw [hv, map_smul, basis_apply, coord.apply_symm_apply, ← hu]
  exact congrArg quaternionCoord (mkDeriv.symm_apply_apply u)

end RotationGroup
