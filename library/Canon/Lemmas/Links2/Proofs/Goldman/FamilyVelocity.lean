import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.Gauge.SeifertRigid.Representation
import Canon.Lemmas.Manifold.Parallelizable
import Canon.Lemmas.SU2Rep.LocusMap

/-!
# Velocities of families of representations in `SU(2)`

For a family of representations in `SU(2)` with differentiable matrix entries the proofs use the
velocity `SU2Rep.familyVelocity`, a function to complex matrices. The official velocity
`Goldman.velocity` belongs to a curve of representations in a Lie group and has values in the Lie
algebra. The velocity of the proofs in the direction `v` is the official velocity of the curve with
the parameters `y + t v`, read as a matrix: for every smooth homomorphism of a Lie group to `SU(2)`,
and for all families when `SU(2)` is given as the Lie group of the unit quaternions.
-/

noncomputable section

open Matrix Metric
open scoped Manifold ContDiff Quaternion

namespace Published2.Links.FamilyVelocity

variable {Γ : Type*} [Group Γ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section LieGroup

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- **The two velocities agree along a smooth homomorphism** `φ` of a Lie group to `SU(2)`: for a
family of representations in the Lie group that is differentiable at `y`, the differential of `φ` at
the identity carries the official velocity of the curve `t ↦ σ (y + t v)` to the velocity of the
proofs in the direction `v`. -/
theorem familyVelocity_comp_apply {φ : G →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ p q, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g => (φ g).1 p q) {σ : E → Γ →* G} {y : E} {δ : Γ}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) I (fun z => σ z δ) y) (v : E) (p q : Fin 2) :
    SU2Rep.familyVelocity (fun z => φ.comp (σ z)) y v δ p q =
      mfderiv I 𝓘(ℝ, ℂ) (fun g => (φ g).1 p q) 1
        (Goldman.velocity I (fun t : ℝ => σ (y + t • v)) δ) := by
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hentry : ∀ k, HasDerivAt (fun t : ℝ => (φ (σ (y + t • v) δ)).1 p k)
      (fderiv ℝ (fun z => (φ (σ z δ)).1 p k) y v) 0 := fun k => by
    have hd : DifferentiableAt ℝ (fun z => (φ (σ z δ)).1 p k) y :=
      (((hφ p k).mdifferentiable (by simp) _).comp y hσ).differentiableAt
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => σ (y + t • v) δ) 0 := by
    refine MDifferentiableAt.comp (g := fun z => σ z δ) 0 ?_
      hline.differentiableAt.mdifferentiableAt
    simpa using hσ
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) I
      (fun t : ℝ => σ (y + t • v) δ * (σ (y + (0 : ℝ) • v) δ)⁻¹) 0 :=
    (((contMDiff_mul_right (I := I) (n := ∞)).mdifferentiable (by simp)) _).comp 0 hc
  have h1 : (fun t : ℝ => σ (y + t • v) δ * (σ (y + (0 : ℝ) • v) δ)⁻¹) 0 = 1 := mul_inv_cancel _
  have hcomp := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (y := (1 : G))
    ((hφ p q).mdifferentiable (by simp) 1) hm h1 (1 : ℝ)
  refine Eq.trans ?_ hcomp
  rw [mfderiv_eq_fderiv]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hentry k).mul_const ((φ (σ y δ))⁻¹.1 k q)
  refine Eq.trans ?_ (hsum.congr_of_eventuallyEq (.of_forall fun t => ?_)).deriv.symm
  · rfl
  · show (φ (σ (y + t • v) δ * (σ (y + (0 : ℝ) • v) δ)⁻¹)).1 p q = _
    rw [zero_smul, add_zero, map_mul, map_inv]
    rfl

end LieGroup

section UnitQuaternions

attribute [local instance] Manifold.finrank_real_quaternion_fact

/-- The unit quaternions are a smooth Lie group. -/
theorem lieGroup_unitQuaternions : LieGroup (𝓡 3) ∞ (sphere (0 : ℍ[ℝ]) 1) :=
  Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)

attribute [local instance] lieGroup_unitQuaternions

/-- A map to the unit quaternions that is differentiable as a map to the quaternions is
differentiable. -/
theorem mdifferentiableAt_of_coe {f : E → sphere (0 : ℍ[ℝ]) 1} {y : E}
    (hf : DifferentiableAt ℝ (fun z => (f z : ℍ[ℝ])) y) : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f y := by
  rw [mdifferentiableAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
  let U : (ℝ ∙ ((-f y : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere (-f y))).repr
  have hs : DifferentiableAt ℝ (stereoToFun ((-f y : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]))
      (f y : ℍ[ℝ]) := by
    refine ((contDiffOn_stereoToFun (n := 1)).contDiffAt (IsOpen.mem_nhds ?_ ?_)).differentiableAt
      one_ne_zero
    · exact isOpen_ne_fun (innerSL ℝ _).continuous continuous_const
    · show (inner ℝ (-(f y : ℍ[ℝ])) (f y : ℍ[ℝ]) : ℝ) ≠ 1
      rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
  exact (U.differentiable.differentiableAt.comp y (DifferentiableAt.comp y hs hf)).mdifferentiableAt

/-- A representation in `SU(2)` as a representation in the Lie group of the unit quaternions. -/
def toUnitQuaternions (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Γ →* sphere (0 : ℍ[ℝ]) 1 :=
  Gauge.sphereMulEquivSpecialUnitaryGroup.symm.toMonoidHom.comp ρ

/-- An entry of the matrix of a quaternion, as a continuous linear form. -/
def entry (p q : Fin 2) : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ p q ∘ₗ Quaternion.toMatrix.toLinearMap)

/-- **The two velocities agree for every family of representations in `SU(2)`** with differentiable
matrix entries: the velocity of the proofs in the direction `v` is the matrix of the official
velocity of the curve `t ↦ σ (y + t v)`, where `SU(2)` is the Lie group of the unit quaternions and
its Lie algebra lies in the quaternions. -/
theorem familyVelocity_eq {σ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ} {y : E} {δ : Γ}
    (hσ : ∀ p q, DifferentiableAt ℝ (fun z => (σ z δ).1 p q) y) (v : E) :
    SU2Rep.familyVelocity σ y v δ =
      Quaternion.toMatrix (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) 1
        (Goldman.velocity (𝓡 3) (fun t : ℝ => toUnitQuaternions (σ (y + t • v))) δ)) := by
  let φ : sphere (0 : ℍ[ℝ]) 1 →* specialUnitaryGroup (Fin 2) ℂ :=
    Gauge.sphereMulEquivSpecialUnitaryGroup.toMonoidHom
  have hback : ∀ g : specialUnitaryGroup (Fin 2) ℂ,
      Quaternion.toMatrix (Gauge.sphereMulEquivSpecialUnitaryGroup.symm g : ℍ[ℝ]) = g.1 := fun g =>
    congrArg Subtype.val (Gauge.sphereMulEquivSpecialUnitaryGroup.apply_symm_apply g)
  have hcoe : MDifferentiable (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero
  have hφ : ∀ p q, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun g => (φ g).1 p q := fun p q =>
    (entry p q).contMDiff.comp contMDiff_coe_sphere
  have hσ' : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) (fun z => toUnitQuaternions (σ z) δ) y := by
    let L : ℂ × ℂ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
      { toFun := fun a => ⟨a.1.re, a.1.im, a.2.re, a.2.im⟩
        map_add' := fun _ _ => by ext <;> simp <;> rfl
        map_smul' := fun _ _ => by ext <;> simp <;> rfl }
    have hL : ∀ g : specialUnitaryGroup (Fin 2) ℂ, L (g.1 0 0, g.1 0 1) =
        (Gauge.sphereMulEquivSpecialUnitaryGroup.symm g : ℍ[ℝ]) := fun g => by
      rw [← hback g]
      exact Quaternion.ofMatrixCLM_toMatrix _
    refine mdifferentiableAt_of_coe ?_
    have h := L.differentiableAt.comp y ((hσ 0 0).prodMk (hσ 0 1))
    exact h.congr_of_eventuallyEq (.of_forall fun z => (hL (σ z δ)).symm)
  ext p q
  refine Eq.trans ?_ ((familyVelocity_comp_apply hφ hσ' v p q).trans ?_)
  · refine congrArg (fun τ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ =>
      SU2Rep.familyVelocity τ y v δ p q) (funext fun z => MonoidHom.ext fun γ => ?_)
    exact (Gauge.sphereMulEquivSpecialUnitaryGroup.apply_symm_apply (σ z γ)).symm
  · exact (mfderiv_comp_apply 1 (entry p q).mdifferentiableAt (hcoe 1) _).trans
      (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℂ => L _) (entry p q).mfderiv_eq)

end UnitQuaternions

end Published2.Links.FamilyVelocity

end
