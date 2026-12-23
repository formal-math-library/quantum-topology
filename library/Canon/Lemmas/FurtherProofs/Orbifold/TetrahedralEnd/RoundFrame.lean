/-
The round metric of the unit quaternions, and three signs which act on them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Sphere
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionFrame

/-!
# The unit quaternions and their even sign changes

The right-invariant frame of the unit quaternions is orthonormal for the round metric.  The even
sign changes of the four coordinates are the isometries `x ↦ ± p x p⁻¹` for `p = 1, i, j, k`.  The
quotient is the link of a tetrahedral point of a foam.

## Main definitions

* `FurtherProofs.Orbifold.TetrahedralEnd.roundFrame`: the round metric.
* `FurtherProofs.Orbifold.TetrahedralEnd.action`: the even sign changes.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.isIsometry_move`: they are isometries.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Manifold
open StatementNotions.Berger

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- The right-invariant fields are a frame. -/
theorem isLocalFrameOn_rightFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i (x : S3) => rightFrame x (EuclideanSpace.single i 1)) univ := by
  let b (x : S3) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (rightFrame x)
  have h (x : S3) : (fun i => rightFrame x (EuclideanSpace.single i 1)) = b x :=
    funext fun i => by simp [b]
  exact {
    linearIndependent := fun {x} _ => h x ▸ (b x).linearIndependent
    generating := fun {x} _ => h x ▸ (b x).span_eq.ge
    contMDiffOn := fun i => (contMDiff_rightFrame _).contMDiffOn }

/-- **The round metric** of the unit quaternions. -/
def roundFrame : InstantonKnot.MetricFrame (𝓡 3) S3 3 := .ofFrame isLocalFrameOn_rightFrame

/-- Even sign changes of the four coordinates of a quaternion: the first sign changes all of them,
and the others act by the conjugations by `i`, `j` and `k`. -/
def signs (g : ℤˣ × ℤˣ × ℤˣ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (signTurn g.2.1 g.2.2).trans (if g.1 = 1 then .refl ℝ ℍ[ℝ] else .neg ℝ)

theorem signs_apply (g : ℤˣ × ℤˣ × ℤˣ) (q : ℍ[ℝ]) :
    signs g q = ((g.1 : ℤ) : ℝ) • signTurn g.2.1 g.2.2 q := by
  obtain ⟨a, b⟩ := g
  obtain rfl | rfl := Int.units_eq_one_or a <;> simp [signs]

theorem signs_signs (g k : ℤˣ × ℤˣ × ℤˣ) (q : ℍ[ℝ]) : signs g (signs k q) = signs (g * k) q := by
  simp [signs_apply, signTurn_signTurn, smul_smul, mul_comm]

/-- Three signs act on the unit quaternions. -/
@[implicit_reducible]
def action : MulAction (ℤˣ × ℤˣ × ℤˣ) S3 where
  smul g := sphereEquiv (signs g)
  one_smul x := Subtype.ext ((signs_apply _ _).trans (by simp [signTurn_one]))
  mul_smul g k x := Subtype.ext (signs_signs g k x).symm

attribute [local instance] action

theorem coe_smul (g : ℤˣ × ℤˣ × ℤˣ) (x : S3) : ((g • x : S3) : ℍ[ℝ]) = signs g x := rfl

variable {X : Type*} [TopologicalSpace X] {p : S3 → X}

/-- The even sign changes turn the right-invariant frame. -/
theorem mfderiv_smul_rightFrame (g : ℤˣ × ℤˣ × ℤˣ) (x : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (g • · : S3 → S3) x (rightFrame x a) =
      rightFrame (g • x) (imagCoord (signTurn g.2.1 g.2.2 (imag a))) :=
  ext_deriv <| (deriv_mfderiv ((contMDiff_sphereEquiv (n := 3) (signs g)).mdifferentiable (by simp)
    x) (signs g).toContinuousLinearEquiv.toContinuousLinearMap (fun _ => rfl) _).trans <| by
      rw [deriv_rightFrame, deriv_rightFrame, imag_imagCoord rfl, coe_smul]
      change signs g _ = _
      rw [signs_apply, signs_apply, signTurn_map_mul, mul_smul_comm]

/-- **The even sign changes are isometries.** -/
theorem isIsometry_move (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p) (g : ℤˣ × ℤˣ × ℤˣ) :
    roundFrame.IsIsometry roundFrame (h.move g) where
  contMDiffOn := (h.contMDiff_smul g).contMDiffOn
  contMDiffOn_symm := (h.contMDiff_smul g⁻¹).contMDiffOn
  exists_turn x _ := by
    let R : ℤˣ × ℤˣ → Matrix (Fin 3) (Fin 3) ℤ := fun g =>
      .diagonal ![(g.2 : ℤ), (g.1 : ℤ), (g.1 : ℤ) * (g.2 : ℤ)]
    have h1 (g : ℤˣ × ℤˣ) : R g * (R g).transpose = 1 ∧ (R g).det = 1 := by
      revert g
      decide
    let φ := (Int.castRingHom ℝ).mapMatrix (m := Fin 3)
    refine ⟨φ (R g.2), Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩,
      fun i => (mfderiv_smul_rightFrame _ x _).trans ?_⟩
    · exact (map_mul φ _ _).symm.trans ((congrArg φ (h1 g.2).1).trans (map_one φ))
    · exact (RingHom.map_det _ _).symm.trans (by rw [(h1 g.2).2, map_one])
    · show _ = ∑ l, _ • rightFrame (g • x) (EuclideanSpace.single l 1)
      simp only [← map_smul, ← map_sum]
      refine congrArg (rightFrame (g • x)) (PiLp.ext fun l => ?_)
      fin_cases i <;> fin_cases l <;>
        simp [φ, R, imagCoord, signTurn_apply, Fin.sum_univ_three]

end FurtherProofs.Orbifold.TetrahedralEnd
