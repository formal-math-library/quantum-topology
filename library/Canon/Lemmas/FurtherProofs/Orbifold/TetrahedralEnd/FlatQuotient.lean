/-
The quotient of the quaternions by the even sign changes, with its flat bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Polar

/-!
# The flat cone at a tetrahedral point

The even sign changes of the four coordinates are isometries of the flat metric of the quaternions.
They act on the trivial bundle of quaternions by conjugations, so there is a flat bundle over the
quotient.

## Main definitions

* `FurtherProofs.Orbifold.TetrahedralEnd.linearAction`: the sign changes.
* `FurtherProofs.Orbifold.TetrahedralEnd.flatBundle`: the bundle.

## Main results

* `FurtherProofs.Orbifold.TetrahedralEnd.isFiniteQuotient_orbits`: the quotient.
* `FurtherProofs.Orbifold.TetrahedralEnd.isFiniteQuotient_sphere_orbits`: its link.
* `FurtherProofs.Orbifold.TetrahedralEnd.isIsometry_signs`: they are isometries.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open StatementNotions.Berger (S3)

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

open IsFiniteQuotient

/-- Three signs act on the quaternions. -/
@[implicit_reducible]
def linearAction : MulAction (ℤˣ × ℤˣ × ℤˣ) ℍ[ℝ] where
  smul g := signs g
  one_smul q := (signs_apply 1 q).trans (by simp [signTurn_one])
  mul_smul g k q := (signs_signs g k q).symm

attribute [local instance] linearAction

theorem smul_eq_signs (g : ℤˣ × ℤˣ × ℤˣ) (q : ℍ[ℝ]) : g • q = signs g q := rfl

/-- Sign changes of the quaternions which change nothing are trivial. -/
private theorem eq_one_of_signs {g : ℤˣ × ℤˣ × ℤˣ} (h : ∀ q, signs g q = q) : g = 1 := by
  have h1 {a : ℤˣ} (h : ((a : ℤ) : ℝ) = 1) : a = 1 := Units.ext (Int.cast_eq_one.1 h)
  have h2 (q : ℍ[ℝ]) : ((g.1 : ℤ) : ℝ) • signTurn g.2.1 g.2.2 q = q :=
    (signs_apply g q).symm.trans (h q)
  have h3 := h1 ((mul_one _).symm.trans (congrArg QuaternionAlgebra.re (h2 ⟨1, 0, 0, 0⟩)))
  simp only [h3, Units.val_one, Int.cast_one, one_smul] at h2
  exact Prod.ext h3 (Prod.ext
    (h1 ((mul_one _).symm.trans (congrArg QuaternionAlgebra.imJ (h2 ⟨0, 0, 1, 0⟩))))
    (h1 ((mul_one _).symm.trans (congrArg QuaternionAlgebra.imI (h2 ⟨0, 1, 0, 0⟩)))))

/-- **The quotient of the quaternions** by the even sign changes. -/
theorem isFiniteQuotient_orbits : IsFiniteQuotient 𝓘(ℝ, ℍ[ℝ]) (ℤˣ × ℤˣ × ℤˣ)
    (Quotient.mk (MulAction.orbitRel (ℤˣ × ℤˣ × ℤˣ) ℍ[ℝ])) := by
  have hs (g : ℤˣ × ℤˣ × ℤˣ) : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞ (g • · : ℍ[ℝ] → ℍ[ℝ]) :=
    (signs g).toContinuousLinearEquiv.contDiff.contMDiff
  have : ContinuousConstSMul (ℤˣ × ℤˣ × ℤˣ) ℍ[ℝ] := ⟨fun g => (hs g).continuous⟩
  refine ⟨hs, continuous_quot_mk, isOpenMap_quotient_mk'_mul, Quotient.mk_surjective,
    Quotient.eq.trans MulAction.mem_orbit_symm, fun {_ _ g} c hg => ?_⟩
  let K : Submodule ℝ ℍ[ℝ] :=
    LinearMap.ker ((signs g).toLinearEquiv.toLinearMap - LinearMap.id)
  refine measure_mono_null (t := (K : Set ℍ[ℝ])) (fun z hz => ?_)
    (Measure.addHaar_submodule _ K fun h => hg (eq_one_of_signs fun q => ?_))
  · exact sub_eq_zero.2 (show signs g z = z from hz.2)
  · exact sub_eq_zero.1 (h ▸ Submodule.mem_top : q ∈ K)

section Sphere

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action

/-- **The link of the flat cone** is the quotient of the unit quaternions. -/
theorem isFiniteQuotient_sphere_orbits : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ)
    (Quotient.mk (MulAction.orbitRel (ℤˣ × ℤˣ × ℤˣ) S3)) := by
  have hs (g : ℤˣ × ℤˣ × ℤˣ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : S3 → S3) :=
    (contMDiff_sphereEquiv (signs g)).of_le (by simp)
  have : ContinuousConstSMul (ℤˣ × ℤˣ × ℤˣ) S3 := ⟨fun g => (hs g).continuous⟩
  refine ⟨hs, continuous_quot_mk, isOpenMap_quotient_mk'_mul, Quotient.mk_surjective,
    Quotient.eq.trans MulAction.mem_orbit_symm, fun {_ _ g} c hg => ?_⟩
  let _ := sphereAction (⊤ : Subgroup (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
  exact (isFiniteQuotient_sphere (n := 3) ⊤).null_fixed (g := ⟨signs g, trivial⟩) c fun h =>
    hg (eq_one_of_signs fun q => congrArg (fun e => e.1 q) h)

end Sphere

variable {Y : Type*} [TopologicalSpace Y] {π : ℍ[ℝ] → Y}
  (h₀ : IsFiniteQuotient 𝓘(ℝ, ℍ[ℝ]) (ℤˣ × ℤˣ × ℤˣ) π)

/-- **The even sign changes are isometries** of the flat metric. -/
theorem isIsometry_signs (g : ℤˣ × ℤˣ × ℤˣ) : flatFrame.IsIsometry flatFrame (h₀.move g) where
  contMDiffOn := (h₀.contMDiff_smul g).contMDiffOn
  contMDiffOn_symm := (h₀.contMDiff_smul g⁻¹).contMDiffOn
  exists_turn x _ := by
    let R : ℤˣ × ℤˣ × ℤˣ → Matrix (Fin 4) (Fin 4) ℤ := fun g =>
      .diagonal ![(g.1 : ℤ), g.1 * g.2.2, g.1 * g.2.1, g.1 * (g.2.1 * g.2.2)]
    have h1 (g : ℤˣ × ℤˣ × ℤˣ) : R g * (R g).transpose = 1 ∧ (R g).det = 1 := by
      revert g
      decide
    let φ := (Int.castRingHom ℝ).mapMatrix (m := Fin 4)
    refine ⟨φ (R g), Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩, fun i => ?_⟩
    · exact (map_mul φ _ _).symm.trans ((congrArg φ (h1 g).1).trans (map_one φ))
    · exact (RingHom.map_det _ _).symm.trans (by rw [(h1 g).2, map_one])
    · have h2 : mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (h₀.move g) x (axis i) = signs g (axis i) := by
        rw [mfderiv_eq_fderiv]
        exact congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (axis i))
          ((signs g).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x)).fderiv
      refine h2.trans (Eq.trans ?_ (sum_smul_axis _).symm)
      rw [signs_apply]
      refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
        simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
          Quaternion.imK_smul] <;> fin_cases i <;> simp [axis, φ, R, signTurn_apply]

/-- The signs act on the trivial bundle by conjugations. -/
theorem isAction_flat : IsAction (isIsometry_signs h₀)
    (InstantonKnot.QuaternionBundle.trivial flatFrame).toMetricBundle
      fun g _ => signTurn g.2.1 g.2.2 :=
  isAction_trivial _ fun _ _ v => (signTurn_signTurn _ _ _ _ v).symm

variable [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]]

/-- **The flat bundle** over the cone. -/
def flatBundle : letI := h₀.orbifoldSpace; QuaternionBundle (metricFrame (isIsometry_signs h₀)) :=
  quaternionBundle (isAction_flat h₀) fun g _ => signTurn_map_mul g.2.1 g.2.2

end FurtherProofs.Orbifold.TetrahedralEnd
