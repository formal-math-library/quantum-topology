/-
A faithful homomorphism of the group of the torus with one puncture with a hyperbolic puncture.
-/
import Canon.Lemmas.Hyperbolic.DiscreteRealImage
import Canon.Lemmas.FurtherNotions.TorusGroup
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# A faithful homomorphism with a hyperbolic puncture

The group of the torus with one puncture is free on two generators whose commutator fixes a cusp.
The homomorphism to `PSL(2, ℂ)` that sends them to the shears with rows `(1, 2)`, `(0, 1)` and
`(1, 0)`, `(2, 1)` is injective, and its image is real and discrete, but the commutator goes to a
matrix of trace `18`, which is hyperbolic.  The quotient of the hyperbolic plane by the image is a
sphere with three punctures, which has the same fundamental group with other loops round the
punctures.

## Main results

* `FurtherNotions.TorusGroup.shearHom`, `FurtherNotions.TorusGroup.shearHom_injective`
* `FurtherNotions.TorusGroup.not_isParabolic_shearHom`: the puncture is not parabolic.
* `FurtherNotions.TorusGroup.exists_injective_not_isParabolic`
-/

open FareySet FareySet.Modular Matrix
open scoped MatrixGroups commutatorElement

namespace FurtherNotions.TorusGroup

/-- The two shears. -/
def shearPair : Fin 2 → SL(2, ℤ) :=
  ![mk 1 2 0 1 (by norm_num), mk 1 0 2 1 (by norm_num)]

/-- The two shears are free generators. -/
theorem injective_lift_shearPair : Function.Injective (FreeGroup.lift shearPair) := by
  refine injective_lift_pair
    (X := ![{v | 0 < v.2 ∧ v.2 ≤ v.1 ∨ v.2 < 0 ∧ v.1 ≤ v.2},
      {v | 0 < v.2 ∧ 0 ≤ v.1 ∧ v.1 < v.2 ∨ v.2 < 0 ∧ v.1 ≤ 0 ∧ v.2 < v.1}])
    (Y := ![{v | v.2 = 0 ∨ 0 < v.2 ∧ v.1 + v.2 < 0 ∨ v.2 < 0 ∧ 0 < v.1 + v.2},
      {v | 0 < v.2 ∧ v.1 < 0 ∧ 0 ≤ v.1 + v.2 ∨ v.2 < 0 ∧ 0 < v.1 ∧ v.1 + v.2 ≤ 0}]) ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨(1, 1), by simp, by simp⟩
    · exact ⟨(0, 1), by simp, by simp⟩
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp at hv hv'
    omega
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp at hv hv'
    omega
  · intro i j
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    fin_cases i <;> fin_cases j <;> simp at hv hv' <;> omega
  · rintro i ⟨m, n⟩ hv0 hv
    have h0 : ¬ (m = 0 ∧ n = 0) := fun h => hv0 (Prod.ext h.1 h.2)
    fin_cases i <;> simp [shearPair, act] at hv ⊢ <;> omega

/-- An injective homomorphism of a free group to `SL(2, ℤ)` is injective to `PSL(2, ℂ)`. -/
theorem injective_class {X : Type*} {θ : FreeGroup X →* SL(2, ℤ)} (hθ : Function.Injective θ) :
    Function.Injective (((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
      (SpecialLinearGroup.map (Int.castRingHom ℂ))).comp θ) := by
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  obtain ⟨r, hr, hM⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
    ((QuotientGroup.eq_one_iff _).1 hw)
  refine (pow_eq_one_iff_left two_ne_zero).1 (hθ ?_)
  refine Matrix.SpecialLinearGroup.map_intCast_injective (R := ℂ) (Subtype.ext ?_)
  show (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (θ (w ^ 2)) : SL(2, ℂ)).1 =
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (θ 1) : SL(2, ℂ)).1
  rw [map_pow, map_pow, map_one, map_one, Matrix.SpecialLinearGroup.coe_pow, ← hM, ← map_pow,
    show r ^ 2 = 1 by simpa using hr, map_one, Matrix.SpecialLinearGroup.coe_one]

/-- The homomorphism of the group of the torus with one puncture that sends its generators to the
classes of the shears. -/
noncomputable def shearHom : torusGroup →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  (((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
    (SpecialLinearGroup.map (Int.castRingHom ℂ))).comp (FreeGroup.lift shearPair)).comp
      freeGroupEquiv.symm.toMonoidHom

/-- The homomorphism is injective. -/
theorem shearHom_injective : Function.Injective shearHom :=
  (injective_class injective_lift_shearPair).comp freeGroupEquiv.symm.injective

/-- The image is discrete. -/
theorem discreteTopology_shearHom : DiscreteTopology shearHom.range :=
  Hyperbolic.discreteTopology_range_of_int fun g =>
    ⟨FreeGroup.lift shearPair (freeGroupEquiv.symm g), rfl⟩

/-- The image is real. -/
theorem exists_map_eq_shearHom (g : torusGroup) : ∃ M : SL(2, ℝ),
    (SpecialLinearGroup.map (algebraMap ℝ ℂ) M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      shearHom g :=
  ⟨SpecialLinearGroup.map (Int.castRingHom ℝ) (FreeGroup.lift shearPair (freeGroupEquiv.symm g)),
    congrArg QuotientGroup.mk (Subtype.ext (Matrix.ext fun i j => by simp))⟩

/-- **The puncture is not parabolic**: the commutator of the generators fixes the cusp `∞` and is
sent to a hyperbolic matrix. -/
theorem not_isParabolic_shearHom {M : SL(2, ℂ)}
    (hM : (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      shearHom ⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆) :
    ¬ (SpecialLinearGroup.toGL M).IsParabolic := by
  have h1 : FreeGroup.lift shearPair (freeGroupEquiv.symm
      ⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆) =
      mk 21 (-8) 8 (-3) (by norm_num) := by
    rw [map_commutatorElement, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
      map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    decide
  have h2 : (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = (Matrix.SpecialLinearGroup.map
      (Int.castRingHom ℂ) (mk 21 (-8) 8 (-3) (by norm_num)) : SL(2, ℂ)) := by
    rw [hM, ← h1]
    rfl
  intro h
  have h3 : M.1.discr = 0 := h.2
  rw [Matrix.discr_fin_two, M.2, Matrix.trace_fin_two] at h3
  rcases (Hyperbolic.Pleated.coe_eq_coe_iff _ _).1 h2.symm with rfl | rfl <;>
  · simp at h3
    norm_num at h3

/-- **An injective homomorphism need not keep the puncture parabolic.** -/
theorem exists_injective_not_isParabolic :
    ∃ r : torusGroup →* ProjectiveSpecialLinearGroup (Fin 2) ℂ, Function.Injective r ∧
      ∃ (c : Cusp) (g : torusGroup), g • c = c ∧ g ≠ 1 ∧ ∃ M : SL(2, ℂ),
        (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g ∧
          ¬ (SpecialLinearGroup.toGL M).IsParabolic := by
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective
    (shearHom ⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆)
  refine ⟨shearHom, shearHom_injective, infty, _, commutator_smul_infty, fun h => ?_, M, hM,
    not_isParabolic_shearHom hM⟩
  exact absurd (coe_commutator.symm.trans (congrArg Subtype.val h)) (by decide)

end FurtherNotions.TorusGroup
