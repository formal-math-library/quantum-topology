/-
The congruence subgroup of the Picard group, as a group of isometries, lifts to `SL(2, ℂ)`.
-/
import Canon.Lemmas.Hyperbolic.PicardCuspBasis

/-!
# The lift to `SL(2, ℂ)` of a congruence subgroup of the Picard group

The congruence subgroup `Gamma` of level `2 + i` of the Picard group does not contain `-1`, so it
maps isomorphically onto the group `isomGamma` of isometries of hyperbolic 3-space. Hence the
inclusion of `isomGamma` into the isometry group lifts to `SL(2, ℂ)`.

* `Hyperbolic.Picard.exists_lift_isomGamma`: a homomorphism from `isomGamma` to `SL(2, ℂ)` that
  lifts the inclusion and sends the meridians of the six cusps to matrices of trace `2`.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic.Picard

/-- The map from the congruence subgroup to its group of isometries is injective. -/
theorem subgroupMap_Gamma_injective :
    Function.Injective ((moebius.comp toSL).subgroupMap Gamma) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have h1 : moebius (toSL g) = 1 := congrArg Subtype.val hg
  have h2 : toSL (g : SpecialLinearGroup (Fin 2) GaussianInt) • UpperHalfSpace.basePoint =
      UpperHalfSpace.basePoint :=
    congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f UpperHalfSpace.basePoint) h1
  exact Subtype.ext (eq_one_of_mem_Gamma_of_smul_eq_self g.2 UpperHalfSpace.basePoint h2)

/-- The trace of the meridian of a cusp, as a complex matrix, is `2`. -/
theorem trace_toSL_cuspMeridian (i : Fin 6) :
    (toSL (cuspMeridian i) : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
  rw [cuspMeridian, map_mul, map_mul, map_inv, SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_left,
    Matrix.trace_fin_two, toSL_apply, toSL_apply]
  simp [transl]
  norm_num

/-- **The inclusion of the congruence group lifts to `SL(2, ℂ)`.** There is a homomorphism from
the group `isomGamma` of isometries to `SL(2, ℂ)` that sends each isometry to a matrix of which
it is the Möbius transformation, and the meridians of the six cusps to matrices of trace `2`. -/
theorem exists_lift_isomGamma :
    ∃ ρ : isomGamma →* SpecialLinearGroup (Fin 2) ℂ,
      (∀ γ : isomGamma, moebius (ρ γ) = γ) ∧
        ∀ i, (ρ (isomMeridian i) : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
  set e : Gamma ≃* isomGamma := MulEquiv.ofBijective ((moebius.comp toSL).subgroupMap Gamma)
    ⟨subgroupMap_Gamma_injective, MonoidHom.subgroupMap_surjective _ _⟩ with he
  refine ⟨(toSL.comp Gamma.subtype).comp e.symm.toMonoidHom, fun γ => ?_, fun i => ?_⟩
  · have h := congrArg Subtype.val (e.apply_symm_apply γ)
    exact h
  · have h : e.symm (isomMeridian i) = ⟨cuspMeridian i, cuspMeridian_mem i⟩ :=
      e.symm_apply_eq.2 rfl
    show (toSL (e.symm (isomMeridian i) : SpecialLinearGroup (Fin 2) GaussianInt) :
      Matrix (Fin 2) (Fin 2) ℂ).trace = 2
    rw [h]
    exact trace_toSL_cuspMeridian i

end Hyperbolic.Picard
