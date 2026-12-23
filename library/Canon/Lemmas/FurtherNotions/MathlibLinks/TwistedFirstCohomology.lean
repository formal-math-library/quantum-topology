import Canon.SU2Rep.TangentSpace
import Canon.Lemmas.SU2Rep.Invariants

/-!
# The twisted first cohomology space and Mathlib's group cohomology

For `ρ : Γ →* SU(2)` the space `SU2Rep.FirstCohomology ρ` is Mathlib's first group cohomology of
`Γ` with coefficients in the representation `SU2Rep.adRep ρ` on `su(2)`; the class of a crossed
homomorphism goes to the class of the same function: `FurtherNotions.exists_firstCohomology_equiv_H1`.
-/

namespace FurtherNotions

open SU2Rep Matrix

variable {Γ : Type} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- Agreement with Mathlib. The space `H¹(Γ; su(2)_{Ad ρ})` is the first group cohomology of the
representation of `Γ` on `su(2)` through `ρ`, by an isomorphism that carries the class of a crossed
homomorphism `u` to the class of the 1-cocycle with the same values. -/
theorem exists_firstCohomology_equiv_H1 :
    ∃ e : FirstCohomology ρ ≃ₗ[ℝ] groupCohomology.H1 (Rep.of (adRep ρ)),
      ∀ (u : cocycles ρ) (f : groupCohomology.cocycles₁ (Rep.of (adRep ρ))),
        (∀ g : Γ, (f g : su2).1 = u.1 g) →
          e (Submodule.Quotient.mk u) = groupCohomology.H1π (Rep.of (adRep ρ)) f := by
  let A := Rep.of (adRep ρ)
  let i : groupCohomology.cocycles₁ A ≃ₗ[ℝ] cocycles ρ :=
    (Submodule.equivMapOfInjective (inclFun Γ) (inclFun_injective Γ) _).trans
      (LinearEquiv.ofEq _ _ (map_cocycles₁ ρ))
  have hi (f : groupCohomology.cocycles₁ A) (g : Γ) : (i f).1 g = (f g : su2).1 := rfl
  have hker : LinearMap.ker ((groupCohomology.H1π A).hom ∘ₗ i.symm.toLinearMap) =
      (coboundaries ρ).submoduleOf (cocycles ρ) := by
    ext u
    obtain ⟨f, rfl⟩ := i.surjective u
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, i.symm_apply_apply,
      groupCohomology.H1π_eq_zero_iff, ← map_coboundaries₁]
    exact ((inclFun_injective Γ).mem_set_image (s := groupCohomology.coboundaries₁ A)).symm
  have hπ : Function.Surjective (groupCohomology.H1π A).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hsurj : Function.Surjective ((groupCohomology.H1π A).hom ∘ₗ i.symm.toLinearMap) :=
    hπ.comp i.symm.surjective
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj), fun u f hf => ?_⟩
  obtain rfl : i f = u := Subtype.ext (funext fun g => (hi f g).trans (hf g))
  exact congrArg (groupCohomology.H1π A).hom (i.symm_apply_apply f)

end FurtherNotions
