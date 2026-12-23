/-
Lusztig's algebra `f` as the positive part and as the negative part of the quantum group.
-/
import Canon.Lemmas.Links.QuantumGroup.LusztigGenerators
import Canon.Published.QuantumGroup.PlusMinus
import Canon.QuantumGroup.Triangular

/-!
# Lusztig's algebra `f` and the two parts of the quantum group

The maps `x ↦ x⁺` and `x ↦ x⁻` from Lusztig's algebra `f` of a Cartan datum to the quantum group
over `ℚ(q)` are isomorphisms of `f` with the positive part and with the negative part.

* `plusHom_injective`, `range_plusHom`: the map `x ↦ x⁺` is injective with image `U⁺`.
* `minusHom_injective`, `range_minusHom`: the map `x ↦ x⁻` is injective with image `U⁻`.
* `plusEquiv`, `minusEquiv`: the two isomorphisms.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {v : (RatFunc ℚ)ˣ}
  (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹) (R : LatticeDatum C Λ)

/-- The map `x ↦ x⁺` sends `θ_i` to `E_i`. -/
@[simp]
theorem plusHom_theta (i : I) :
    plusHom hv R (LusztigAlgebraB.theta C i) = Uq.E (RatFunc ℚ) v R i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The map `x ↦ x⁻` sends `θ_i` to `F_i`. -/
@[simp]
theorem minusHom_theta (i : I) :
    minusHom hv R (LusztigAlgebraB.theta C i) = Uq.F (RatFunc ℚ) v R i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The map `x ↦ x⁺` is injective. -/
theorem plusHom_injective : Function.Injective (plusHom hv R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((lift_E_eq_zero_iff hv R a).mp hx)

/-- The map `x ↦ x⁻` is injective. -/
theorem minusHom_injective : Function.Injective (minusHom hv R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((lift_F_eq_zero_iff hv R a).mp hx)

/-- The image of `x ↦ x⁺` is the positive part of the quantum group. -/
theorem range_plusHom : (plusHom hv R).range = Uq.posPart (RatFunc ℚ) v R := by
  rw [← Algebra.map_top, ← adjoin_range_theta, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg _ (congrArg Set.range (funext (plusHom_theta hv R)))

/-- The image of `x ↦ x⁻` is the negative part of the quantum group. -/
theorem range_minusHom : (minusHom hv R).range = Uq.negPart (RatFunc ℚ) v R := by
  rw [← Algebra.map_top, ← adjoin_range_theta, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg _ (congrArg Set.range (funext (minusHom_theta hv R)))

/-- The isomorphism `x ↦ x⁺` of Lusztig's algebra `f` with the positive part of the quantum
group. -/
noncomputable def plusEquiv : LusztigAlgebraB C ≃ₐ[RatFunc ℚ] Uq.posPart (RatFunc ℚ) v R :=
  (AlgEquiv.ofInjective _ (plusHom_injective hv R)).trans
    (Subalgebra.equivOfEq _ _ (range_plusHom hv R))

/-- The isomorphism `x ↦ x⁻` of Lusztig's algebra `f` with the negative part of the quantum
group. -/
noncomputable def minusEquiv : LusztigAlgebraB C ≃ₐ[RatFunc ℚ] Uq.negPart (RatFunc ℚ) v R :=
  (AlgEquiv.ofInjective _ (minusHom_injective hv R)).trans
    (Subalgebra.equivOfEq _ _ (range_minusHom hv R))

@[simp]
theorem coe_plusEquiv (x : LusztigAlgebraB C) : (plusEquiv hv R x : Uq (RatFunc ℚ) v R) =
    plusHom hv R x :=
  rfl

@[simp]
theorem coe_minusEquiv (x : LusztigAlgebraB C) : (minusEquiv hv R x : Uq (RatFunc ℚ) v R) =
    minusHom hv R x :=
  rfl

end Published.QuantumGroup
