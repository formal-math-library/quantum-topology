import Canon.Published.QuantumGroup.SmallQuotient
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

/-!
# The small quantum group of `sl₂` and two quotients of the quantum group

At a root of unity of odd order `ℓ` the small quantum group, given by the generators `E`, `F`, `K`,
is mapped to a quotient of the quantum group by the relations `E ^ ℓ = F ^ ℓ = K ^ ℓ - 1 = 0`. There
are two such maps, since the quantum group and its quotient have been constructed twice. The two
quotients are isomorphic, by one isomorphism that keeps the generators, and it carries one map to
the other.

## Main definition

* `Published.Links.SmallQuotient.quotientEquiv`: the isomorphism of the two quotients.

## Main results

* `Published.Links.SmallQuotient.eq_quotientEquiv_iff`: it is determined by the generators.
* `Published.Links.SmallQuotient.quotientEquiv_toQuotient`: it carries one map to the other.
-/

namespace Published.Links.SmallQuotient

open _root_.QuantumGroup Published.QuantumGroup

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The isomorphism between the two quotients of the quantum group that keeps the generators. -/
noncomputable def quotientEquiv :
    UqSl2.SmallU ζ ℓ ≃ₐ[k] (smallIdeal ζ ℓ).ringCon.Quotient :=
  (SmallSlTwo.algEquivQuotient ζ ℓ).symm.trans (smallEquivQuotient ζ ℓ)

/-- `quotientEquiv` is the only isomorphism that carries the classes of `E`, `F` and `K` to the
classes of `E`, `F` and `K`. -/
theorem eq_quotientEquiv_iff (e : UqSl2.SmallU ζ ℓ ≃ₐ[k] (smallIdeal ζ ℓ).ringCon.Quotient) :
    e = quotientEquiv ζ ℓ ↔
      e (UqSl2.toSmall ζ ℓ (UqSl2.gen .E)) = smallQuotientMap ζ ℓ (QuantumSlTwo.E ζ) ∧
      e (UqSl2.toSmall ζ ℓ (UqSl2.gen .F)) = smallQuotientMap ζ ℓ (QuantumSlTwo.F ζ) ∧
      e (UqSl2.toSmall ζ ℓ (UqSl2.gen .K)) = smallQuotientMap ζ ℓ (QuantumSlTwo.K ζ) := by
  have h : ∀ x y, smallEquivQuotient ζ ℓ x = y →
      quotientEquiv ζ ℓ (SmallSlTwo.algEquivQuotient ζ ℓ x) = y := fun x y hxy =>
    (congrArg (smallEquivQuotient ζ ℓ) (AlgEquiv.symm_apply_apply _ x)).trans hxy
  have hE := h (SmallSlTwo.E ζ ℓ) (smallQuotientMap ζ ℓ (QuantumSlTwo.E ζ)) (SmallSlTwo.lift_E ..)
  have hF := h (SmallSlTwo.F ζ ℓ) (smallQuotientMap ζ ℓ (QuantumSlTwo.F ζ)) (SmallSlTwo.lift_F ..)
  have hK := h (SmallSlTwo.K ζ ℓ) (smallQuotientMap ζ ℓ (QuantumSlTwo.K ζ)) (SmallSlTwo.lift_K ..)
  rw [SmallSlTwo.algEquivQuotient_E] at hE
  rw [SmallSlTwo.algEquivQuotient_F] at hF
  rw [SmallSlTwo.algEquivQuotient_K] at hK
  constructor
  · rintro rfl
    exact ⟨hE, hF, hK⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine AlgEquiv.coe_toAlgHom_injective (UqSl2.Small.smallAlgHom_ext fun g => ?_)
    cases g
    · exact h₁.trans hE.symm
    · exact h₂.trans hF.symm
    · exact h₃.trans hK.symm
    · simp [SmallSlTwo.toSmall_Kinv, h₃, hK]

/-- **The map to the quotient of the quantum group.** Across the isomorphism `quotientEquiv` of the
two quotients, the map `QuantumGroup.SmallSlTwo.toQuotient` from the small quantum group is the
isomorphism `Published.QuantumGroup.smallEquivQuotient`. -/
theorem quotientEquiv_toQuotient (x : SmallSlTwo ζ ℓ) :
    quotientEquiv ζ ℓ (SmallSlTwo.toQuotient ζ ℓ x) = smallEquivQuotient ζ ℓ x :=
  congrArg (smallEquivQuotient ζ ℓ) (AlgEquiv.symm_apply_apply (SmallSlTwo.algEquivQuotient ζ ℓ) x)

end Published.Links.SmallQuotient
