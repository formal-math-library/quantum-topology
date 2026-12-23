/-
The two characters attached to a class with values in `ℂ/2ℤ`.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.Characters
import Canon.Lemmas.SingularCohomology.KroneckerBaer

/-!
# The character of a class with values in `ℂ/2ℤ`

`Canon.phaseCharacter` takes an additive map `ω` from a commutative group `G` to `ℂ/2ℤ` to the ring
homomorphism `ℤ[G] → ℂ` with `g ↦ exp (πi ω(g))`, and `CGP.classCharacter` takes a class `w` of
`H¹(X; ℂ/2ℤ)` to the homomorphism `H₁(X) → ℂˣ` with `h ↦ exp (πi ⟨w, h⟩)`.  If `G` is the first
homology group of `X` and `ω` is the pairing with `w`, the first is the second extended linearly to
the group ring, and every `ω` is the pairing with a class.
-/

open AlgebraicTopology

noncomputable section

universe u v

namespace Published3.Links.PhaseCharacter

variable {X : Type u} [TopologicalSpace X] {G : Type v} [CommGroup G]

/-- The character of an additive map that is the pairing with a class `w`, along an isomorphism
of the group with `H₁(X)`, is the character of `w`, extended linearly to the group ring. -/
theorem phaseCharacter_eq_lift_classCharacter
    (e : G ≃* Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (w : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (ω : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (h : ∀ g : G, ω (Additive.ofMul g) =
      singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 w (e g).toAdd) :
    Canon.phaseCharacter ω = (MonoidAlgebra.lift ℤ ℂ G
      ((Units.coeHom ℂ).comp ((CGP.classCharacter w).comp e.toMonoidHom))).toRingHom := by
  refine congrArg (fun f : G →* ℂ => (MonoidAlgebra.lift ℤ ℂ G f).toRingHom)
    (MonoidHom.ext fun g => ?_)
  show (((Canon.phase (ω (Additive.ofMul g))).toMul : ℂˣ) : ℂ) =
    ((CGP.classCharacter.expPi (Multiplicative.ofAdd (singularCohomologyB.kronecker ℤ X
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 w (e g).toAdd)) : ℂˣ) : ℂ)
  rw [← h]
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (ω (Additive.ofMul g))
  rw [← ha]
  rfl

/-- **The two characters agree.**  On the first homology group of a space, every additive map `ω` to
`ℂ/2ℤ` is the pairing with a class `w`, and the character of `ω` is that of `w`, extended linearly
to the group ring. -/
theorem exists_phaseCharacter_eq
    (e : G ≃* Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (ω : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ w : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      (∀ g : G, ω (Additive.ofMul g) = singularCohomologyB.kronecker ℤ X
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 w (e g).toAdd) ∧
      Canon.phaseCharacter ω = (MonoidAlgebra.lift ℤ ℂ G
        ((Units.coeHom ℂ).comp ((CGP.classCharacter w).comp e.toMonoidHom))).toRingHom := by
  let f : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    ω.comp (MonoidHom.toAdditive e.symm.toMonoidHom)
  have : DivisibleBy (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ℤ :=
    QuotientAddGroup.mk_surjective.divisibleBy _ fun _ _ => rfl
  obtain ⟨w, hw⟩ := singularCohomologyB.kronecker_surjective_of_baer
    (Module.Baer.of_divisible _) X 1
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n h => (congrArg f (int_smul_eq_zsmul _ n h)).trans (map_zsmul f n h) }
  have h : ∀ g : G, ω (Additive.ofMul g) = singularCohomologyB.kronecker ℤ X
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 w (e g).toAdd := fun g => by
    rw [hw]
    exact congrArg (fun x => ω (Additive.ofMul x)) (e.symm_apply_apply g).symm
  exact ⟨w, h, phaseCharacter_eq_lift_classCharacter e w ω h⟩

end Published3.Links.PhaseCharacter

end
