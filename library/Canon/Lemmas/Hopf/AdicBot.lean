import Canon.Hopf.AdicQuasiBialgebra
import Canon.Hopf.QuasiBialgebra
import Canon.Lemmas.Hopf.AdicLaws

/-!
# Quasi-bialgebras for the algebraic tensor product

A quasi-bialgebra for the tensor product that is completed at the zero ideal is a quasi-bialgebra,
with the tensor product itself.

## Main result

* `Hopf.AdicQuasiBialgebra.exists_equiv_quasiBialgebra`
-/

namespace Hopf.AdicQuasiBialgebra

open AdicAlgebra
open scoped TensorProduct

universe u v

variable {k : Type u} [CommRing k] {H : Type v} [Ring H] [Algebra k H]

/-- **At the zero ideal the quasi-bialgebras for the completed tensor product are the
quasi-bialgebras**: a bijection that keeps the counit and reads the comultiplication and the
associator in the completions, which change nothing at the zero ideal. -/
theorem exists_equiv_quasiBialgebra :
    ∃ e : QuasiBialgebra k H ≃ AdicQuasiBialgebra (⊥ : Ideal k) H, ∀ Q,
      (e Q).comul = (of ⊥ (H ⊗[k] H)).comp Q.comul ∧ (e Q).counit = Q.counit ∧
        (e Q).associator = Units.map (of ⊥ ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Q.associator := by
  let f : QuasiBialgebra k H → AdicQuasiBialgebra (⊥ : Ideal k) H := fun Q =>
    { comul := (of ⊥ (H ⊗[k] H)).comp Q.comul
      counit := Q.counit
      associator := Units.map (of ⊥ ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Q.associator
      comul_associator := fun h =>
        (comul_associator_of_iff ⊥ _ _ h).2 (congrArg _ (Q.comul_associator h))
      pentagon := (pentagon_of_iff ⊥ _ _).2 (congrArg _ Q.pentagon)
      counit_comul := fun h => (counit_comul_of_iff ⊥ _ _ h).2 (congrArg _ (Q.counit_comul h))
      comul_counit := fun h => (comul_counit_of_iff ⊥ _ _ h).2 (congrArg _ (Q.comul_counit h))
      counit_associator := (counit_associator_of_iff ⊥ _ _).2 (congrArg _ Q.counit_associator) }
  refine ⟨Equiv.ofBijective f ⟨fun Q Q' h => ?_, fun Q => ?_⟩, fun Q => ⟨rfl, rfl, rfl⟩⟩
  · have h₁ : Q.comul = Q'.comul := AlgHom.ext fun x => of_injective (⊥ : Ideal k) _
      (DFunLike.congr_fun (congrArg AdicQuasiBialgebra.comul h) x)
    have h₂ : Q.counit = Q'.counit := congrArg AdicQuasiBialgebra.counit h
    have h₃ : Q.associator = Q'.associator := Units.ext (of_injective (⊥ : Ideal k) _
      (congrArg (fun R : AdicQuasiBialgebra (⊥ : Ideal k) H => R.associator.val) h))
    cases Q
    cases Q'
    subst h₁ h₂ h₃
    rfl
  · obtain ⟨Δ, ε, Φ, l₁, l₂, l₃, l₄, l₅⟩ := Q
    obtain ⟨Δ₀, rfl⟩ : ∃ Δ₀ : H →ₐ[k] H ⊗[k] H, Δ = (of ⊥ (H ⊗[k] H)).comp Δ₀ :=
      ⟨(ofEquiv ⊥ (H ⊗[k] H)).symm.toAlgHom.comp Δ,
        AlgHom.ext fun x => ((ofEquiv ⊥ (H ⊗[k] H)).apply_symm_apply (Δ x)).symm⟩
    obtain ⟨Φ₀, rfl⟩ : ∃ Φ₀ : ((H ⊗[k] H) ⊗[k] H)ˣ,
        Φ = Units.map (of ⊥ ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀ :=
      ⟨Units.map (ofEquiv ⊥ ((H ⊗[k] H) ⊗[k] H)).symm.toAlgHom.toMonoidHom Φ,
        Units.ext ((ofEquiv ⊥ ((H ⊗[k] H) ⊗[k] H)).apply_symm_apply Φ.val).symm⟩
    exact ⟨⟨Δ₀, ε, Φ₀, fun h => of_injective ⊥ _ ((comul_associator_of_iff ⊥ _ _ h).1 (l₁ h)),
      of_injective ⊥ _ ((pentagon_of_iff ⊥ _ _).1 l₂),
      fun h => of_injective ⊥ _ ((counit_comul_of_iff ⊥ _ _ h).1 (l₃ h)),
      fun h => of_injective ⊥ _ ((comul_counit_of_iff ⊥ _ _ h).1 (l₄ h)),
      of_injective ⊥ _ ((counit_associator_of_iff ⊥ _ _).1 l₅)⟩, rfl⟩

end Hopf.AdicQuasiBialgebra
