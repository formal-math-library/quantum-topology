/-
Kuperberg's rule for integrals with values in the unit object.
-/
import Canon.Lemmas.Kuperberg.TypedCodeValue
import Canon.Lemmas.Kuperberg.TypedUnit

/-!
# Kuperberg's rule for integrals with values in the unit object

A system `P` of integrals `H ⟶ 𝟙_ C` and cointegrals `𝟙_ C ⟶ H` is a system of integrals of type
`𝟙_ C` (`Kuperberg.Integrals.typed`). Its phase elements, twisted integrals and twisted cointegrals
are those of `P`, and the contraction of the code of a diagram, an endomorphism of a tensor power of
the unit object, is the endomorphism `Kuperberg.Integrals.IsDiagramValue.contraction` of the unit
object. The symmetry exchanges two factors `𝟙_ C` without a sign, so the order of the circles of a
diagram plays no role.

## Main results

* `Kuperberg.Integrals.typed_bijective`: the two kinds of systems of integrals.
* `Kuperberg.Integrals.isCodeValue_typed_iff`: the rule for the numbers of a diagram.
* `Kuperberg.smul_id_unit_of_braiding`: the symmetry of the unit object with itself acts as
  the scalar `1`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace Integrals

variable {H : C} [HopfObj H] (P : Integrals H)

/-- The systems of integrals of type `𝟙_ C` are the systems of integrals `H ⟶ 𝟙_ C`. -/
theorem typed_bijective :
    Function.Bijective (Integrals.typed : Integrals H → TypedIntegrals H (𝟙_ C)) := by
  refine ⟨fun P Q h => ?_, fun Q => ?_⟩
  · have h1 := congrArg TypedIntegrals.rightIntegral h
    have h2 := congrArg TypedIntegrals.leftIntegral h
    have h3 := congrArg TypedIntegrals.rightCointegral h
    have h4 := congrArg TypedIntegrals.leftCointegral h
    cases P
    cases Q
    simp only [Integrals.typed] at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  · refine ⟨⟨Q.rightIntegral, Q.leftIntegral, Q.rightCointegral, Q.leftCointegral, ?_, ?_, ?_, ?_,
      Q.rightCointegral_rightIntegral, Q.leftCointegral_rightIntegral,
      Q.rightCointegral_leftIntegral⟩, rfl⟩
    · have h := Q.comul_rightIntegral
      rw [← cancel_mono (λ_ H).hom] at h
      simpa [← unitors_inv_equal] using h
    · have h := Q.comul_leftIntegral
      rw [← cancel_mono (ρ_ H).hom] at h
      simpa [← unitors_equal] using h
    · have h := Q.rightCointegral_mul
      rw [← cancel_epi (λ_ H).inv] at h
      simpa [← unitors_equal] using h
    · have h := Q.leftCointegral_mul
      rw [← cancel_epi (ρ_ H).inv] at h
      simpa [← unitors_inv_equal] using h

/-- The phase element of a system of integrals `H ⟶ 𝟙_ C`. -/
theorem typed_isPhase_iff (a : 𝟙_ C ⟶ H) : P.typed.IsPhase a ↔ a = P.phase :=
  TypedIntegrals.isPhase_unit_iff rfl rfl a

/-- The dual phase element of a system of integrals `H ⟶ 𝟙_ C`. -/
theorem typed_isDualPhase_iff (α : H ⟶ 𝟙_ C) : P.typed.IsDualPhase α ↔ α = P.dualPhase :=
  TypedIntegrals.isDualPhase_unit_iff rfl rfl α

/-- The twisted integrals of a system of integrals `H ⟶ 𝟙_ C`. -/
theorem typed_twistedIntegral (m : ℤ) :
    P.typed.twistedIntegral P.phase m = P.twistedIntegral m :=
  TypedIntegrals.twistedIntegral_unit rfl m

variable [Preadditive C] {k : Type*} [Field k] [Linear k C]

/-- Kuperberg's rule for the numbers of a diagram and for integrals `H ⟶ 𝟙_ C`: the lower and the
upper circles have the same crossings, and the scalar acts on the unit object as the contraction of
the code, in which a crossing `x` carries the power `n x + 1` of the antipode. -/
theorem isCodeValue_typed_iff {g c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} {z : k} :
    IsDiagramValue.IsCodeValue P.typed k lower upper n t z ↔
      (List.ofFn fun i => (lower i).2).flatten.Perm (List.ofFn fun j => (upper j).2).flatten ∧
      ∃ el mu : Fin g → ℤ, (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧
        (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
        z • 𝟙 (𝟙_ C) =
          IsDiagramValue.contraction P (List.ofFn fun i => (el i, (lower i).2))
            (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
  have ha : P.typed.IsPhase P.phase := (P.typed_isPhase_iff _).2 rfl
  have hα : P.typed.IsDualPhase P.dualPhase := (P.typed_isDualPhase_iff _).2 rfl
  obtain ⟨⟨S, T⟩, ⟨hS, hT⟩, -⟩ := Supplements.TypedSystem.existsUnique_antipode_tilt P.typed hα
  have hp (el mu : Fin g → ℤ) : ((List.ofFn fun i => (el i, (lower i).2)).flatMap Prod.snd).Perm
      ((List.ofFn fun j => (mu j, (upper j).2)).flatMap Prod.snd) ↔
      (List.ofFn fun i => (lower i).2).flatten.Perm (List.ofFn fun j => (upper j).2).flatten := by
    simp only [List.flatMap_def, List.map_ofFn]
    rfl
  rw [TypedIntegrals.isCodeValue_iff ha hα hS hT]
  constructor
  · rintro ⟨el, mu, hel, hmu, h, hz⟩
    exact ⟨(hp el mu).1 h, el, mu, hel, hmu,
      (TypedIntegrals.contraction_eq_smul_iff rfl rfl hS hT h _ (by simp) _ t z).1 hz⟩
  · rintro ⟨h, el, mu, hel, hmu, hz⟩
    exact ⟨el, mu, hel, hmu, (hp el mu).2 h,
      (TypedIntegrals.contraction_eq_smul_iff rfl rfl hS hT _ _ (by simp) _ t z).2 hz⟩

end Integrals

/-- If the symmetry of the unit object with itself is `σ` times the identity, then `σ` acts as `1`
on the unit object. -/
theorem smul_id_unit_of_braiding [Preadditive C] {k : Type*} [Field k] [Linear k C] {σ : k}
    (h : (β_ (𝟙_ C) (𝟙_ C)).hom = σ • 𝟙 _) : σ • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id] at h
  have := congrArg (fun f => (λ_ (𝟙_ C)).inv ≫ f ≫ (λ_ (𝟙_ C)).hom) h
  simpa using this.symm

end Kuperberg
