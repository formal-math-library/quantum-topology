import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Pentagonator
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Signs
import Canon.Lemmas.TensorCat.NilpotentSubcategory

/-!
# The scalars of a pentagonator

Over an Ising category every pentagonator of the associator of a charge is that of a family of
scalars.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [TensorCat.IsFusion ℂ M]

/-- An isomorphism with a simple object is a multiple of any other one. -/
theorem exists_eq_scaleIso {X Y : M} [Simple Y] (e e' : X ≅ Y) : ∃ z : ℂˣ, e = scaleIso z e' := by
  obtain ⟨s, hs⟩ := TensorCat.exists_smul_id_eq (k := ℂ)
    (TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ Y) (e'.inv ≫ e.hom)
  have h : e.hom = s • e'.hom := by
    rw [← cancel_epi e'.inv, ← hs, Linear.comp_smul, e'.inv_hom_id]
  refine ⟨.mk0 s ?_, Iso.ext h⟩
  rintro rfl
  rw [zero_smul] at h
  exact id_nonzero Y (by rw [← e.inv_hom_id, h, comp_zero])

namespace FermionDelooping

open StepDelooping

variable [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} {P : LineCrossing F} {x : AssociatorCochain c}

/-- Every pentagonator is that of a family of scalars. -/
theorem exists_eq_pentagonator (hF : F.IsIsing)
    (π : Bicategory.Pentagonator (tensorAssociator P x)) (hx : x.IsCocycle) :
    ∃ (L : K → K → K → K → ℂˣ) (hL : IsPentagonScalar x L), π = pentagonator P x hL hx := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have hX (e : ZMod 2) : ∃ X : M, ¬ IsZero X ∧ F.HasCharge e X := by
    obtain ⟨σ, _, hσ, -⟩ := hF
    obtain rfl | rfl := bit_cases e
    · exact ⟨𝟙_ M, Simple.not_isZero _, F.hasCharge_unit⟩
    · exact ⟨σ, Simple.not_isZero _, hσ⟩
  have h (A B C D : FermionDelooping F c) : ∃ z : ℂˣ, π.app A B C D =
      homIso (scaleIso z (F.pentagonIso (hx A.elt B.elt C.elt D.elt))) := by
    have (a b : ZMod 2) : Simple (F.line a ⊗ F.line b) :=
      have := F.simple_line (a + b)
      .of_iso (F.mul rfl)
    obtain ⟨z, hz⟩ := exists_eq_scaleIso (Y := F.line _ ⊗ F.line _) (morIso (π.app A B C D))
      (F.pentagonIso (hx A.elt B.elt C.elt D.elt))
    replace hz := congrArg Iso.hom hz
    exact ⟨z, Iso.ext hz⟩
  choose L hL using h
  refine ⟨fun k l m p => L ⟨k⟩ ⟨l⟩ ⟨m⟩ ⟨p⟩, fun e₁ e₂ e₃ e₄ k l m p => ?_, ?_⟩
  · obtain ⟨X₁, h₁, h₁'⟩ := hX e₁
    obtain ⟨X₂, h₂, h₂'⟩ := hX e₂
    obtain ⟨X₃, h₃, h₃'⟩ := hX e₃
    obtain ⟨X₄, h₄, h₄'⟩ := hX e₄
    let f₁ : Hom (⟨k⟩ : FermionDelooping F c) ⟨c.shift e₁ k⟩ := ⟨X₁, .inr ⟨e₁, h₁', rfl⟩⟩
    let f₂ : Hom (⟨l⟩ : FermionDelooping F c) ⟨c.shift e₂ l⟩ := ⟨X₂, .inr ⟨e₂, h₂', rfl⟩⟩
    let f₃ : Hom (⟨m⟩ : FermionDelooping F c) ⟨c.shift e₃ m⟩ := ⟨X₃, .inr ⟨e₃, h₃', rfl⟩⟩
    let f₄ : Hom (⟨p⟩ : FermionDelooping F c) ⟨c.shift e₄ p⟩ := ⟨X₄, .inr ⟨e₄, h₄', rfl⟩⟩
    have hz : ¬ IsZero (((X₁ ⊗ X₂) ⊗ X₃) ⊗ X₄) :=
      TensorCat.not_isZero_tensor_of_isFusion ℂ (TensorCat.not_isZero_tensor_of_isFusion ℂ
        (TensorCat.not_isZero_tensor_of_isFusion ℂ h₁ h₂) h₃) h₄
    have hπ := π.naturality f₁ f₂ f₃ f₄
    rw [hL, hL] at hπ
    exact (pentagon_natural_iff P x f₁ f₂ f₃ f₄ hx hz rfl rfl h₃' rfl h₄' rfl).1 hπ
  · obtain ⟨app, nat⟩ := π
    obtain rfl : app = _ := funext fun A => funext fun B => funext fun C => funext (hL A B C)
    rfl

end FermionDelooping

end FurtherProofs.EmergentFermions
