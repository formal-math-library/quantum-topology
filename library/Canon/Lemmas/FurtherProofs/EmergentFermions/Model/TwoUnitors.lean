import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Unit

/-!
# Associators of a fermion delooping at the unit

Let the charge of an associator be trivial whenever an element is trivial. Then the associator
crosses the unit like the identity.

## Main definitions

* `FurtherProofs.EmergentFermions.AssociatorCochain.IsNormal`: the charge is normalised.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M}

/-- The line of zero is the unit. -/
def FermionLines.unitIso (F : FermionLines M) {a : ZMod 2} (h : a = 0) : 𝟙_ M ≅ F.line a :=
  F.unit ≪≫ eqToIso (congrArg F.line h.symm)

/-- The crossing of the unit. -/
def unitCrossing (X : M) : X ⊗ 𝟙_ M ≅ 𝟙_ M ⊗ X := ρ_ X ≪≫ (λ_ X).symm

omit [Preadditive M] [Linear ℂ M] [BraidedCategory M] in
theorem crossTensor_unitCrossing (X Y : M) :
    crossTensor (unitCrossing X) (unitCrossing Y) = unitCrossing (X ⊗ Y) := by
  ext
  simp only [crossTensor_hom, unitCrossing, Iso.trans_hom, Iso.symm_hom]
  monoidal

theorem scales_unitCrossing_braiding (X : M) {a : ZMod 2} (h : a = 0) :
    Scales 1 (F.unitIso h).hom (F.unitIso h).hom (unitCrossing X) (β_ X (F.line a)) := by
  have h₀ := Scales.braiding X (F.unitIso h).hom
  rwa [show β_ X (𝟙_ M) = unitCrossing X by ext; simp [unitCrossing]] at h₀

theorem scales_unitCrossing_cross (P : LineCrossing F) {X : M} {a a' b : ZMod 2} (h : a = 0)
    (h' : a' = 0) (hX : F.Carries b X a' a) (hb : b = 0) :
    Scales 1 (F.unitIso h').hom (F.unitIso h).hom (unitCrossing X) (P.cross b X hX) := by
  subst hb h h'
  rw [P.cross_zero]
  exact scales_unitCrossing_braiding X rfl

end

/-- The charge is zero when an element is trivial. -/
structure AssociatorCochain.IsNormal {K : Type w} [Group K] {c : CentralInvolution K}
    (x : AssociatorCochain c) : Prop where
  one_left (l m : K) : x.charge 1 l m = 0
  one_middle (k m : K) : x.charge k 1 m = 0
  one_right (k l : K) : x.charge k l 1 = 0

namespace AssociatorCochain.IsNormal

variable {K : Type w} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c}

theorem twist_one_left (h : x.IsNormal) (l : K) : x.twist 1 l = 0 := by
  have h₀ := x.charge_shift 0 0 1 1 l 1
  rw [c.shift_zero, c.shift_zero, h.one_left, h.one_left] at h₀
  simpa using h₀.symm

theorem twist_one_right (h : x.IsNormal) (k : K) : x.twist k 1 = 0 := by
  have h₀ := x.charge_shift 0 0 1 k 1 1
  rw [c.shift_zero, c.shift_zero, h.one_middle, h.one_middle] at h₀
  simpa using h₀.symm

end AssociatorCochain.IsNormal

namespace FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F) (x : AssociatorCochain c)

theorem scales_assocSquare {A A' B B' C C' : FermionDelooping F c} (f : Hom A A') (g : Hom B B')
    (h : Hom C C') (h₁ : x.charge A.elt B.elt C.elt = 0) (h₂ : x.charge A'.elt B'.elt C'.elt = 0)
    (hc : ∀ hh, Scales 1 (F.unitIso h₂).hom (F.unitIso h₁).hom (unitCrossing h.obj)
      (P.cross (x.twist A.elt B.elt) h.obj hh)) :
    Scales 1 (F.unitIso h₂).hom (F.unitIso h₁).hom
      (ρ_ ((f.obj ⊗ g.obj) ⊗ h.obj) ≪≫ α_ f.obj g.obj h.obj ≪≫
        (λ_ (f.obj ⊗ (g.obj ⊗ h.obj))).symm) (assocSquare P x f g h) := by
  by_cases hz : IsZero ((f.obj ⊗ g.obj) ⊗ h.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  rw [assocSquare_of_not_isZero P x f g h hz]
  have h₀ := ((scales_unitCrossing_braiding f.obj h₁).tensor
    ((scales_unitCrossing_braiding g.obj h₁).tensor
      (hc (carries x f g h hz)))).whiskerRightIso (α_ f.obj g.obj h.obj)
  rw [one_mul, one_mul, crossTensor_unitCrossing, crossTensor_unitCrossing] at h₀
  refine (congrArg (fun s => Scales 1 _ _ s _) ?_).mp h₀
  ext
  simp [unitCrossing]

end FermionDelooping

end FurtherProofs.EmergentFermions
