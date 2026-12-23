import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.TwoUnitors

/-!
# The half-braiding of a central element

An element of a group at which the cochains of an associator are trivial passes all objects of the
delooping of a fermion strictly.

## Main definitions

* `FurtherProofs.EmergentFermions.AssociatorCochain.IsTrivialAt`
* `FurtherProofs.EmergentFermions.FermionDelooping.strictCells`: the cells of this half-braiding.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {K : Type w} [Group K] {c : CentralInvolution K}

/-- An associator is trivial at a central element if the charge is zero whenever it occurs. -/
structure AssociatorCochain.IsTrivialAt (x : AssociatorCochain c) (u : K) : Prop where
  comm (k : K) : u * k = k * u
  left (k l : K) : x.charge u k l = 0
  middle (k l : K) : x.charge k u l = 0
  right (k l : K) : x.charge k l u = 0

theorem AssociatorCochain.IsNormal.isTrivialAt_one {x : AssociatorCochain c} (h : x.IsNormal) :
    x.IsTrivialAt 1 where
  comm k := by rw [one_mul, mul_one]
  left := h.one_left
  middle := h.one_middle
  right := h.one_right

namespace FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) {x : AssociatorCochain c} {u : K}

/-- The cells of the half-braiding of a central element at which the associator is trivial. -/
noncomputable def strictCells (hu : x.IsTrivialAt u) :
    BraidingCells (tensorAssociator P x) (⟨u⟩ : FermionDelooping F c) where
  app k := (⟨𝟙_ M, isStep_unit (hu.comm k.elt)⟩ : Hom _ _)
  squares f := homIso (α_ (𝟙_ M) (Hom.obj f) (𝟙_ M))
  monoidality k l := homIso (((F.unitIso (hu.left k.elt l.elt)).symm ⊗ᵢ
      (Iso.refl (𝟙_ M) ⊗ᵢ (F.unitIso (hu.right k.elt l.elt)).symm)) ≪≫
    ((λ_ (𝟙_ M)) ⊗ᵢ ((F.unitIso (hu.middle k.elt l.elt)).symm ⊗ᵢ (λ_ (𝟙_ M)))).symm)

end FermionDelooping

end FurtherProofs.EmergentFermions
