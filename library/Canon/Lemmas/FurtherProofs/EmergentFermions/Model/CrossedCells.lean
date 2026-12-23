import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.DeckBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Under
import Canon.Lemmas.StatementNotions.Supercohomology.Closed

/-!
# Crossed half-braidings

Let bits on a group have the twist of an associator as their sum, and let the involution change
them. In the delooping over a fermion, a central element times the involution has a half-braiding
whose objects pass the lines of these bits by crossings. An object of charge one, which absorbs
these lines, is a 1-morphism to it from the strict half-braiding of the central element.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.crossedCells`: the half-braiding.
* `FurtherProofs.EmergentFermions.FermionDelooping.absorbCell`: the cells of an object of charge
  one.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} (P : LineCrossing F)

namespace LineCrossing

/-- An object of charge one absorbs a line. -/
noncomputable def absorb {σ : M} (hσ : F.HasCharge 1 σ) (b : ZMod 2) : σ ⊗ F.line b ≅ σ :=
  scaleIso (root (-lift b)) (P.cross b σ (hσ.carries (a := 0) (by ring)) ≪≫
    whiskerRightIso F.unit.symm σ ≪≫ λ_ σ)

/-- Objects pass an object of charge one that absorbs a line: before it absorbs the line they cross
both, the object by the inverse braiding and the line with a twist. -/
def IsCentral {σ : M} (hσ : F.HasCharge 1 σ) : Prop :=
  ∀ {b' b : ZMod 2} {X : M} (h : F.Carries 1 X b' b),
    Scales 1 (P.absorb hσ b').hom (P.absorb hσ b).hom
      (crossPair (β_ σ X).symm (P.cross 1 X h)) (β_ X σ)

end LineCrossing

variable {K : Type w} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c} {u : K}

/-- Bits on a group whose sum is the twist of an associator, and that the involution changes. -/
structure AssociatorCochain.IsMark (x : AssociatorCochain c) (b : K → ZMod 2) : Prop where
  mul (k l : K) : b (k * l) = b k + b l + x.twist k l
  shift (e : ZMod 2) (k : K) : b (c.shift e k) = b k + e

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

namespace FermionDelooping

/-- The 2-morphism with a given value between two lines. -/
noncomputable def lineIso {A B : FermionDelooping F c} {f g : A ⟶ B} [IsLine f] [IsLine g]
    (h : IsLine.charge f = IsLine.charge g) (z : ℂˣ) : f ≅ g :=
  homIso (scaleIso z (IsLine.iso (f := f) ≪≫ eqToIso (congrArg F.line h) ≪≫
    (IsLine.iso (f := g)).symm))

theorem value_lineIso {A B : FermionDelooping F c} {f g : A ⟶ B} [IsLine f] [IsLine g]
    (h : IsLine.charge f = IsLine.charge g) (z : ℂˣ) : Value (lineIso h z).hom z := by
  refine ⟨h, ?_⟩
  change ((z : ℂ) • (_ ≫ _ ≫ _)) ≫ _ = _
  simp

variable {b : K → ZMod 2} (hb : x.IsMark b) (hu : x.IsTrivialAt u)

/-- The family of lines of the marks, from a central element times the involution. -/
def crossedFamily (hu : x.IsTrivialAt u) (b : K → ZMod 2) :
    BraidFamily (tensorAssociator P x) (⟨c.elt * u⟩ : FermionDelooping F c) := fun k =>
  (⟨F.line (b k.elt), isStep_line (by
    change k.elt * (c.elt * u) = c.elt * u * k.elt
    rw [mul_assoc, hu.comm, ← mul_assoc, c.comm, mul_assoc]) _⟩ : Hom _ _)

noncomputable instance (k : FermionDelooping F c) : IsLine (crossedFamily P hu b k) :=
  ⟨b k.elt, Iso.refl _⟩

@[simp] theorem charge_crossedFamily (k : FermionDelooping F c) :
    IsLine.charge (crossedFamily P hu b k) = b k.elt := rfl

include hb in
theorem carries_mark {k l : FermionDelooping F c} (f : Hom k l) :
    F.Carries 1 f.obj (b l.elt) (b k.elt) := by
  obtain hf | ⟨e, he, hl⟩ := f.isStep
  · exact .inl hf
  · exact .inr ⟨e, he, by rw [hl, hb.shift, one_mul]⟩

include hb in
theorem charge_crossed (k l : FermionDelooping F c) :
    IsLine.charge ((tensorAssociator P x).assocApp ⟨c.elt * u⟩ k l ≫
        crossedFamily P hu b ((tensorAssociator P x).tensorObj k l) ≫
        (tensorAssociator P x).assocApp k l ⟨c.elt * u⟩) =
      IsLine.charge ((tensorAssociator P x).tensorHom (crossedFamily P hu b k) (𝟙 l) ≫
        (tensorAssociator P x).assocApp k ⟨c.elt * u⟩ l ≫
        (tensorAssociator P x).tensorHom (𝟙 k) (crossedFamily P hu b l)) := by
  have h₁ := x.charge_shift 1 0 0 u k.elt l.elt
  have h₂ := x.charge_shift 0 1 0 k.elt u l.elt
  have h₃ := x.charge_shift 0 0 1 k.elt l.elt u
  simp only [CentralInvolution.shift_zero, CentralInvolution.shift_one, mul_zero, mul_one,
    add_zero, hu.left, hu.middle, hu.right, zero_add] at h₁ h₂ h₃
  simp only [charge_comp, charge_tensorHom, charge_assocApp, charge_crossedFamily, charge_id,
    elt_tensorObj, h₁, h₂, h₃, hb.mul, add_zero, zero_add]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The crossed half-braiding** of a central element times the involution: the objects pass it as
they cross the lines of their marks. -/
noncomputable def crossedCells :
    BraidingCells (tensorAssociator P x) (⟨c.elt * u⟩ : FermionDelooping F c) where
  app := crossedFamily P hu b
  squares f := homIso (whiskerRightIso (λ_ (Hom.obj f)) _ ≪≫
    P.cross 1 (Hom.obj f) (carries_mark hb f) ≪≫ whiskerLeftIso _ (ρ_ (Hom.obj f)).symm)
  monoidality k l := lineIso (charge_crossed P hb hu k l) (root (lift (x.twist k.elt l.elt)))

noncomputable instance (k : FermionDelooping F c) : IsLine ((crossedCells P hb hu).app k) :=
  inferInstanceAs (IsLine (crossedFamily P hu b k))

theorem value_crossed (k l : FermionDelooping F c) :
    Value ((crossedCells P hb hu).monoidality k l).hom (root (lift (x.twist k.elt l.elt))) :=
  value_lineIso (charge_crossed P hb hu k l) _

section Absorb

variable {σ : M} (hσ : F.HasCharge 1 σ)

/-- An object of charge one as a 1-morphism from a central element to its product with the
involution. -/
def absorbHom (u : K) : (⟨u⟩ : FermionDelooping F c) ⟶ ⟨c.elt * u⟩ :=
  (⟨σ, Or.inr ⟨1, hσ, (c.shift_one u).symm⟩⟩ : Hom _ _)

/-- The cells of an object of charge one: it absorbs the lines of the marks. -/
noncomputable def absorbCell : CellOver (tensorAssociator P x) (strictCells P hu).app
    (crossedCells P hb hu).app (absorbHom hσ u) := fun k =>
  homIso (whiskerRightIso (ρ_ σ) _ ≪≫ P.absorb hσ (b k.elt) ≪≫ (λ_ σ).symm ≪≫ (λ_ _).symm)

end Absorb

end FermionDelooping

end FurtherProofs.EmergentFermions
