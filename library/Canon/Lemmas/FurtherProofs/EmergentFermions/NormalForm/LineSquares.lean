import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Squares

/-!
# Squares of associators at lines

An associator of the tensor product of the delooping of a fermion has signs at the fermions of its
three variables. They determine how it passes every endomorphism of a variable: as the braiding
does, up to the sign, on the morphisms to the line of the fermion, and as the braiding does on those
to the unit.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns.squarePasses_first`,
  `FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns.squarePasses_second`,
  `FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns.squarePasses_third`
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}
  {α : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))} {κ₁ κ₂ κ₃ : K → K → K → ZMod 2}
  (h : AssociatorSigns α κ₁ κ₂ κ₃) (x y z : FermionDelooping F c) {a : ZMod 2}

include h

/-- The associator passes an endomorphism of the first variable, read at a line. -/
theorem squarePasses_first {f : x ⟶ x} (ξ : Hom.obj f ⟶ F.line a) :
    SquarePasses (sign (κ₁ x.elt y.elt z.elt * a))
      (((ρ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ ξ)
      ((𝟙 (Hom.obj f) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (Hom.obj f)).hom ≫ ξ)
      ((withAssociator α).assocNat f (𝟙 y) (𝟙 z)) := by
  obtain rfl | rfl := bit_cases a
  · obtain ⟨ζ, rfl⟩ : ∃ ζ : Hom.obj f ⟶ 𝟙_ M, ζ ≫ F.unit.hom = ξ := ⟨ξ ≫ F.unit.inv, by simp⟩
    refine SquarePasses.congr (((SquarePasses.naturality_id α.hom ((x, y), z)).comp F.unit.hom).map₂
      α.hom (f := (f ×ₘ 𝟙 y) ×ₘ 𝟙 z) ((ζ ×ₘ 𝟙 (𝟙 y)) ×ₘ
        𝟙 (𝟙 z))) (by simp) ?_ ?_
    · have e : ((ζ ⊗ₘ 𝟙 (𝟙_ M)) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫
          (λ_ (𝟙_ M)).hom) ≫ F.unit.hom =
            ((ρ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ ζ ≫ F.unit.hom := by
        monoidal
      exact e
    · have e : (ζ ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫
          ((𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
            (λ_ (𝟙_ M)).hom) ≫ F.unit.hom =
              (𝟙 (Hom.obj f) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (Hom.obj f)).hom ≫ ζ ≫ F.unit.hom := by
        monoidal
      exact e
  · refine SquarePasses.congr (SquarePasses.map₂ α.hom (f := (f ×ₘ 𝟙 y) ×ₘ 𝟙 z) (h.first x y z)
      ((ξ ×ₘ 𝟙 (𝟙 y)) ×ₘ 𝟙 (𝟙 z))) (by simp) ?_ ?_
    · have e : ((ξ ⊗ₘ 𝟙 (𝟙_ M)) ⊗ₘ 𝟙 (𝟙_ M)) ≫ ((ρ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫
          (ρ_ (F.line 1)).hom =
            ((ρ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ ξ := by
        monoidal
      exact e
    · have e : (ξ ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (F.line 1) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
          (ρ_ (F.line 1)).hom =
            (𝟙 (Hom.obj f) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (Hom.obj f)).hom ≫ ξ := by
        monoidal
      exact e

/-- The associator passes an endomorphism of the second variable, read at a line. -/
theorem squarePasses_second {f : y ⟶ y} (ξ : Hom.obj f ⟶ F.line a) :
    SquarePasses (sign (κ₂ x.elt y.elt z.elt * a))
      (((λ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ ξ)
      ((𝟙 (𝟙_ M) ⊗ₘ (ρ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ξ)
      ((withAssociator α).assocNat (𝟙 x) f (𝟙 z)) := by
  obtain rfl | rfl := bit_cases a
  · obtain ⟨ζ, rfl⟩ : ∃ ζ : Hom.obj f ⟶ 𝟙_ M, ζ ≫ F.unit.hom = ξ := ⟨ξ ≫ F.unit.inv, by simp⟩
    refine SquarePasses.congr (((SquarePasses.naturality_id α.hom ((x, y), z)).comp F.unit.hom).map₂
      α.hom (f := (𝟙 x ×ₘ f) ×ₘ 𝟙 z) ((𝟙 (𝟙 x) ×ₘ ζ) ×ₘ
        𝟙 (𝟙 z))) (by simp) ?_ ?_
    · have e : ((𝟙 (𝟙_ M) ⊗ₘ ζ) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫
          (λ_ (𝟙_ M)).hom) ≫ F.unit.hom =
            ((λ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ ζ ≫ F.unit.hom := by
        monoidal
      exact e
    · have e : (𝟙 (𝟙_ M) ⊗ₘ (ζ ⊗ₘ 𝟙 (𝟙_ M))) ≫
          ((𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
            (λ_ (𝟙_ M)).hom) ≫ F.unit.hom =
              (𝟙 (𝟙_ M) ⊗ₘ (ρ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ζ ≫ F.unit.hom := by
        monoidal
      exact e
  · refine SquarePasses.congr (SquarePasses.map₂ α.hom (f := (𝟙 x ×ₘ f) ×ₘ 𝟙 z) (h.second x y z)
      ((𝟙 (𝟙 x) ×ₘ ξ) ×ₘ 𝟙 (𝟙 z))) (by simp) ?_ ?_
    · have e : ((𝟙 (𝟙_ M) ⊗ₘ ξ) ⊗ₘ 𝟙 (𝟙_ M)) ≫ ((λ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫
          (ρ_ (F.line 1)).hom =
            ((λ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ ξ := by
        monoidal
      exact e
    · have e : (𝟙 (𝟙_ M) ⊗ₘ (ξ ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (ρ_ (F.line 1)).hom) ≫
          (λ_ (F.line 1)).hom =
            (𝟙 (𝟙_ M) ⊗ₘ (ρ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ξ := by
        monoidal
      exact e

/-- The associator passes an endomorphism of the third variable, read at a line. -/
theorem squarePasses_third {f : z ⟶ z} (ξ : Hom.obj f ⟶ F.line a) :
    SquarePasses (sign (κ₃ x.elt y.elt z.elt * a))
      (((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (Hom.obj f)) ≫ (λ_ (Hom.obj f)).hom ≫ ξ)
      ((𝟙 (𝟙_ M) ⊗ₘ (λ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ξ)
      ((withAssociator α).assocNat (𝟙 x) (𝟙 y) f) := by
  obtain rfl | rfl := bit_cases a
  · obtain ⟨ζ, rfl⟩ : ∃ ζ : Hom.obj f ⟶ 𝟙_ M, ζ ≫ F.unit.hom = ξ := ⟨ξ ≫ F.unit.inv, by simp⟩
    refine SquarePasses.congr (((SquarePasses.naturality_id α.hom ((x, y), z)).comp F.unit.hom).map₂
      α.hom (f := (𝟙 x ×ₘ 𝟙 y) ×ₘ f) ((𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) ×ₘ
        ζ)) (by simp) ?_ ?_
    · have e : ((𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ⊗ₘ ζ) ≫ (((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫
          (λ_ (𝟙_ M)).hom) ≫ F.unit.hom =
            ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (Hom.obj f)) ≫ (λ_ (Hom.obj f)).hom ≫ ζ ≫ F.unit.hom := by
        monoidal
      exact e
    · have e : (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ ζ)) ≫
          ((𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
            (λ_ (𝟙_ M)).hom) ≫ F.unit.hom =
              (𝟙 (𝟙_ M) ⊗ₘ (λ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ζ ≫ F.unit.hom := by
        monoidal
      exact e
  · refine SquarePasses.congr (SquarePasses.map₂ α.hom (f := (𝟙 x ×ₘ 𝟙 y) ×ₘ f) (h.third x y z)
      ((𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) ×ₘ ξ)) (by simp) ?_ ?_
    · have e : ((𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ⊗ₘ ξ) ≫ ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (F.line 1)) ≫
          (λ_ (F.line 1)).hom =
            ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (Hom.obj f)) ≫ (λ_ (Hom.obj f)).hom ≫ ξ := by
        monoidal
      exact e
    · have e : (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ ξ)) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (F.line 1)).hom) ≫
          (λ_ (F.line 1)).hom =
            (𝟙 (𝟙_ M) ⊗ₘ (λ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ξ := by
        monoidal
      exact e

end FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns
