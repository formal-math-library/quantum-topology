/-
The monodromy of a BP Hopf algebra is invertible.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.CopairingFormula

/-!
# The inverse of the copairing of a BP Hopf algebra

Pairs `𝟙 ⟶ X ⊗ X` form a monoid under nesting, which acts on `X ⊗ X` by the monodromy.  The
copairing of a BP Hopf algebra with the antipode on either leg is its inverse in this monoid.  So
the monodromy is invertible and the antipode can be on either leg.

## Main results

* `HandleCalculus.BP.copairing_antipode`: the antipode on the legs of the copairing.
* `HandleCalculus.BP.monodromyIso`: the inverse of the monodromy.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open BPHopfObj
open RibbonCopairing (monodromy_comp)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

omit [BraidedCategory C] in
/-- The monodromy of a pair of units is trivial. -/
theorem monodromy_one [MonObj X] :
    monodromy ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) = 𝟙 (X ⊗ X) :=
  RibbonCopairing.monodromy_one

omit [BraidedCategory C] in
/-- A morphism linear for multiplication from both sides commutes with the monodromy of a pair. -/
theorem tensorHom_monodromy [MonObj X] {f : X ⟶ X} (hl : X ◁ f ≫ μ[X] = μ[X] ≫ f)
    (hr : f ▷ X ≫ μ[X] = μ[X] ≫ f) (u : 𝟙_ C ⟶ X ⊗ X) :
    (f ⊗ₘ f) ≫ monodromy u = monodromy u ≫ (f ⊗ₘ f) := by
  rw [monodromy, reassoc_of% tensorHom_insertCopairing, tensorHom_comp_tensorHom, hl, hr,
    ← tensorHom_comp_tensorHom, insertCopairing]
  simp only [Category.assoc]

section Antipode

variable [HopfObj X] {w : 𝟙_ C ⟶ X ⊗ X}
  (hw : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
  (hε : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X])
include hw hε

/-- `(p5)`: the antipode on the right leg gives a right inverse of a multiplicative pair. -/
theorem monodromy_antipode :
    w ≫ monodromy (w ≫ X ◁ 𝒮[X]) = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
  calc _ = w ≫ insertCopairing w ⊗≫
        ((X ⊗ X) ◁ (𝒮[X] ▷ X) ≫ μ[X] ▷ (X ⊗ X)) ≫ X ◁ μ[X] := by
        rw [monodromy, insertCopairing, insertCopairing, tensorHom_def]
        monoidal
    _ = (w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = w ≫ X ◁ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) := by
        rw [← hw]
        monoidal
    _ = (w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ η[X] := by
        rw [HopfObj.antipode_left]
        monoidal
    _ = _ := by
        rw [hε, tensorHom_def]
        monoidal

/-- `(p1)`: the antipode can be on either leg of a multiplicative pair. -/
theorem antipode_leg (hw' : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
      w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
        (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X])
    (hε' : w ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X]) : w ≫ 𝒮[X] ▷ X = w ≫ X ◁ 𝒮[X] := by
  rw [← Category.comp_id (w ≫ 𝒮[X] ▷ X), ← monodromy_one, ← monodromy_antipode hw hε,
    ← monodromy_comp, ← Category.assoc _ (monodromy _),
    HopfPairing.antipode_monodromy_left w hw' hε', Category.assoc, one_monodromy]

end Antipode

variable (H : BPHopfObj X)

/-- `(p1)`: the antipode can be on either leg of the copairing. -/
theorem copairing_antipode : letI := H.hopf
    H.copairing ≫ 𝒮[X] ▷ X = H.copairing ≫ X ◁ 𝒮[X] :=
  letI := H.hopf
  antipode_leg H.copairing_comul (copairing_counit_right H) (copairing_comul' H)
    (copairing_counit_left H)

/-- The monodromy of a BP Hopf algebra is invertible, by the copairing with an antipode. -/
@[simps]
def monodromyIso : letI := H.hopf; X ⊗ X ≅ X ⊗ X :=
  letI := H.hopf
  { hom := monodromy H.copairing
    inv := monodromy (H.copairing ≫ X ◁ 𝒮[X])
    hom_inv_id := by
      rw [monodromy_comp, monodromy_antipode H.copairing_comul (copairing_counit_right H),
        monodromy_one]
    inv_hom_id := by
      rw [monodromy_comp, HopfPairing.antipode_monodromy_right _ H.copairing_comul
        (copairing_counit_right H), monodromy_one] }

/-- `(p10)`: the ribbon morphism fixes the integral element. -/
theorem cointegral_ribbon : H.cointegral ≫ H.ribbon.hom = H.cointegral := by
  let := H.hopf
  calc _ = H.cointegral ≫ ((ρ_ X).inv ≫ X ◁ η[X] ≫ μ[X]) ≫ H.ribbon.hom := by
        rw [MonObj.mul_one, Iso.inv_hom_id, Category.id_comp]
    _ = 𝟙 _ ⊗≫ (H.cointegral ▷ 𝟙_ C ≫ X ◁ (η[X] ≫ H.ribbon.hom)) ≫ μ[X] := by
        rw [Category.assoc, Category.assoc, ← mul_ribbon' H]
        monoidal
    _ = η[X] ≫ H.ribbon.hom ≫ (λ_ X).inv ≫ H.cointegral ▷ X ≫ μ[X] := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [H.cointegral_mul, reassoc_of% H.ribbon_counit, ← Category.assoc, BimonObj.one_counit,
          Category.id_comp]

/-- `(e9)`: the ribbon morphism slides over the evaluation. -/
theorem ribbon_whiskerRight_ev : letI := H.hopf
    H.ribbon.hom ▷ X ≫ (integrals H).ev = X ◁ H.ribbon.hom ≫ (integrals H).ev := by
  let := H.hopf
  rw [Integrals.ev, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, H.ribbon_antipode,
    whiskerLeft_comp_assoc, reassoc_of% H.ribbon_mul, reassoc_of% mul_ribbon' H]

end HandleCalculus.BP
