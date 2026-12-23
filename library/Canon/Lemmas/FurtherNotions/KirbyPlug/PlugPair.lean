/-
The two coupons of a handle side by side, with one strand or none at the bottom.
-/
import Canon.Lemmas.Kirby.Handlebody.Represents
import Canon.Lemmas.FurtherNotions.KirbyHandles.Hooks
import Canon.Lemmas.FurtherNotions.KirbyHandles.Standing

/-!
# One strand or none at the bottom of a handle

When the coupons of the two feet of a handle stand side by side, the strands from below and those
from above turn back through one dotted unknot (`FurtherNotions.KirbyHandles.clasp`).  With one strand
below and one above, this is the identity diagram of a pair of ends; with no strand below, the
strands stand on the handle.

## Main results

* `FurtherNotions.KirbyPlug.clasp_strand_strand`: one strand from below and one from above are the
  identity diagram of a pair of ends.
* `FurtherNotions.KirbyPlug.clasp_unit`: strands from above only stand on the handle.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat

noncomputable section

namespace FurtherNotions.KirbyPlug

open KirbyHandles

/-- Nested minima with a morphism on the strands on the left, below maxima of no strands. -/
theorem unit_ends {D : Type*} [Category D] [MonoidalCategory D] {B : D} (cB : 𝟙_ D ⟶ B ⊗ B)
    (r : B ⟶ B) :
    (λ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ ((ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ cB ≫ (α_ (𝟙_ D) B B).inv ≫
        ((λ_ B).hom ≫ r ≫ (λ_ B).inv) ▷ B ≫ (α_ (𝟙_ D) B B).hom) ≫
      (α_ (𝟙_ D) (𝟙_ D) (B ⊗ B)).inv ≫ (λ_ (𝟙_ D)).hom ▷ (B ⊗ B) ≫ (λ_ (B ⊗ B)).hom =
        cB ≫ r ▷ B := by
  monoidal

section

attribute [local instance] Kirby.KirbyTangleCat.strandPairing

/-- One strand from below and some strands from above through a handle. -/
theorem clasp_strand (B : KirbyTangleCat) : clasp strand B = unhook B := by
  rw [clasp, nestedCap_strand, unhook, action, LoopTurn.act]
  change _ = (ρ_ pair).inv ≫ pair ◁ cupAt B ≫ (α_ pair B B).inv ≫ ((α_ strand strand B).hom ≫
    strand ◁ ringAt (strand ⊗ B) ≫ (α_ strand strand B).inv ≫ capOne ▷ B ≫ (λ_ B).hom) ▷ B
  monoidal

/-- One strand from below and one from above through a handle are the identity diagram. -/
theorem clasp_strand_strand : clasp strand strand = idClass 1 := by
  rw [clasp_strand, HandlebodyCat.idClass_one, unhook, nestedCup_strand]
  rfl

end

/-- Strands from above only stand on the handle. -/
theorem clasp_unit (B : KirbyTangleCat) :
    (λ_ (𝟙_ KirbyTangleCat)).inv ≫ clasp (𝟙_ KirbyTangleCat) B = NormalForm.standing B := by
  have h : ringAt (𝟙_ KirbyTangleCat ⊗ B) = (λ_ B).hom ≫ ringAt B ≫ (λ_ B).inv := by
    rw [ringAt_naturality, Iso.hom_inv_id_assoc]
  have h' : capAt (𝟙_ KirbyTangleCat) = (λ_ (𝟙_ KirbyTangleCat)).hom := by
    rw [leftUnitor_eq]
    rfl
  rw [standing_eq, clasp, h, h', unit_ends]

end FurtherNotions.KirbyPlug

end
