/-
Strands hooked into the handles of the boundary of a Kirby tangle.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.RingedBundle

/-!
# Hooks

The 2-handles of a relative handlebody run over the 1-handles of its base.  In a Kirby tangle they
turn back there, after they have passed a dotted unknot together with an open arc.  When two
handlebodies are put together, the two open arcs become one circle, which cancels with one of the
two dotted unknots: the strands from below and those from above share a single dotted unknot.

## Main definitions

* `FurtherNotions.KirbyHandles.hook`, `FurtherNotions.KirbyHandles.unhook`: strands which run over a handle
  at the top and at the bottom.
* `FurtherNotions.KirbyHandles.clasp`: strands from below and strands from above through one dotted
  unknot.

## Main results

* `FurtherNotions.KirbyHandles.hook_comp_unhook`: the two handles of a composite merge.
* `FurtherNotions.KirbyHandles.hook_comp_proj`, `FurtherNotions.KirbyHandles.proj_comp_unhook`: the
  identity diagram fixes hooks.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles

open Kirby Kirby.KirbyTangleCat

attribute [local instance] strandPairing

/-- The strands `A` turn back over a handle at the top, through a dotted unknot which they share
with the open arc of the handle. -/
def hook (A : KirbyTangleCat) : A ⊗ A ⟶ pair :=
  A ◁ LoopTurn.bendAt (ringAt (A ⊗ strand)) ≫ (α_ A A pair).inv ≫ capAt A ▷ pair ≫ (λ_ pair).hom

/-- The strands `A` turn back over a handle at the bottom, through a dotted unknot which they share
with the open arc of the handle. -/
def unhook (A : KirbyTangleCat) : pair ⟶ A ⊗ A :=
  (ρ_ pair).inv ≫ pair ◁ cupAt A ≫ (α_ pair A A).inv ≫ action A ▷ A

/-- The strands `A` from below and the strands `B` from above turn back through one dotted
unknot. -/
def clasp (A B : KirbyTangleCat) : A ⊗ A ⟶ B ⊗ B :=
  A ◁ ((ρ_ A).inv ≫ A ◁ cupAt B ≫ (α_ A B B).inv ≫ ringAt (A ⊗ B) ▷ B ≫ (α_ A B B).hom) ≫
    (α_ A A (B ⊗ B)).inv ≫ capAt A ▷ (B ⊗ B) ≫ (λ_ (B ⊗ B)).hom

/-- Dotted unknots around fixed strands and a bundle are given by the parallels of a marked
strand. -/
theorem isArcFamily_ringAt (A : KirbyTangleCat) : IsArcFamily fun B => ringAt (A ⊗ B) := by
  refine ((isArcFamily_whiskerRight (λ_ A).inv).comp
    ((isArcFamily_ring (𝟙_ KirbyTangleCat) A).comp
      (isArcFamily_whiskerRight (λ_ A).hom))).congr fun B => ?_
  monoidal

/-- Strands which turn back over the open arc through a dotted unknot run through this dotted
unknot. -/
theorem bendAt_ringAt_comp_unhook (A B : KirbyTangleCat) :
    LoopTurn.bendAt (ringAt (A ⊗ strand)) ≫ A ◁ unhook B =
      (ρ_ A).inv ≫ A ◁ cupAt B ≫ (α_ A B B).inv ≫ ringAt (A ⊗ B) ▷ B ≫ (α_ A B B).hom := by
  have h : LoopTurn.bendAt (ringAt (A ⊗ strand)) ▷ B ≫ (α_ A pair B).hom ≫ A ◁ action B =
      ringAt (A ⊗ B) := by
    obtain ⟨n⟩ := B
    exact (isArcFamily_ringAt A).familyLoop_eq n
  calc _ = (ρ_ A).inv ≫ (LoopTurn.bendAt (ringAt (A ⊗ strand)) ▷ 𝟙_ KirbyTangleCat ≫
        (A ⊗ pair) ◁ cupAt B) ≫ (α_ A pair (B ⊗ B)).hom ≫
          A ◁ ((α_ pair B B).inv ≫ action B ▷ B) := by
        rw [unhook]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, ← h]
        monoidal

/-- **The handles of a composite merge**: two dotted unknots joined by a circle are one. -/
theorem hook_comp_unhook (A B : KirbyTangleCat) : hook A ≫ unhook B = clasp A B := by
  calc _ = A ◁ LoopTurn.bendAt (ringAt (A ⊗ strand)) ≫ (α_ A A pair).inv ≫
        (capAt A ▷ pair ≫ 𝟙_ KirbyTangleCat ◁ unhook B) ≫ (λ_ (B ⊗ B)).hom := by
        rw [hook]
        monoidal
    _ = A ◁ (LoopTurn.bendAt (ringAt (A ⊗ strand)) ≫ A ◁ unhook B) ≫ (α_ A A (B ⊗ B)).inv ≫
        capAt A ▷ (B ⊗ B) ≫ (λ_ (B ⊗ B)).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by rw [bendAt_ringAt_comp_unhook, clasp]

/-- The identity diagram of a handle fixes the hooks below it. -/
theorem hook_comp_proj (A : KirbyTangleCat) : hook A ≫ proj = hook A := by
  have h := (isArcFamily_ringAt A).bendAt_comp_proj
  calc _ = A ◁ LoopTurn.bendAt (ringAt (A ⊗ strand)) ≫ (α_ A A pair).inv ≫
        (capAt A ▷ pair ≫ 𝟙_ KirbyTangleCat ◁ proj) ≫ (λ_ pair).hom := by
        rw [hook]
        monoidal
    _ = A ◁ (LoopTurn.bendAt (ringAt (A ⊗ strand)) ≫ A ◁ proj) ≫ (α_ A A pair).inv ≫
        capAt A ▷ pair ≫ (λ_ pair).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by rw [h, hook]

/-- The identity diagram of a handle fixes the hooks above it. -/
theorem proj_comp_unhook (A : KirbyTangleCat) : proj ≫ unhook A = unhook A := by
  calc _ = (ρ_ pair).inv ≫ (proj ▷ 𝟙_ KirbyTangleCat ≫ pair ◁ cupAt A) ≫
        (α_ pair A A).inv ≫ action A ▷ A := by
        rw [unhook]
        monoidal
    _ = (ρ_ pair).inv ≫ pair ◁ cupAt A ≫ (α_ pair A A).inv ≫ (proj ▷ A ≫ action A) ▷ A := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by rw [proj_action, unhook]

end FurtherNotions.KirbyHandles
