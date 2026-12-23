/-
A bundle that fills a dotted unknot is free from the other strands.
-/
import Canon.Lemmas.Kirby.Handlebody.HandleActions
import Canon.Lemmas.Kirby.Handlebody.KnottedArc

/-!
# Isotopies across a 1-handle

The strands through a dotted unknot which nothing else meets run over a 1-handle, so in the
boundary of the handle the whole bundle can be moved across everything outside.  In the calculus of
Kirby diagrams this follows from births of cancelling pairs and slides: whatever route the bundle
takes, it may be drawn straight after the route is erased.  Strands in front of the bundle may go
behind it, a full twist of the bundle disappears, and a second dotted unknot slides off.

## Main results

* `FurtherNotions.KirbyHandles.ringAt_comp_family`: a bundle filling a dotted unknot leaves its route.
* `FurtherNotions.KirbyHandles.ringAt_comp_braiding`: strands pass from the front to the back.
* `FurtherNotions.KirbyHandles.ringAt_comp_bundleTwist`: full twists disappear.
* `FurtherNotions.KirbyHandles.ringAt_comp_ringAt`: a dotted unknot slides over another.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles

open Kirby Kirby.KirbyTangleCat

attribute [local instance] strandPairing

/-- A bundle which fills a dotted unknot leaves the route of a marked strand: the marked strand is
erased and the bundle runs straight up beside the rest. -/
theorem ringAt_comp_family {L M : KirbyTangleCat} {Φ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ M ⊗ A}
    (hΦ : IsArcFamily Φ) (A : KirbyTangleCat) :
    L ◁ ringAt A ≫ Φ A =
      ((ρ_ L).inv ≫ Φ (𝟙_ KirbyTangleCat) ≫ (ρ_ M).hom) ▷ A ≫ M ◁ ringAt A := by
  have hA : ∀ B : KirbyTangleCat, LoopTurn.bendAt (Φ strand) ▷ B ≫ (α_ M pair B).hom ≫
      M ◁ action B = Φ B := fun ⟨n⟩ => hΦ.familyLoop_eq n
  rw [← hA A, ← hA (𝟙_ KirbyTangleCat), whisker_exchange_assoc, action_unit]
  have h : (M ⊗ pair) ◁ ringAt A ≫ (α_ M pair A).hom ≫ M ◁ action A =
      (α_ M pair A).hom ≫ M ◁ (counitTangle ▷ A ≫ (λ_ A).hom ≫ ringAt A) := by
    rw [← ringAt_comp_action]
    monoidal
  rw [h]
  monoidal

/-- Other strands which wind once around a bundle filling a dotted unknot come free. -/
theorem ringAt_comp_monodromy (P A : KirbyTangleCat) :
    P ◁ ringAt A ≫ (β_ P A).hom ≫ (β_ A P).hom = P ◁ ringAt A := by
  refine (ringAt_comp_family (isArcFamily_monodromy true P) A).trans ?_
  change ((ρ_ P).inv ≫ ((β_ P (𝟙_ KirbyTangleCat)).hom ≫ (β_ (𝟙_ KirbyTangleCat) P).hom) ≫
    (ρ_ P).hom) ▷ A ≫ P ◁ ringAt A = _
  simp

/-- Strands which pass over a bundle filling a dotted unknot may pass under it. -/
theorem ringAt_comp_braiding (P A : KirbyTangleCat) :
    P ◁ ringAt A ≫ (β_ P A).hom = P ◁ ringAt A ≫ (β_ A P).inv := by
  rw [← cancel_mono (β_ A P).hom, Category.assoc, Category.assoc, ringAt_comp_monodromy,
    Iso.inv_hom_id, Category.comp_id]

/-- A full twist of a bundle which fills a dotted unknot disappears, the ball at the foot of the
handle being turned once. -/
theorem ringAt_comp_bundleTwist (b : Bool) (A : KirbyTangleCat) :
    ringAt A ≫ bundleTwist b A = ringAt A := by
  have h := ringAt_comp_family (isArcFamily_bundleTwist b) A
  rw [bundleTwist_unit, ← MonoidalCategory.whiskerLeft_comp] at h
  rw [← cancel_epi (λ_ A).hom, ← leftUnitor_naturality, h, ← leftUnitor_naturality]
  simp

/-- A dotted unknot around a bundle and further strands slides off the bundle over a dotted unknot
which the bundle fills. -/
theorem ringAt_comp_ringAt (P A : KirbyTangleCat) :
    P ◁ ringAt A ≫ ringAt (P ⊗ A) = (ringAt P ⊗ₘ ringAt A) := by
  have h := ringAt_comp_family (isArcFamily_ring (𝟙_ KirbyTangleCat) P) A
  rw [ringAt_conj (ρ_ P) _ (rightUnitor_eq P)] at h
  calc _ = (λ_ P).inv ▷ A ≫ ((𝟙_ KirbyTangleCat ⊗ P) ◁ ringAt A ≫
        (α_ (𝟙_ KirbyTangleCat) P A).hom ≫ 𝟙_ KirbyTangleCat ◁ ringAt (P ⊗ A) ≫
          (α_ (𝟙_ KirbyTangleCat) P A).inv) ≫ (λ_ P).hom ▷ A := by monoidal
    _ = _ := by
        rw [h, tensorHom_def]
        monoidal

end FurtherNotions.KirbyHandles
