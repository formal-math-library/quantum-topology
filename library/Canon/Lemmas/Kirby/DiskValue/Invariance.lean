/-
The value of a Kirby tangle is invariant under 2-deformations.
-/
import Canon.Lemmas.Kirby.DiskValue.PairValue
import Canon.Lemmas.Kirby.DiskValue.PushValue
import Canon.Lemmas.Kirby.DiskValue.SlideValue
import Canon.Lemmas.Kirby.DiskValue.Uniqueness

/-!
# The value of a Kirby tangle is invariant

Kirby tangles in the box have the same value if they are joined by 2-deformations: isotopies, pushes
of strands through disks, slides, and pairs of a dotted circle and a strand that are created or
removed.

## Main results

* `Kirby.CubeTangle.TwoEquivalent.hasVal_iff`: the value is invariant under 2-deformations.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyValue

noncomputable section

namespace Kirby

open DiskValue

attribute [local instance] KirbyValue.rightRigidCategory

/-- **The value is invariant under 2-deformations**: 2-equivalent Kirby tangles in the box have the
same value in the category of Kirby tangles. -/
theorem CubeTangle.TwoEquivalent.hasVal_iff {X Y : Finset ℝ} {K K' : CubeTangle X Y}
    (h : K.TwoEquivalent K') {N k l : ℕ} {v : KirbyTangleCat.mk k ⟶ .mk l} :
    HasVal (handles KirbyValue.isRibbon_twist kirbyRings N) K.toKirbyTangle.toFramedTangleB K.disks
      v ↔ HasVal (handles KirbyValue.isRibbon_twist kirbyRings N)
        K'.toKirbyTangle.toFramedTangleB K'.disks v := by
  obtain ⟨f, hf, hf'⟩ : ∃ f, HasArrow (handles KirbyValue.isRibbon_twist kirbyRings N)
      K.toKirbyTangle.toFramedTangleB K.disks f ∧ HasArrow _ K'.toKirbyTangle.toFramedTangleB
        K'.disks f := by
    induction h with
    | rel K K' h =>
      obtain ⟨f, hf⟩ := K'.exists_hasArrow (handles KirbyValue.isRibbon_twist kirbyRings N)
      rcases h with h | h | h | h
      exacts [⟨f, h.hasArrow hf, hf⟩, h.exists_hasArrow _, ⟨f, .of_isPair h hf, hf⟩,
        h.exists_hasArrow]
    | refl K => simpa using K.exists_hasArrow _
    | symm K K' _ ih =>
      obtain ⟨f, hf, hf'⟩ := ih
      exact ⟨f, hf', hf⟩
    | trans K K' K'' _ _ ih ih' =>
      obtain ⟨f, hf, hf'⟩ := ih
      obtain ⟨g, hg, hg'⟩ := ih'
      exact ⟨f, hf, hf'.unique hg ▸ hg'⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rwa [hf.unique h] at hf'
  · rwa [hf'.unique h] at hf

end Kirby

end
