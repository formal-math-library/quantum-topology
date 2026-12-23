/-
Rigidity inside a disc from rigidity in a larger disc after an insertion outside it.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Carried

/-!
# Rigidity after an insertion outside

A move outside a disc inserts crossings next to it.  The pieces of a tangle map in the disc then
make a tangle map of the larger disc that takes in some of the new crossings, with the same power
as root value, and the two commute with the maps of the move.  Only that the move can be undone at
the source is used: at the target any chain map that commutes will do.

## Main results

* `FloerLinks.TangleMaps.IsRigidAt.of_insertion`: **rigidity after an insertion outside.**
-/

noncomputable section

open CategoryTheory GlFoam FoamCat

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D₀ D₀' : DrawnDiagram} {d : ℤ} {U V : Set (ℝ × ℝ)} {m n : ℕ}

/-- **Rigidity after an insertion outside.**  The map `s` undoes the insertion at the source and
`s'` is any map at the target with which the tangle maps in `U` commute, as tangle maps in `V` of
the same power. -/
theorem IsRigidAt.of_insertion {s : GradedChainMap N D₀ D 0} {s' : GradedChainMap N D₀' D' 0}
    (hepi : Epi (FoamKom.homMk (X := ⟨D₀⟩) (Y := ⟨D⟩) s))
    (hnat : ∀ (p : ℤ) (f : GradedChainMap N D D' d), IsTangleMap U m f → IsRootNormal p f →
      ∃ g : GradedChainMap N D₀ D₀' d, IsTangleMap V n g ∧ IsRootNormal p g ∧
        FoamKom.IsHomotopic (FoamKom.compose g s') (FoamKom.compose s f))
    (h : IsRigidAt N D₀ D₀' V n d) : IsRigidAt N D D' U m d := by
  intro p f g hf hg hfp hgp
  obtain ⟨f₀, hf₀, hf₀p, hfc⟩ := hnat p f hf hfp
  obtain ⟨g₀, hg₀, hg₀p, hgc⟩ := hnat p g hg hgp
  have key : FoamKom.IsHomotopic (FoamKom.compose s f) (FoamKom.compose s g) :=
    (hfc.symm.trans ((h p f₀ g₀ hf₀ hg₀ hf₀p hg₀p).compose_right s')).trans hgc
  have e := (FoamKom.homMk_eq_iff (X := ⟨D₀⟩) (Y := ⟨D'⟩)).2 key
  rw [FoamKom.homMk_compose (X := ⟨D₀⟩) (Y := ⟨D⟩) (Z := ⟨D'⟩),
    FoamKom.homMk_compose (X := ⟨D₀⟩) (Y := ⟨D⟩) (Z := ⟨D'⟩), cancel_epi] at e
  exact (FoamKom.homMk_eq_iff (X := ⟨D⟩) (Y := ⟨D'⟩)).1 e

end FloerLinks.TangleMaps

end
