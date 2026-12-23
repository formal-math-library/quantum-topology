/-
Doubles of discs with holes are standard surfaces.
-/
import Canon.Lemmas.Links2.Proofs.StandardSurface.RoundedHandlebody
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Systems
import Canon.Published2.StandardSurface

/-!
# Doubles of discs with holes are standard surfaces

The proofs take for a closed surface of genus `g` the double of a round disc with `g` round holes, a
surface in space.  With either orientation it is the official standard surface of genus `g`, up to a
diffeomorphism.

## Main results

* `Published2.Links.HoledDisc.exists_diffeomorph_standardSurface`: the diffeomorphism.
-/

open scoped Manifold ContDiff

namespace Published2.Links.HoledDisc

/-- **Doubles of discs with holes**: with any orientation, the double of a disc with `g` holes is
diffeomorphic to the standard closed oriented surface of genus `g`. -/
theorem exists_diffeomorph_standardSurface {g : ℕ} (D : Canon.HoledDisc g)
    (o : Manifold.Orientation (𝓡 2) D.Surface) :
    ∃ e : D.Surface ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface g).carrier,
      o.Preserves (standardSurface g).orientation e := by
  let S : Canon.ClosedOrientedManifold 2 := { carrier := D.Surface, orientation := o.toOther }
  have : ConnectedSpace S.carrier := D.connectedSpace_surface
  obtain ⟨e, he⟩ := Canon.CutVertex.exists_diffeomorph_standardSurface (S := S)
    (D.highVertex o.toOther)
  obtain ⟨d, hd⟩ := StandardSurface.exists_diffeomorph_standard g
  exact ⟨e.trans d, (o.preserves_toOther_iff _ _).1
    (hd.comp he (d.mdifferentiable (by simp)) (e.mdifferentiable (by simp)))⟩

end Published2.Links.HoledDisc
