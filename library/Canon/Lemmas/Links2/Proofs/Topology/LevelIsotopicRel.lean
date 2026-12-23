/-
Isotopy to the identity relative to a set: the version of the proofs is the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Published2.LevelIsotopy

/-!
# Isotopy to the identity relative to a set

In the proofs a homeomorphism of a space is isotopic to the identity relative to a subset if a
level-preserving homeomorphism of the cylinder that fixes the points over the subset is the identity
at the bottom and the homeomorphism at the top. This is the official isotopy relative to the subset,
from the identity to the homeomorphism, for every space and every subset.

## Main results

* `Published2.Links.Topology.isIsotopicToIdRel_iff_levelIsotopicRel`
-/

namespace Published2.Links.Topology

variable {X : Type*} [TopologicalSpace X]

/-- A homeomorphism is isotopic to the identity relative to a set in the sense of the proofs exactly
when it is so in the official sense. -/
theorem isIsotopicToIdRel_iff_levelIsotopicRel (A : Set X) (f : X ≃ₜ X) :
    Canon.IsIsotopicToIdRel A f ↔ LevelIsotopicRel A (Homeomorph.refl X) f := by
  constructor
  · rintro ⟨F, h, h0, h1, hA⟩
    have e : (fun p : unitInterval × X => (p.1, (F (p.1, p.2)).2)) = F :=
      funext fun p => Prod.ext (h p).symm rfl
    exact ⟨fun t x => (F (t, x)).2, e ▸ F.isHomeomorph, funext fun x => congrArg Prod.snd (h0 x),
      funext fun x => congrArg Prod.snd (h1 x), fun t x hx => congrArg Prod.snd (hA t x hx)⟩
  · rintro ⟨h, hh, h0, h1, hA⟩
    exact ⟨hh.homeomorph, fun _ => rfl, fun x => congrArg (Prod.mk 0) (congrFun h0 x),
      fun x => congrArg (Prod.mk 1) (congrFun h1 x), fun t x hx => congrArg (Prod.mk t) (hA t hx)⟩

end Published2.Links.Topology
