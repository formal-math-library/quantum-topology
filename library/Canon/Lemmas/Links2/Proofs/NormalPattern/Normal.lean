import Canon.Bridge.Proofs.SmithConjecture.Engine.Location
import Canon.Lemmas.Links2.Proofs.NormalPattern.Pattern

/-!
# Patterns without returning arcs are normal

The proof of the Smith conjecture calls a pattern without returns when none of its arcs joins two
points of one edge. These are the normal patterns.

## Main results

* `Published2.Links.NormalPattern.hasNoReturn_iff`
-/

open SmithConjecture.Engine

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V}

/-- **Normal patterns agree.** No arc of a pattern on a complex of tetrahedra joins two points of
one edge exactly when the pattern of arcs with the same points and arcs is normal: each of its arcs
joins two different sides of its triangle. -/
theorem hasNoReturn_iff (P : K.Pattern) : HasNoReturn P ↔ (toArcPattern P).IsNormal :=
  forall₂_congr fun _ _ => ⟨fun h hr => partner_toArcPattern (isRimPoint_iff.1 hr) ▸
    h (isRimPoint_iff.1 hr), fun h hi => partner_toArcPattern hi ▸ h (isRimPoint_iff.2 hi)⟩

end Published2.Links.NormalPattern
