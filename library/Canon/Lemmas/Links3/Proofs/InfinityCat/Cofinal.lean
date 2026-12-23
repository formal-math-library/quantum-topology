import Canon.Bridge.Proofs.Export.Higher.Cofinal

/-!
# Right fibrations and cofinal maps

`SSet.IsRightFibration_o` and `SSet.IsCofinal` are the official right fibrations and cofinal maps
`InfinityCat.IsRightFibration` and `InfinityCat.IsCofinal`: the one lifts against horns through
Mathlib's lifting property, the other asks for a weak equivalence of the Kan complexes of sections
in place of a homotopy equivalence.
-/

universe u

namespace Published3.Links

variable {S T : SSet.{u}}

/-- **Right fibrations.** The two notions agree for every map of simplicial sets. -/
theorem isRightFibration_iff (q : S ⟶ T) :
    InfinityCat.IsRightFibration q ↔ SSet.IsRightFibration_o q :=
  Export.isRightFibration_iff_o q

/-- **Cofinal maps.** The two notions agree for every map of simplicial sets. -/
theorem isCofinal_iff (p : S ⟶ T) : InfinityCat.IsCofinal p ↔ SSet.IsCofinal p :=
  Export.isCofinal_iff_o p

end Published3.Links
