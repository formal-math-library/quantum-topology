import Canon.InfinityCat.SiftedColimit
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique

/-!
# Sifted colimits are unique

In every quasi-category two sifted colimits of one diagram, or of two equivalent diagrams, are
equivalent vertices.

## Main results

* `nonempty_iso_of_isSiftedColimit`: sifted colimits are unique up to equivalence.
-/

namespace FoundationalLemmas.SiftedColimit

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Opposite

universe u

open MapEdge (mapVertex)

/-- Sifted colimits of diagrams that are isomorphic in the homotopy category of diagrams are
isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isSiftedColimit_of_iso {K C : SSet.{u}} [Quasicategory C] {p p' : K ⟶ C}
    {x y : C _⦋0⦌} (hx : IsSiftedColimit p x) (hy : IsSiftedColimit p' y)
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom K C))
        (mapVertex p) ≅ Truncated.HomotopyCategory.mk (mapVertex p')) :
    Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ≅
      Truncated.HomotopyCategory.mk y) := by
  obtain ⟨-, h, h₀, hh⟩ := hx
  obtain ⟨-, h', h₀', hh'⟩ := hy
  exact hh.nonempty_iso_of_isIso hh' h₀ h₀' m

/-- Two sifted colimits of one diagram in a quasi-category are equivalent vertices. -/
theorem nonempty_iso_of_isSiftedColimit {K C : SSet.{u}} [Quasicategory C] {p : K ⟶ C}
    {x y : C _⦋0⦌} (hx : IsSiftedColimit p x) (hy : IsSiftedColimit p y) :
    Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ≅
      Truncated.HomotopyCategory.mk y) :=
  nonempty_iso_of_isSiftedColimit_of_iso hx hy (Iso.refl _)

end FoundationalLemmas.SiftedColimit
