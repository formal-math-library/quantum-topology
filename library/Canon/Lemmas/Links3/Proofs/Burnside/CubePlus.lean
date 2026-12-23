import Canon.Bridge.Proofs.LinkHomology.Realization

/-!
# The enlarged cube

A proof of the library records the enlarged cube `2^n_+` as a partially ordered set; officially it
is a category with at most one morphism between two objects.

## Main results

* `Published3.Links.CubePlus.le'_iff_nonempty_unique_hom`: the order is the existence of a morphism.
-/

open CategoryTheory

namespace Published3.Links.CubePlus

variable {n : ℕ}

/-- **The enlarged cube.** The objects correspond, by `Burnside.CubePlus.ofPoset_bijective`, and `a`
is below `b` exactly when there is a morphism from `b` to `a`, which is then the only one. -/
theorem le'_iff_nonempty_unique_hom (a b : Canon.LinkHomology.CubePlus n) :
    Canon.LinkHomology.CubePlus.LE' a b ↔
      Nonempty (Unique (Burnside.CubePlus.ofPoset b ⟶ Burnside.CubePlus.ofPoset a)) :=
  ⟨fun h => ⟨⟨⟨Burnside.CubePlus.homOfPoset h⟩, fun _ => Subsingleton.elim _ _⟩⟩,
    fun ⟨h⟩ => Burnside.CubePlus.le_of_hom h.default⟩

end Published3.Links.CubePlus
