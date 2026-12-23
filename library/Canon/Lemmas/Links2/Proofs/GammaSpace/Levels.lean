import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Reduced
import Canon.Published2.GammaSpace.Levels

/-!
# The levels of the spectrum of a Γ-space

The proofs on invertible field theories identify the level `n` of the spectrum of a Γ-space `A` with
the diagonal of the reduced Γ-space of `A` at the simplicial sphere `S^n`.  When `A⟨0⟩` is a point,
this is the official isomorphism with `A(S^n)`, followed by the map of `A` to its reduced Γ-space.

## Main results

* `Published2.Links.GammaSpace.levelIso_comp_deloopingLevelIso`: the two isomorphisms agree.
-/

open CategoryTheory CobordismProgram HigherCat

namespace Published2.Links.GammaSpace

/-- The isomorphisms of the levels agree for every Γ-space `A` whose value at `⟨0⟩` is a point: the
official one from `A(S^n)` to the level `n`, followed by that of the proofs, is the map of values at
`S^n` induced by the map from `A` to its reduced Γ-space. -/
theorem levelIso_comp_deloopingLevelIso (A : SegalGamma ⥤ SSet.{0})
    (h : Limits.IsTerminal (A.obj (0 : ℕ))) (n : ℕ) :
    (GammaSpace.levelIso A h n).hom ≫ (deloopingLevelIso A n).hom =
      (GammaSpace.value.map (Segal.toReduced A)).app (GammaSpace.sphere n) :=
  rfl

end Published2.Links.GammaSpace
