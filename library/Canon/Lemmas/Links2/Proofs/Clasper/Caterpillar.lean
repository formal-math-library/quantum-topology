/-
The caterpillars of the proofs are linear tree claspers.
-/
import Canon.Lemmas.Links2.Proofs.Clasper.CaterpillarEnds

/-!
# Caterpillars

The proofs use one flat tree clasper with `m` nodes in a row for every `m`, the caterpillar.  It is
a linear tree clasper in the official sense.

## Main results

* `Published2.Links.Caterpillar.isLinear_caterpillar` -/

open Clasper

namespace Published2.Links.Caterpillar

variable (m : ℕ) {nl nr : ℕ} (h : nl + nr = 1)

/-- The caterpillar of the proofs is an official tree clasper. -/
theorem isTree_caterpillar : (caterpillar m h).IsTree :=
  CaterpillarEnds.isTree_of_isAtlas (isAtlas_hexLattice ∅ (catEnds m h) (catDir m) (catRe m)
    (catIm m) (isHexLayout_caterpillar m h) (fun _ _ _ => id) (fun _ _ _ => id)
    fun _ => ⟨∅, by simp, by simp⟩)

/-- **Caterpillars are linear.**  For every number `m` of nodes and both kinds of roots, the flat
clasper `Clasper.caterpillar` of the proofs is a linear tree clasper in the official sense, with `m`
nodes. -/
theorem isLinear_caterpillar :
    Published2.TreeClasper.IsLinear (.mk (caterpillar m h) (isTree_caterpillar m h)) :=
  CaterpillarEnds.isLinear_of_isAtlas (isAtlas_hexLattice ∅ (catEnds m h) (catDir m) (catRe m)
    (catIm m) (isHexLayout_caterpillar m h) (fun _ _ _ => id) (fun _ _ _ => id)
    fun _ => ⟨∅, by simp, by simp⟩)

end Published2.Links.Caterpillar
