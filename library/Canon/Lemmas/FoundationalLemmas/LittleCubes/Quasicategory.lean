import Canon.AlgebraicTopology.Quasicategory.Operad.Btop
import Canon.InfinityCat.LittleCubesOperad
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The coherent nerve of the category of operators of little cubes is a quasicategory

The mapping objects of the simplicial category underlying a topological category are singular
simplicial sets, hence Kan complexes, so its coherent nerve is a quasicategory.  This applies to
`Operad.LittleCubesTensor k`, whose cubes are given by their corners, and to
`InfinityCat.CubeFam k`, whose cubes are given by their coefficients.

## Main results

* `FoundationalLemmas.LittleCubes.quasicategory_topCoherentNerve`: the coherent nerve of a
  topological category is a quasicategory.
* `FoundationalLemmas.LittleCubes.quasicategory_littleCubesTensor` and
  `FoundationalLemmas.LittleCubes.quasicategory_littleCubesOperad`: both models of `E_k^⊗`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory SSet

namespace FoundationalLemmas.LittleCubes

/-- The mapping objects of the simplicial category of a topological category are Kan complexes:
they are singular simplicial sets. -/
theorem kanComplex_sHom_transport (C : Type u) [EnrichedCategory TopCat.{v} C]
    (X Y : ForgetEnrichment SSet.{v} (TransportEnrichment TopCat.toSSet.{v} C)) :
    KanComplex (sHom X Y) :=
  TopCat.kanComplex_toSSet_obj _

/-- The coherent nerve of a topological category is a quasicategory. -/
theorem quasicategory_topCoherentNerve (C : Type u) [EnrichedCategory TopCat.{v} C] :
    Quasicategory (topCoherentNerve C) :=
  have := kanComplex_sHom_transport C
  CoherentNerve.quasicategory_simplicialNerve

/-- The coherent nerve of the topological category `tE_k^⊗`, with cubes given by their corners,
is a quasicategory. -/
theorem quasicategory_littleCubesTensor (k : ℕ) :
    Quasicategory (topCoherentNerve (Operad.LittleCubesTensor k)) :=
  quasicategory_topCoherentNerve _

/-- The simplicial set `E_k^⊗` of little cubes given by their coefficients is a
quasicategory. -/
theorem quasicategory_littleCubesOperad (k : ℕ) :
    Quasicategory (InfinityCat.LittleCubesOperad k) :=
  have : ∀ X Y : InfinityCat.CubeFam k, KanComplex (sHom X Y) :=
    fun X Y => TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Y))
  CoherentNerve.quasicategory_simplicialNerve

end FoundationalLemmas.LittleCubes
