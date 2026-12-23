import Canon.Lemmas.ChordDiagram.DrinfeldKohnoEnveloping
import Canon.Published3.ChordDiagram.HorizontalComul
import Canon.Published3.ChordDiagram.HorizontalEnveloping

/-!
# Horizontal chord diagrams as an enveloping algebra, twice

The identification of the universal enveloping algebra of the Drinfeld–Kohno Lie algebra with the
algebra of horizontal chord diagrams, its extension to the completions, and the comultiplication
that it gives are the official ones.

## Main results

* `Published3.Links.DrinfeldKohno.toChords_eq`: the maps of the Lie algebra are equal.
* `Published3.Links.DrinfeldKohno.chordsEquiv_eq`: the isomorphisms of algebras are equal.
* `Published3.Links.DrinfeldKohno.envelopingEquiv_eq`: the isomorphisms of completions are equal.
* `Published3.Links.DrinfeldKohno.chordsComul_eq`: the comultiplications are equal.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

namespace Published3.Links.DrinfeldKohno

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The maps from the Drinfeld–Kohno Lie algebra to the horizontal chord diagrams are equal. -/
theorem toChords_eq : toChords R n = Published3.DrinfeldKohno.toHorizontal R n :=
  lieHom_ext R fun i j h => (toChords_gen R i j h).trans
    (Published3.DrinfeldKohno.toHorizontal_genChord R n (Chord.mk i j h)).symm

/-- The isomorphisms from the universal enveloping algebra of the Drinfeld–Kohno Lie algebra to the
algebra of horizontal chord diagrams are equal. -/
theorem chordsEquiv_eq : chordsEquiv R n = Published3.DrinfeldKohno.envelopingEquiv R n :=
  AlgEquiv.ext fun u => by
    change UniversalEnvelopingAlgebra.lift R (toChords R n) u = _
    rw [toChords_eq]
    rfl

/-- The isomorphisms from the completed universal enveloping algebra of the Drinfeld–Kohno Lie
algebra to the completed algebra of horizontal chord diagrams are equal. -/
theorem envelopingEquiv_eq : envelopingEquiv R n = Published3.DrinfeldKohno.completedEquiv R n :=
  AlgEquiv.ext fun u => GradedCompletion.ext fun d => by
    rw [component_envelopingEquiv, chordsEquiv_eq]
    exact (GradedCompletion.component_map (Published3.DrinfeldKohno.envelopingEquiv R n).toAlgHom
      (fun d _ h => (Published3.DrinfeldKohno.map_envelopingPart R n d).le
        (Submodule.mem_map_of_mem h)) d u).symm

/-- The comultiplications of the algebra of horizontal chord diagrams are equal. -/
theorem chordsComul_eq : chordsComul R n = horizontalComul R n :=
  HorizontalAlgebra.algHom_ext fun c => by
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    exact (chordsComul_chord i j h).trans (HorizontalAlgebra.liftAdd_ι (k := R)
      Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight _ (Chord.mk i j h)).symm

end Published3.Links.DrinfeldKohno
