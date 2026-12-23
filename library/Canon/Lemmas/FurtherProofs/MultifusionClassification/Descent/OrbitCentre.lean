import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Change
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Duals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Evaluation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.ReflectCentre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.ReflectMultifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FiniteComponents

/-!
# Coherent sections over the orbits are multifusion

Let `D` be an equivariant family of multifusion 2-categories with centre `sVect` over a free model
of the fibre functors of `E`. Its coherent sections over the orbits of the parity are a multifusion
2-category with centre `E`.

## Main definitions

* `orbitCentred P D hD`: this multifusion 2-category.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open CoherentSections TwoDiagram

/-- The duals of a linear Gray category with its products. -/
theorem hasDuals_toBox {k : Type*} [Field k] {ι : Type} {D : LinearGrayCat k ι} (h : D.HasDuals) :
    (GrayCategories.toBox D).toGrayCat.HasDuals := fun x => by
  let Φ : D ⟶ (GrayCategories.toBox D).toGrayCat :=
    GrayCategories.functorOfBox (GrayCategories.boxHom (𝟙 D))
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := h x
  exact ⟨⟨y, isDualPair_map Φ hy⟩, y', isDualPair_map Φ hy'⟩

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E) (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))
  [IsMultifusion k E] [IsAlgClosed k] [CharZero k]
  [Finite (ConnectedComponents P.Obj)] [Finite (ConnectedComponents (Orbits P.parity))]

theorem hasBaseChanges_orbitSections : HasBaseChanges (orbitSections P D hD) := fun t => by
  obtain ⟨a, -⟩ := P.contracts t
  have := a.hom.isMonoidal
  exact ⟨D.obj a.left, _, (isBaseChange_orbitValue P D hD a.left).change a.hom.iso⟩

theorem isMultifusion_orbitSections : (orbitSections P D hD).toGrayCat.IsMultifusion := by
  have h := isFiniteSemisimpleTwoCategory_orbitFamily P D hD
  have h' (p) {i j : Fin 1} {a b : ((orbitFamily P D hD).obj p).toGrayCat.hom i j} (f : a ⟶ b) :
      Bicategory.HasAdjoints f := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact (h p).hasAdjoints f
  refine (hasBaseChanges_orbitSections P D hD).isMultifusion (fun x y => ⟨?_, ?_⟩) (fun f => ?_)
    ?_ ?_ ?_
  · exact Section.hasFiniteBiproducts _ x y fun p =>
      ((h p).isFiniteSemisimple _ _).1.toHasFiniteBiproducts
  · exact Section.isIdempotentComplete _ x y fun p =>
      ((h p).isFiniteSemisimple _ _).1.toIsIdempotentComplete
  · exact Section.hasAdjoints _ f fun p => (h p).hasAdjoints _
  · exact hasFiniteDirectSums _ fun p => (h p).hasFiniteDirectSums
  · exact separableMonadsSplit _ (fun p x y =>
      ((h p).isFiniteSemisimple x y).1.toIsIdempotentComplete) fun p => (h p).separableMonadsSplit
  · exact GrayDiagram.hasDuals (centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD))
      (fun p => hasDuals_toBox (D.obj p.as).isMultifusion.hasDuals) h'

/-- The multifusion 2-category with centre `E` of coherent sections over the orbits. -/
def orbitCentred : Centred k E where
  toCentralCat := orbitSections P D hD
  isMultifusion := isMultifusion_orbitSections P D hD
  isEquivalence_lift := (hasBaseChanges_orbitSections P D hD).isEquivalence_lift
    (isMultifusion_orbitSections P D hD)

end FurtherProofs.MultifusionClassification
