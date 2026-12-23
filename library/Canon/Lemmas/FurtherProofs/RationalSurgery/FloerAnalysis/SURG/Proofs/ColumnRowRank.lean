/-
The column and the row of the knot complex of a diagram of a knot in the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge

/-!
# The column and the row of a knot complex of the three-sphere

On a doubly pointed diagram of a knot in the three-sphere the column of the full knot complex is
the hat complex of the diagram with the basepoint `w`, and the row is that of the diagram with
the basepoint `z`.  Both are diagrams of the three-sphere with one basepoint, so for a generic
path both subquotients have rank one, given invariance along moves and moves connecting diagrams.

## Main definitions

* `FloerAnalysis.Surgery.secondPointed`: the diagram with the second basepoint as basepoint.
-/

open Set Function HeegaardFloer Finsupp
open scoped Manifold ContDiff ENNReal
open Metric (sphere)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

section SecondPointed

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} {z : Fin D.k → D.Surface}
  {K : Knot.Link (𝓡 3) M 1}

/-- The second basepoints of a diagram of a knot satisfy what is asked of the first. -/
theorem secondPointed_fields (h : D.IsKnotDiagramOf o z K) :
    Injective z ∧ (∀ m, z m ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) ∧
      (∀ p ∉ ⋃ i, range (D.lower i),
        ∃! m, z m ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ p) ∧
      ∀ p ∉ ⋃ j, range (D.upper j),
        ∃! m, z m ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ p := by
  obtain ⟨H₁, H₂, ι, hc, hK⟩ := h
  have hcast : Surjective (Fin.cast D.genus_add_k_sub_one) :=
    (finCongr D.genus_add_k_sub_one).surjective
  let Z := PointedDiagram.ofComplex (a := fun i => D.lower (Fin.cast D.genus_add_k_sub_one i))
    (b := fun i => D.upper (Fin.cast D.genus_add_k_sub_one i)) (w' := z)
    ({ hc with isPointed := hK.isPointed.2 } :
      HeegaardFloer.IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ z) ι)
    (D.genus_add_k_sub_one ▸ D.d_pos) (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl
  have hl : (⋃ i, range (D.lower (Fin.cast D.genus_add_k_sub_one i))) = ⋃ i, range (D.lower i) :=
    hcast.iUnion_comp fun i => range (D.lower i)
  have hu : (⋃ i, range (D.upper (Fin.cast D.genus_add_k_sub_one i))) = ⋃ i, range (D.upper i) :=
    hcast.iUnion_comp fun i => range (D.upper i)
  exact ⟨Z.w_injective, hl ▸ hu ▸ Z.w_notMem, hl ▸ Z.lower_component, hu ▸ Z.upper_component⟩

/-- A doubly pointed diagram of a knot with its second basepoints as basepoints. -/
@[reducible] def secondPointed (h : D.IsKnotDiagramOf o z K) : PointedDiagram :=
  { D with
    w := z
    w_injective := (secondPointed_fields h).1
    w_notMem := (secondPointed_fields h).2.1
    lower_component := (secondPointed_fields h).2.2.1
    upper_component := (secondPointed_fields h).2.2.2 }

end SecondPointed

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
