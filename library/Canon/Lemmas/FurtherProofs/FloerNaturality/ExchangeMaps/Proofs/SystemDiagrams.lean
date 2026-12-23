/-
The pointed diagram of two systems of circles.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Diagrams of two systems

Two crossing systems of circles on a closed Riemann surface, off one point, are a pointed diagram.

## Main definitions

* `FurtherProofs.FloerNaturality.systemDiagram`.
-/

open Set HeegaardFloer FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {w : S}
  {a b : Fin n → Circle → S}

/-- The pointed diagram of two crossing systems of circles on a closed Riemann surface. -/
abbrev systemDiagram (hS : Surface.IsOfType S n 0 0) (hn : 0 < n) (ha : MOV.IsSystem {w} a)
    (hb : MOV.IsSystem {w} b) (hx : CurveFamily.Crosses a b) : PointedDiagram where
  genus := n
  k := 1
  d := n
  d_add_one := rfl
  d_pos := hn
  Surface := S
  nonemptySurface := ⟨w⟩
  isOfType := hS
  lower := a
  upper := b
  w _ := w
  lower_isSmoothEmbedding := ha.isSmoothEmbedding
  upper_isSmoothEmbedding := hb.isSmoothEmbedding
  lower_disjoint := ha.disjoint
  upper_disjoint := hb.disjoint
  transverse := hx
  w_injective := Function.injective_of_subsingleton _
  w_notMem _ := by
    rintro (h | h)
    all_goals
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [disjoint_left.1 (ha.disjoint_avoid i) hi rfl,
      disjoint_left.1 (hb.disjoint_avoid i) hi rfl]
  lower_component _ hp := ⟨0, ha.isPreconnected_compl.subset_connectedComponentIn hp Subset.rfl
    fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (ha.disjoint_avoid i) hi rfl, fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hp := ⟨0, hb.isPreconnected_compl.subset_connectedComponentIn hp Subset.rfl
    fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hb.disjoint_avoid i) hi rfl, fun _ _ => Subsingleton.elim _ _⟩

end FurtherProofs.FloerNaturality
