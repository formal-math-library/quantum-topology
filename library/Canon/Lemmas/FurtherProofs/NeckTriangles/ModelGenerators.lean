/-
The generators of a stabilised multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelCorners

/-!
# The generators of the model

A generator of the model of a stabilised multi-diagram is glued from a generator of the
multi-diagram and a crossing of the two circles of the torus, in one way.

## Main definition

* `FurtherProofs.NeckTriangles.overGenerator`: the generator over a generator and a crossing.

## Main results

* `FurtherProofs.NeckTriangles.exists_eq_overGenerator`: all generators are of this form.
* `FurtherProofs.NeckTriangles.overGenerator_inj`: in one way.
-/

open Set Metric SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {n : ℕ} {D : MultiDiagram n} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- The old generators of two families, glued to the crossings of two circles of the torus, are the
common points of the tori of the model. -/
theorem torus_inter_modelMultiDiagram (i j : Fin n) :
    torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve i) ∩
        torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve j) =
      gluePoint (oldMap c) '' ((torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j)) ×ˢ
        (newMap c '' (range (δ i) ∩ range (δ j)))) := by
  have hinj : InjOn (newMap c) (range (δ i) ∪ range (δ j)) := (newMap c).injOn.mono (by
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> rw [newMap_source c hc]
    exacts [notMem_small_disc torusCoordinates (hδ.notMem i t),
      notMem_small_disc torusCoordinates (hδ.notMem j t)])
  have hsrc : ∀ i k, range (D.curve i k) ⊆ (oldPiece c).source := fun i k =>
    range_subset_iff.2 fun t => mem_oldPiece_source c hc ((curve_notMem_coord_source hdis).1 i k t)
  have he : ∀ i, torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve i) =
      torus (S := ModelSurface c) (d := D.d + 1)
        (Fin.cons (newMap c '' range (δ i)) fun k => oldPiece c '' range (D.curve i k)) := fun i =>
    (congrArg _ (range_comp_modelMultiDiagram hc hdis hδ i)).trans (torus_snoc _ _)
  rw [hinj.image_inter subset_union_left subset_union_right]
  refine (congrArg₂ (· ∩ ·) (he i) (he j)).trans (torus_cons_inter_prod (e := oldPiece c)
    (W := newMap c '' (range (δ i) ∪ range (δ j))) ?_ (hsrc i) (hsrc j)
    (image_mono subset_union_left) (image_mono subset_union_right))
  refine disjoint_left.2 fun y hy hy' => ?_
  rw [← (oldPiece c).right_inv hy] at hy'
  exact oldMap_notMem_newMap_image c (oldPiece_source_subset c ((oldPiece c).map_target hy))
    (disjoint_union_right.2 ⟨disjoint_right.2 (forall_mem_range.2 (hδ.notMem i)),
      disjoint_right.2 (forall_mem_range.2 (hδ.notMem j))⟩) hc hy'

variable {i j : Fin n}

/-- The generator of the model glued from a generator and a crossing of two circles. -/
def overGenerator (x : D.Generator i j) {p : AngleTorus} (hp : p ∈ range (δ i) ∩ range (δ j)) :
    (modelMultiDiagram D c hc hdis hδ).Generator i j :=
  ⟨gluePoint (oldMap c) (x.1, newMap c p),
    (torus_inter_modelMultiDiagram hc hdis hδ i j).symm ▸ ⟨_, ⟨x.2, mem_image_of_mem _ hp⟩, rfl⟩⟩

/-- **Every generator of the model** is glued from a generator and a crossing of two circles. -/
theorem exists_eq_overGenerator (x' : (modelMultiDiagram D c hc hdis hδ).Generator i j) :
    ∃ (x : D.Generator i j) (p : AngleTorus) (hp : p ∈ range (δ i) ∩ range (δ j)),
      x' = overGenerator hc hdis hδ x hp := by
  obtain ⟨⟨x, _⟩, ⟨hx, p, hp, rfl⟩, he⟩ :=
    (torus_inter_modelMultiDiagram hc hdis hδ i j).subset x'.2
  exact ⟨⟨x, hx⟩, p, hp, Subtype.ext he.symm⟩

/-- **The parts of a generator of the model** are determined by it. -/
theorem overGenerator_inj {x y : D.Generator i j} {p q : AngleTorus}
    {hp : p ∈ range (δ i) ∩ range (δ j)} {hq : q ∈ range (δ i) ∩ range (δ j)}
    (h : overGenerator hc hdis hδ x hp = overGenerator hc hdis hδ y hq) : x = y ∧ p = q := by
  have hpiece : ∀ (x : D.Generator i j) (p : AngleTorus), p ∈ range (δ i) ∩ range (δ j) →
      (x.1, newMap c p) ∈ piece D.d (oldPiece c) (newMap c '' range (δ i)) := fun x p hp =>
    mem_piece_of_mem_torus (fun k => range_subset_iff.2 fun t =>
      mem_oldPiece_source c hc ((curve_notMem_coord_source hdis).1 i k t)) x.2.1
      (mem_image_of_mem _ hp.1)
  have h' := injOn_gluePoint (e := oldPiece c) (disjoint_left.2 fun y hy hy' => by
    rw [← (oldPiece c).right_inv hy] at hy'
    exact oldMap_notMem_newMap_image c (oldPiece_source_subset c ((oldPiece c).map_target hy))
      (disjoint_right.2 (forall_mem_range.2 (hδ.notMem i))) hc hy') (hpiece x p hp) (hpiece y q hq)
    (congrArg Subtype.val h)
  obtain ⟨t, rfl⟩ := hq.1
  exact ⟨Subtype.ext (congrArg Prod.fst h'),
    eq_of_newMap_eq (hδ.notMem i t) (congrArg Prod.snd h')⟩

end FurtherProofs.NeckTriangles

end
