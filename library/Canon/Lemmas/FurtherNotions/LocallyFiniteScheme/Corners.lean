import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Apex

/-!
# Points over families of diagrams at their vertices

A point over a family of diagrams has a value at each vertex of the shape and an edge of the total
space for each edge of the shape; when the shape has an initial vertex each value there is that of
a point.

## Main results

* `FurtherNotions.LocallyFiniteScheme.exists_edge_value`
* `FurtherNotions.LocallyFiniteScheme.exists_diagramPoints_of_value`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty SSet SSet.Eventual InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

variable {L S B : SSet.{u}} {ψ : L ⊗ B ⟶ S} {W : Over S}

/-- The values of a point over diagrams at the ends of an edge are joined by an edge over that of
its diagram. -/
theorem exists_edge_value {v v' : L _⦋0⦌} (e : SSet.Edge v v')
    (z : (diagramPoints ψ W).left _⦋0⦌) :
    ∃ d : SSet.Edge ((diagramPointsValue ψ W v).app _ z) ((diagramPointsValue ψ W v').app _ z),
      W.hom.app _ d.edge = ψ.app _ (e.edge, B.σ 0 ((diagramPoints ψ W).hom.app _ z)) := by
  let E : L ⊗ (diagramPoints ψ W).left ⟶ W.left := diagramPointsEval (𝟙 _)
  have hE : ∀ l, (diagramPointsValue ψ W l).app _ z = E.app _ (l, z) := fun l => by
    have h₁ : diagramPointsValue ψ W l =
        lift (const l) (𝟙 _) ≫ diagramPointsEval (𝟙 (diagramPoints ψ W).left) := by
      rw [diagramPointsEval, Category.id_comp]
    rw [h₁]
    exact (lift_comp_app_vertex (W := W) l z E).2
  let e' : SSet.Edge (X := L ⊗ (diagramPoints ψ W).left) (v, z) (v', z) :=
    SSet.Edge.mk (e.edge, (diagramPoints ψ W).left.σ 0 z)
      (Prod.ext e.src_eq (SSet.Edge.id z).src_eq) (Prod.ext e.tgt_eq (SSet.Edge.id z).tgt_eq)
  refine ⟨(e'.map E).ofEq (hE v).symm (hE v').symm, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (diagramPointsEval_comp (ψ := ψ) (W := W) (𝟙 _)) (op ⦋1⦌)) e'.edge
  rw [← σ_naturality_apply]
  refine h₁.trans ?_
  rw [Category.id_comp]
  rfl

/-- A total space pulled back up to a trivial fibration has a vertex over each pair. -/
theorem exists_vertex_of_rlp {Y Y' S B : SSet.{u}} {p : Y ⟶ S} {p' : Y' ⟶ B} {g : Y' ⟶ Y}
    {f : B ⟶ S} (w : g ≫ p = p' ≫ f)
    (hr : (monomorphisms SSet.{u}).rlp (pullback.lift g p' w : Y' ⟶ pullback p f)) {y : Y _⦋0⦌}
    {b : B _⦋0⦌} (h : p.app _ y = f.app _ b) : ∃ z, g.app _ z = y ∧ p'.app _ z = b := by
  obtain ⟨ζ, -, hζ⟩ := exists_lift_of_rlp_mono hr (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (pullback.lift (const y) (const b)
      (by rw [const_comp, const_comp, h])) (Subcomplex.isInitialBot.hom_ext _ _)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h₁ : ζ ≫ g = const y := by
    rw [← pullback.lift_fst g p' w, reassoc_of% hζ, pullback.lift_fst]
  have h₂ : ζ ≫ p' = const b := by
    rw [← pullback.lift_snd g p' w, reassoc_of% hζ, pullback.lift_snd]
  exact ⟨ζ.app _ pt, (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) pt).trans
    (SSet.const_app_vertex _ _), (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌))
      pt).trans (SSet.const_app_vertex _ _)⟩

/-- Over diagrams with an initial vertex there are points with given value there. -/
theorem exists_diagramPoints_of_value (hW : leftFibrations W.hom) {v : L _⦋0⦌}
    (hv : leftAnodyne (const v : (Δ[0] : SSet.{u}) ⟶ L)) {b : B _⦋0⦌} {y : W.left _⦋0⦌}
    (h : W.hom.app _ y = ψ.app _ (v, b)) :
    ∃ z : (diagramPoints ψ W).left _⦋0⦌, (diagramPointsValue ψ W v).app _ z = y ∧
      (diagramPoints ψ W).hom.app _ z = b :=
  exists_vertex_of_rlp (diagramPointsValue_comp v)
    (rlp_diagramPointsValue hW hv rfl (diagramPointsValue_comp v))
    (h.trans (lift_comp_app_vertex (W := Over.mk (𝟙 S)) v b ψ).2.symm)

end FurtherNotions.LocallyFiniteScheme
