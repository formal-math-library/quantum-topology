import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.InfinityCat.SquarePointEdges
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Edges to a point of the fibre product by paths

The path of a point of the fibre product by paths of `f : X ⟶ V` and `g : U ⟶ V` lies over an
identity.  Edges to the two projections of a point come from an edge of the fibre product as soon
as they form a square with the path of the point and another path.

## Main results

* `InfinityCat.pathFibreProduct.isOverArrow_vertexPath`: paths lie over identities.
* `InfinityCat.pathFibreProduct.exists_vertex_of_path`: points from paths.
* `InfinityCat.pathFibreProduct.exists_edge_to_of_path`: the edge of a square.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory

noncomputable section

namespace InfinityCat

variable {D : Type u} [SmallCategory D] {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
  {Θ : nerve D ⟶ B}

open CartesianMonoidalCategory in
/-- A path over an identity is the path of a point of the fibre product by paths. -/
theorem pathFibreProduct.exists_vertex_of_path {R : D} {x : X.left _⦋0⦌} {w : U.left _⦋0⦌}
    (hx : X.hom.app _ x = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R))
    (hw : U.hom.app _ w = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R))
    (path : Edge (f.left.app _ x) (g.left.app _ w)) (hp : IsOverArrow Θ V.hom (𝟙 R) path) :
    ∃ z : (pathFibreProduct f g).left _⦋0⦌,
      (pathFibreProduct f g).hom.app _ z = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R) ∧
      (fst f g).left.app _ z = x ∧ (snd f g).left.app _ z = w ∧
      (vertexPath f g z).edge = path.edge := by
  let H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ V.left :=
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm path.edge
  have hH : pointSegment ≫ H = SSet.yonedaEquiv.symm path.edge := by simp [H]
  obtain ⟨y, hy, hyx, hyw, hyp⟩ := exists_lift_of_path f g (SSet.const x) (SSet.const w)
    (l := SSet.const (Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R))) (by rw [const_comp, hx])
    (by rw [const_comp, hw]) H
    (by
      rw [const_comp, ← δ_one_pointSegment, Category.assoc, hH,
        stdSimplex.δ_comp_yonedaEquiv_symm, path.src_eq, SSet.yonedaEquiv_symm_zero])
    (by
      rw [const_comp, ← δ_zero_pointSegment, Category.assoc, hH,
        stdSimplex.δ_comp_yonedaEquiv_symm, path.tgt_eq, SSet.yonedaEquiv_symm_zero])
    (by
      refine SSet.hom_ext_pointSegment ?_
      rw [reassoc_of% hH, SSet.yonedaEquiv_symm_comp, show V.hom.app _ path.edge = _ from hp,
        ← nerve.σ₀_mk₀_eq, lift_fst_assoc, comp_const]
      exact (congrArg SSet.yonedaEquiv.symm (σ_naturality_apply Θ 0 _)).trans
        ((Equiv.symm_apply_eq _).2 (SSet.yonedaEquiv_const_one _).symm))
  have h₀ : ∀ {W : SSet.{u}} {φ : (Δ[0] : SSet.{u}) ⟶ W} {a : W _⦋0⦌}, φ = SSet.const a →
      φ.app _ (stdSimplex.obj₀Equiv.symm 0) = a := fun h => by rw [h, const_app_vertex]
  refine ⟨y.app _ (stdSimplex.obj₀Equiv.symm 0), ?_, ?_, ?_, ?_⟩
  · exact h₀ hy
  · exact h₀ hyx
  · exact h₀ hyw
  · rw [pathFibreProduct.vertexPath_app]
    simp only [componentEdge, homotopyEdge, hyp]
    exact (congrArg SSet.yonedaEquiv hH).trans (Equiv.apply_symm_apply _ _)

namespace pathFibreProduct

/-- The path of a point over an object lies over its identity. -/
theorem isOverArrow_vertexPath {R : D} {z : (pathFibreProduct f g).left _⦋0⦌}
    (hz : (pathFibreProduct f g).hom.app _ z = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R)) :
    IsOverArrow Θ V.hom (𝟙 R) (vertexPath f g z) := by
  have h : V.hom.app _ (vertexPath f g z).edge = B.σ 0 ((pathFibreProduct f g).hom.app _ z) :=
    (congrArg (fun m : (pathFibreProduct f g).left ⊗ Δ[1] ⟶ B =>
      m.app (op ⦋1⦌) ((pathFibreProduct f g).left.σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1])))
      (homotopy_hom f g)).trans (σ_naturality_apply (pathFibreProduct f g).hom 0 z)
  exact h.trans ((congrArg (B.σ 0) hz).trans (σ_app_nerve (nerve.σ₀_mk₀_eq R)))

/-- **Edges to a point.**  Edges to the projections of a point `z` that form a square with the path
of `z` and another path come from an edge to `z`. -/
theorem exists_edge_to_of_path {R L : D} {ρ : R ⟶ L} {z : (pathFibreProduct f g).left _⦋0⦌}
    {x : X.left _⦋0⦌} {w : U.left _⦋0⦌} {path : Edge (f.left.app _ x) (g.left.app _ w)}
    (ξ : Edge x ((fst f g).left.app _ z)) (η : Edge w ((snd f g).left.app _ z))
    {d : Edge (f.left.app _ x) (g.left.app _ ((snd f g).left.app _ z))}
    (hξ : IsOverArrow Θ X.hom ρ ξ) (hη : IsOverArrow Θ U.hom ρ η)
    (hl : IsOverComposite Θ V.hom ρ (𝟙 L) (mapEdge f ξ) (vertexPath f g z) d)
    (hu : IsOverComposite Θ V.hom (𝟙 R) ρ path (mapEdge g η) d) :
    ∃ (z₀ : (pathFibreProduct f g).left _⦋0⦌) (e : Edge z₀ z),
      (fst f g).left.app _ z₀ = x ∧ (fst f g).left.app _ e.edge = ξ.edge := by
  obtain ⟨z₀, hz₀, rfl, rfl, hp⟩ := exists_vertex_of_path hξ.src hη.src path hu.first
  obtain rfl : vertexPath f g z₀ = path := Edge.ext hp
  obtain ⟨e, -, he, -⟩ := exists_edge_of_square f g Θ ξ η hξ hη hl hu
  exact ⟨z₀, e, rfl, he⟩

end pathFibreProduct

end InfinityCat
