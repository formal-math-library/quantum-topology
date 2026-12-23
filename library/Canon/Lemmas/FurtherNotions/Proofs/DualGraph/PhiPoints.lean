/-
The points `φ` in the 3-strata of the foam dual to a triangulation.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.FreeCubes
import Canon.DefectTQFT.Orbifold.DualGraph

/-!
# The points `φ` of the dual foam

An orbifold datum puts into every 3-stratum of the foam dual to a triangulation a point `φⁿ`, for
its symmetric Euler characteristic `n`.  As a ribbon graph this is a coupon without legs.  A
Reshetikhin–Turaev theory takes all these points out of a graph as the scalar
`DefectTQFT.SpecialOrbifoldDatum.volumeFactor`.

## Main definitions

* `FurtherNotions.DualGraph.HasPhiPoints D t G F`: `F` is `G` with the points `φⁿ`.

## Main results

* `FurtherNotions.DualGraph.exists_hasPhiPoints`: they can be put into every graph.
* `FurtherNotions.DualGraph.map_eq_volumeFactor_smul_map`: their value.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

section Cells

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The 3-stratum of the foam dual to the triangulation `t` about the vertex `v`: the points whose
barycentric coordinate at `v` is greater than at every other vertex. -/
def dualCell (v : Fin t.toTriangulation.numVertices) : Set W.carrier :=
  {x | ∀ w ≠ v, coordinates t.toTriangulation x w < coordinates t.toTriangulation x v}

/-- The 3-strata are open. -/
theorem isOpen_dualCell (v : Fin t.toTriangulation.numVertices) : IsOpen (dualCell t v) := by
  have hc : Continuous (coordinates t.toTriangulation) :=
    continuous_subtype_val.comp t.toTriangulation.toHomeomorph.symm.continuous
  simp only [dualCell, ofPred_forall]
  exact isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply w).comp hc) ((continuous_apply v).comp hc)

/-- A vertex lies in its 3-stratum. -/
theorem nonempty_dualCell (v : Fin t.toTriangulation.numVertices) : (dualCell t v).Nonempty := by
  have h : (Pi.single v 1 : Fin t.toTriangulation.numVertices → ℝ) ∈
      ⋃ s ∈ t.toTriangulation.faces, AbstractSimplicialComplex.closedFace s :=
    mem_iUnion₂.2 ⟨{v}, t.toTriangulation.singleton_mem v, single_mem_stdSimplex ℝ v,
      fun w hw => Pi.single_eq_of_ne (by simpa using hw) 1⟩
  refine ⟨t.toTriangulation.toHomeomorph ⟨_, h⟩, fun w hw => ?_⟩
  simp [coordinates, hw]

/-- The 3-strata about different vertices are disjoint. -/
theorem disjoint_dualCell {v w : Fin t.toTriangulation.numVertices} (h : v ≠ w) :
    Disjoint (dualCell t v) (dualCell t w) :=
  disjoint_left.2 fun _ hx hx' => (hx w h.symm).not_gt (hx' v h)

end Cells

section Points

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The point `φⁿ` of a 3-stratum as a ribbon graph: a coupon without legs. -/
def phiPoint (n : ℕ) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
    ((D.phi ^ n : k) • 𝟙 (𝟙_ C))

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  (t : BordismTriangulation W τ τ')

/-- The graph `F` is the graph `G` with the points `φⁿ` of the foam dual to `t`: one in the
3-stratum about every vertex, off the graph, for the symmetric Euler characteristic `n` of this
3-stratum, `2` inside and `1` at the boundary. -/
def HasPhiPoints (G F : CobordismGraph W) : Prop :=
  ∃ β : Fin t.toTriangulation.numVertices → ℝ × ℝ × ℝ → W.carrier,
    (∀ v, IsOrientedCube W.orientation (β v) ∧ β v '' Icc 0 1 ⊆ dualCell t v ∧
      Disjoint G.support (β v '' Icc 0 1)) ∧
    F.figure = G.figure ⊔
      ⨆ v, Figure.image (𝓡∂ (2 + 1)) (β v) (phiPoint D (dualWeight t {v})).figure

/-- Every graph has room for the points `φⁿ`. -/
theorem exists_hasPhiPoints (G : CobordismGraph W) : ∃ F, HasPhiPoints D t G F := by
  choose β hβ hβt hβG using fun v =>
    FreeCubes.exists_freeCube G (isOpen_dualCell t v) (nonempty_dualCell t v)
  obtain ⟨F, hF⟩ := FreeCubes.exists_figure_eq_iSup Finset.univ
    (fun v => phiPoint D (dualWeight t {v})) hβ
    (fun v w h => (disjoint_dualCell t h).mono (hβt v) (hβt w)) G hβG
  exact ⟨F, β, fun v => ⟨hβ v, hβt v, hβG v⟩, by simpa using hF⟩

end Points

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}

/-- **The points `φ` have the value `volumeFactor`**: a Reshetikhin–Turaev theory takes them out of
every graph as this scalar. -/
theorem map_eq_volumeFactor_smul_map (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {G F : CobordismGraph W}
    (hF : HasPhiPoints D t G F) (n : ℤ) :
    Z.map (⟨W, F, n⟩ : DecoratedCobordism S S') =
      D.volumeFactor t • Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') := by
  obtain ⟨β, hβ, hF⟩ := hF
  rw [FreeCubes.map_eq_prod_smul_map Finset.univ Z hθ hr (fun v => (hβ v).1)
    (fun v w h => (disjoint_dualCell t h).mono (hβ v).2.1 (hβ w).2.1)
    (E := fun v => phiPoint D (dualWeight t {v})) (x := fun v => (D.phi : k) ^ dualWeight t {v})
    (fun v => rfl) (fun v => (hβ v).2.2) (by simpa using hF) n, Finset.prod_pow_eq_pow_sum]
  simp [volumeFactor]

end FurtherNotions.DualGraph

end
