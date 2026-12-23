import Canon.Lemmas.Links.PlanarAlgebra.LoopCoefficientsFrame
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.EdgeFrame
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphEmbedding

/-!
# The map from a planar algebra to the functions on the loops of a graph

An edge frame of a bipartite graph in a subfactor planar algebra gives linear maps
`PlanarEmbedding.graphHom` from the planar algebra to the functions on the loops of the graph. An
edge basis gives such maps `Published.PlanarAlgebra.EdgeBasis.loopCoeff`. For a frame and an edge
basis that correspond to each other the maps are the same.

## Main results

* `Published.Links.GraphHom.graphHom_eq`: the maps of a frame are those of its edge basis.
* `Published.Links.GraphHom.graphHom_frame`: the maps of an edge basis are those of its frame.
* `Published.Links.GraphHom.isOn_of_dartGraph_eq`: the frames to which this applies include those
  for which the maps are known to be a homomorphism to the planar algebra of the graph.
-/

noncomputable section

namespace Published.Links.GraphHom

open ShadedPlanar BipartiteMultigraph PlanarEmbedding Published.PlanarAlgebra
open Published.Links.EdgeFrame

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {δ : ℝ} (h : IsSubfactor O δ) {V : Type u} [Fintype V] [DecidableEq V] {G : BipartiteMultigraph V}
  [DecidableEq G.Dart]

/-- A frame with the weighted graph of `G` belongs to `G`. -/
theorem isOn_of_dartGraph_eq {F : EdgeFrame (subfactorCalculus h) V G.Dart} {lam : V → ℝ}
    {hpos : ∀ v, 0 < lam v} {heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v}
    (hG : F.dartGraph = G.dartGraph hpos heig) : IsOn h F where
  src := congrArg DartGraph.src hG
  tgt := congrArg DartGraph.tgt hG
  rev := congrArg DartGraph.rev hG
  bodd_dep v := by
    have e : PlanarEmbedding.shade false (F.dep v) = G.side v :=
      congrFun (congrArg DartGraph.col hG) v
    rw [← e, shade_eq_shade]
    simp [ShadedPlanar.shade]

/-- **The maps of a frame.** For every edge frame that belongs to the graph `G`, the map
`PlanarEmbedding.graphHom` to the functions on the loops of `G` is the map
`Published.PlanarAlgebra.EdgeBasis.loopCoeff` of the edge basis of the frame. -/
theorem graphHom_eq {F : EdgeFrame (subfactorCalculus h) V G.Dart} (hF : IsOn h F) (c : Colour) :
    graphHom h F c = (basis hF).loopCoeff h c := by
  refine LinearMap.ext fun x => funext fun γ => ?_
  rw [← (basis hF).phi_eq h F hF.src hF.tgt rfl (funext (weight_basis hF)).symm
    (funext towerSingle_proj).symm fun d => (towerSingle_adj_edge hF d.index).symm]
  change towerModel h F c.1 (towerSingle x) γ.1.1 γ.1.2 = _
  rw [towerModel_of_mem h F (towerSingle_mem x)]
  have hp := isPath_iff.1 γ.2.2.2
  rw [← hF.src, ← hF.tgt] at hp
  refine EdgeFrame.toModel_apply ⟨?_, γ.2.2.1, hp.1, hp.2⟩ _
  change PlanarEmbedding.shade false (F.dep γ.1.1) = c.1
  rw [shade_eq_shade, ← γ.2.1, ← hF.bodd_dep]
  simp [ShadedPlanar.shade]

/-- **The maps of an edge basis.** For every separated edge basis the map
`Published.PlanarAlgebra.EdgeBasis.loopCoeff` is the map `PlanarEmbedding.graphHom` of its frame. -/
theorem graphHom_frame (B : EdgeBasis O G) (hB : IsSeparated B) (c : Colour) :
    graphHom h (frame h B hB) c = B.loopCoeff h c := by
  rw [graphHom_eq h (isOn_frame h B hB), basis_frame]

end Published.Links.GraphHom
