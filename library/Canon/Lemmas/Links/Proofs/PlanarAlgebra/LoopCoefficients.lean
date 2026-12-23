import Canon.Lemmas.Links.PlanarAlgebra.LoopCoefficientsFrame
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.EdgeFrame
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.FrameTransport

/-!
# The coefficients of a box at the loops of a graph

An edge frame sends every box of a calculus of cups, caps and insertions to a function on the loops
of its graph, `PlanarEmbedding.EdgeFrame.toModel`. An edge basis sends every element of a planar
algebra to a function on the loops of its graph, `Published.PlanarAlgebra.EdgeBasis.loopCoeff`. The
two maps agree: a frame has an edge basis in the planar algebra of the calculus, and an edge basis
without maps between different vertices has a frame.

## Main results

* `Published.Links.LoopCoefficients.toModel_eq`: the map of a frame.
* `Published.Links.LoopCoefficients.toModel_frame`: the map of the frame of an edge basis.
-/

noncomputable section

open PlanarEmbedding ShadedPlanar BipartiteMultigraph SharedLemmas.PresentedBoxes
open Published.PlanarAlgebra Published.Links.BipartiteGraph Published.Links.FrameTransport

namespace Published.Links.LoopCoefficients

universe u v w

section Calculus

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {V : Type v} {E : Type w} [Fintype V] [Fintype E] [DecidableEq V]
  [DecidableEq E] (F : EdgeFrame K V E)

/-- The frame of the planar algebra of a calculus belongs to the multigraph of its darts. -/
theorem isOn_boxFrame [DecidableEq (multigraph F.dartGraph).Dart] :
    EdgeFrame.IsOn (isSubfactor_operations K) (boxFrame F) where
  src := rfl
  tgt := rfl
  rev := rfl
  bodd_dep v := by
    change (F.dep v).bodd = PlanarEmbedding.shade false (F.dep v)
    simp [shade_eq_shade, ShadedPlanar.shade]

open Classical in
/-- The edge basis of a frame of a calculus, in the planar algebra of the calculus. -/
def edgeBasis : EdgeBasis (operations K) (multigraph F.dartGraph) :=
  EdgeFrame.basis (isOn_boxFrame F)

/-- **The map of a frame.** On boxes with `2 * n` marked points `PlanarEmbedding.EdgeFrame.toModel`
is the map `Published.PlanarAlgebra.EdgeBasis.loopCoeff` of the edge basis of the frame. Functions
on the loops are extended by zero to all lists of darts. -/
theorem toModel_eq {s : Bool} {n : ℕ} (y : K.gr s (2 * n)) :
    F.toModel s (2 * n) y =
      ofLoops F.dartGraph (s, n) ((edgeBasis F).loopCoeff (isSubfactor_operations K) (s, n) y) := by
  classical
  refine DartGraph.ext_loops (F.toModel_mem _) (ofLoops_mem _ _) fun v l hl => ?_
  have hL : (multigraph F.dartGraph).IsLoop (s, n) (v, l.map (dartEquiv F.dartGraph)) :=
    (isLoop_iff _ F.dartGraph.lam_pos (eigen_adj F.dartGraph)).2
      (((isGraphIso_dartEquiv F.dartGraph).isLoop_map v l).2 hl)
  rw [EdgeFrame.toModel_apply hl, ← phi_boxFrame F y hl]
  refine ((edgeBasis F).phi_eq (isSubfactor_operations K) (boxFrame F) rfl rfl rfl
    (funext fun v => (EdgeFrame.weight_basis (isOn_boxFrame F) v).symm)
    (funext fun v => (EdgeFrame.towerSingle_proj v).symm)
    (fun d => (EdgeFrame.towerSingle_adj_edge (isOn_boxFrame F) d.index).symm)
    (c := (s, n)) y ⟨_, hL⟩).trans ?_
  exact (embLoop_apply F.dartGraph.lam_pos (eigen_adj F.dartGraph) _ ⟨_, hL⟩).symm

/-- On boxes with an odd number of marked points the map of a frame is zero, since there are no
loops of odd length. -/
theorem toModel_odd {s : Bool} {n : ℕ} (y : W s) : F.toModel s (2 * n + 1) y = 0 :=
  (Submodule.mem_bot ℂ).1 (graded_odd F.dartGraph s n ▸ F.toModel_mem y)

end Calculus

/-- **The map of the frame of an edge basis.** For an edge basis without maps between different
vertices `Published.PlanarAlgebra.EdgeBasis.loopCoeff` is the map
`PlanarEmbedding.EdgeFrame.toModel` of its frame. -/
theorem toModel_frame {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {V : Type v} [Fintype V] [DecidableEq V]
    {G : BipartiteMultigraph V} [DecidableEq G.Dart] {B : EdgeBasis O G}
    (hB : EdgeFrame.IsSeparated B) {c : Colour} (x : P c) (γ : G.Loop c) :
    (EdgeFrame.frame h B hB).toModel c.1 (2 * c.2) (towerSingle x) γ.1.1 γ.1.2 =
      B.loopCoeff h c x γ := by
  have hl := (isLoop_iff G (B.weight_pos h) (B.sum_adj_mul_weight h)).1 γ.2
  have hs : PlanarEmbedding.shade false (B.depth γ.1.1) = c.1 := by
    rw [shade_eq_shade, ← γ.2.1, ← B.bodd_depth]
    simp [ShadedPlanar.shade]
  have hL : (EdgeFrame.frame h B hB).dartGraph.IsLoop c.1 (2 * c.2) γ.1.1 γ.1.2 :=
    ⟨hs, hl.length_eq, hl.isWalk, hl.endV_eq⟩
  rw [EdgeFrame.toModel_apply hL]
  exact B.phi_eq h _ rfl rfl rfl rfl rfl (fun _ => (subfactorCalculus h).adj_adj _) x γ

end Published.Links.LoopCoefficients
