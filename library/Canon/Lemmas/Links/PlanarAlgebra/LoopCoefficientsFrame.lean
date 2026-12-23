/-
The coefficients at the loops of a graph by an edge frame and by an edge basis.
-/
import Canon.Lemmas.Links.PlanarAlgebra.LoopCoefficients
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge
import Canon.Lemmas.PlanarAlgebra.Embedding.Map

/-!
# The coefficients at the loops of a graph, by an edge frame and by an edge basis

An edge frame and an edge basis of a graph in a subfactor planar algebra both give the coefficients
of an element at the loops of the graph. The frame takes the element to the right of the projection
at the base vertex and removes the edges of the loop one after the other. The edge basis composes
the maps of the edges to one element first, and then joins it to the given element.

## Main results

* `Published.PlanarAlgebra.EdgeBasis.phi_eq`: the coefficients are the same if the frame and the
  edge basis have the same projections and adjoint maps at the edges.
-/

noncomputable section

namespace PlanarEmbedding

namespace SliceCalculus

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)] (K : SliceCalculus W)
  {s : Bool}

/-- Further inputs of a box may be joined afterwards. -/
theorem act_add (c b m : ℕ) (f y : W s) :
    K.act c (b + m) f y = K.contract c m (K.act (c + m) b f y) := by
  rw [act_apply, act_apply, Nat.add_comm b m, K.contract_add]

/-- The action is associative: further inputs of `f` may be taken from the strings that `g` leaves
alone. -/
theorem act_add_act {c b a m r : ℕ} {f g y : W s} (hf : f ∈ K.gr s (c + m + b))
    (hg : g ∈ K.gr s (b + a)) (hy : y ∈ K.gr s (a + r)) :
    K.act c (a + m) (K.act (c + m) b f g) y = K.act c (b + m) f (K.act b a g y) := by
  rw [K.act_add, K.act_add, K.act_assoc hf hg hy]

end SliceCalculus

end PlanarEmbedding

namespace Published.PlanarAlgebra.EdgeBasis

open ShadedPlanar PlanarEmbedding BipartiteMultigraph

universe u v

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {δ : ℝ} (h : IsSubfactor O δ) {V : Type v} [Fintype V] {G : BipartiteMultigraph V}
  (B : EdgeBasis O G)

/-- The projection at the start of an edge does not change the map of the edge. -/
theorem act_edgeBox_projBox {v w : V} (i : Fin (G.adj v w)) :
    (subfactorCalculus h).act (B.depth w + 1) (B.depth v) (B.edgeBox i) (B.projBox v) =
      B.edgeBox i := by
  have hp : (subfactorCalculus h).adj (B.projBox v) = B.projBox v := by
    rw [projBox, ← towerSingle_star h (c := (false, B.depth v)), (B.isMinimalProjection v).1.1]
  have hpar : Even (B.depth v + (B.depth w + 1)) := ⟨mid B.depth v w, by
    have := two_mul_mid B.bodd_depth i
    omega⟩
  have e := congrArg (subfactorCalculus h).adj (B.act_projBox_adj_edgeBox h i)
  rwa [(subfactorCalculus h).adj_act hpar (B.projBox_mem h v)
    (by convert B.adj_edgeBox_mem h i using 2; omega), hp, (subfactorCalculus h).adj_adj] at e

include h in
/-- The points of the element of a path. -/
theorem pathBox_mem {v w : V} {l : List G.Dart} (hl : IsPath v l w) :
    towerSingle (B.pathBox l hl) ∈
      (subfactorCalculus h).gr false (B.depth w + l.length + B.depth v) :=
  (subfactorCalculus h).mem_of_eq (towerSingle_mem _) (B.exists_two_mul_eq hl)

/-- The projection at the start of a path does not change the element of the path. -/
theorem act_pathBox_projBox {v w : V} {l : List G.Dart} (hl : IsPath v l w) :
    (subfactorCalculus h).act (B.depth w + l.length) (B.depth v) (towerSingle (B.pathBox l hl))
      (B.projBox v) = towerSingle (B.pathBox l hl) := by
  cases l with
  | nil =>
    cases hl
    rw [B.towerSingle_pathBox_nil h]
    exact B.act_projBox h v
  | cons d l =>
    obtain ⟨rfl, hl⟩ := hl
    rw [B.towerSingle_pathBox_cons h d hl]
    refine ((subfactorCalculus h).act_assoc_add (m := 1) (r := B.depth d.src) (B.pathBox_mem h hl)
      (by convert B.edgeBox_mem h d.index using 2; omega) (B.projBox_mem h _)).trans ?_
    rw [B.act_edgeBox_projBox h]

section Frame

variable [Fintype G.Dart] [DecidableEq V] [DecidableEq G.Dart]
  (F : EdgeFrame (subfactorCalculus h) V G.Dart) (hsrc : F.src = Dart.src) (htgt : F.tgt = Dart.dst)
  (hdep : F.dep = B.depth) (hlam : F.lam = B.weight) (hproj : F.proj = B.projBox)
  (hedge : ∀ d, (subfactorCalculus h).adj (F.edge d) = B.edgeBox d.index)

include hsrc htgt hdep hlam hedge in
/-- The coefficient of a box at a path is the closure of the element of the path applied to the
box, divided by the weight of the end. -/
theorem pair_eq {v w : V} {l : List G.Dart} (hl : IsPath v l w) {r : ℕ} {X : Tower P false}
    (hX : X ∈ (subfactorCalculus h).gr false (B.depth v + (l.length + r)))
    (hp : (subfactorCalculus h).act (B.depth v) (B.depth v) (B.projBox v) X = X) :
    F.pair v l X = (B.weight w : ℂ)⁻¹ * (subfactorCalculus h).coeff
      ((subfactorCalculus h).contract 0 (B.depth w) ((subfactorCalculus h).act (B.depth w)
        (B.depth v + l.length) (towerSingle (B.pathBox l hl)) X)) := by
  induction l generalizing v X with
  | nil =>
    cases hl
    rw [F.pair_nil, hlam, hdep, B.towerSingle_pathBox_nil h]
    exact congrArg (fun Y => _ * (subfactorCalculus h).coeff
      ((subfactorCalculus h).contract 0 (B.depth w) Y)) hp.symm
  | cons d l ih =>
    obtain ⟨rfl, hl⟩ := hl
    have hX' : X ∈ (subfactorCalculus h).gr false (B.depth d.src + 1 + (l.length + r)) := by
      convert hX using 2
      rw [List.length_cons]
      omega
    rw [F.pair_cons, hedge, hsrc, htgt, hdep,
      ih hl ((subfactorCalculus h).act_mem (B.edgeBox_mem h d.index) hX') ?_,
      B.towerSingle_pathBox_cons h d hl]
    · rw [← (subfactorCalculus h).act_add_act (B.pathBox_mem h hl) (B.edgeBox_mem h d.index) hX',
        show B.depth d.src + 1 + l.length = B.depth d.src + (d :: l).length by
          rw [List.length_cons]
          omega]
    · rw [← (subfactorCalculus h).act_assoc (B.projBox_mem h _) (B.edgeBox_mem h d.index) hX',
        B.act_projBox_edgeBox h]

include hsrc htgt hdep hlam hproj hedge in
/-- **The coefficients by a frame and by an edge basis.** If a frame and an edge basis of a graph
have the same projections and the maps of the edge basis are the adjoints of the boxes of the frame,
then they give the same coefficients at the loops. -/
theorem phi_eq {c : Colour} (x : P c) (γ : G.Loop c) :
    F.phi c.1 γ.1.1 γ.1.2 (towerSingle x) = B.loopCoeff h c x γ := by
  have hl : γ.1.2.length = 2 * c.2 := γ.2.2.1
  have hp := γ.2.2.2
  have hs : c.1 = PlanarEmbedding.shade false (B.depth γ.1.1) := by
    rw [shade_eq_shade, ← γ.2.1, ← B.bodd_depth]
    simp [ShadedPlanar.shade]
  have hx : towerSingle x ∈ (subfactorCalculus h).gr c.1 γ.1.2.length :=
    (subfactorCalculus h).mem_of_eq (towerSingle_mem x) hl.symm
  have hX := F.between_ins_proj (v := γ.1.1) (by rw [hdep]; exact hs) hx
  rw [EdgeFrame.Between, hdep, hproj] at hX
  have hpar : Even (B.depth γ.1.1 + γ.1.2.length + B.depth γ.1.1) :=
    ⟨B.depth γ.1.1 + c.2, by omega⟩
  have key := (subfactorCalculus h).act_ins (q := 0) hpar hs (B.pathBox_mem h hp) hx
    (B.projBox_mem h γ.1.1) (Nat.zero_le _)
  rw [B.act_pathBox_projBox h hp, Nat.add_zero, Nat.add_zero] at key
  rw [F.phi_apply, hdep, hproj, B.pair_eq h F hsrc htgt hdep hlam hedge hp
    ((subfactorCalculus h).mem_of_eq hX.1 (Nat.add_assoc _ _ _)) hX.2.1,
    (subfactorCalculus h).act_add, key]
  change _ = O.scalar false (B.loopDiagram x γ) / (B.weight γ.1.1 : ℂ)
  rw [← towerCoeff_single h, div_eq_inv_mul, B.towerSingle_loopDiagram h x]
  simp only [hl]
  rfl

end Frame

end Published.PlanarAlgebra.EdgeBasis
