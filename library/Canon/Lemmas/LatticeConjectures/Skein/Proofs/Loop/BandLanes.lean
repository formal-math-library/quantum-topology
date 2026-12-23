/-
The lines between the vertices, cut at the bent boxes of the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandLines
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackOuter

/-!
# The lines cut at the bent boxes

The lines over each edge are the caps in a bent box of the edge. What is left of them near the two
ends of the edge are data outside the boxes of the vertices and of the edges.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_bandLanes`: the short pieces.
* `LatticeConjectures.Skein.ThickGraph.iSup_bandU`: the lanes of an edge are the lines over it.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

open ThickGraph (lineEdge)

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*}

namespace ThickGraph

/-- The lanes of an edge are the lines over it. -/
theorem iSup_bandU {G : ThickGraph Γ} {L : PlaquetteCurves Γ P} {p : P}
    {α : Type*} [CompleteLattice α] [Finite E] {C : Type w} (X : C) (dir : Bool) (up : E → Bool)
    (col : E → C) (e : E)
    (g : ℝ → Bool → C → α) :
    ⨆ j, g (G.bandU L p e j) (G.bandColour L p X dir up col e j).2
        (G.bandColour L p X dir up col e j).1 =
      ⨆ (i) (_ : lineEdge L p i = e),
        g (G.lineU L p i) (G.lineDir L p dir up i) (Sum.elim (fun _ => X) col i) := by
  refine le_antisymm (iSup_le fun j => le_iSup₂_of_le _ (G.lineAt L p e j).2 le_rfl)
    (iSup₂_le fun i hi => le_iSup_of_le ((G.lineAt L p e).symm ⟨i, hi⟩) ?_)
  simp only [bandU, bandColour, Equiv.apply_symm_apply, le_refl]

variable (G : ThickGraph Γ) (L : PlaquetteCurves Γ P) (p : P) {C : Type w} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [Finite E] {ι ι' : Type} {vt : ι → V} {et : ι' → E}

/-- **The lines cut at the bent boxes**: in bent boxes with the places of the lines, the pieces
left at the two ends are data outside all the boxes; with the middles they are the lines. -/
theorem exists_bandLanes (K : V → StackProfile) {top : ℝ}
    (htop : top ∈ Ioo (1 : ℝ) (147 / 128)) (hK : ∀ v, (K v).upright 1 = top)
    (hKtop : ∀ (v : V) (i : TopLabel L p v),
      (K v).across (G.topPlace L p v i) = G.topPosition i.1)
    (hvt : Surjective vt) (het : Surjective et) (X : C) (dir : Bool) (up : E → Bool)
    (col : E → C) {Bd : E → BendProfile} (hBd : ∀ e, (Bd e).HasLanes (G.bandU L p e)) :
    ∃ S₁ : Shape C,
        IsOuter (Sum.elim (fun j => (K (vt j)).stackBox G (vt j))
            fun k => (Bd (et k)).bendBox G (et k))
          (Sum.elim (fun _ => Boundary.empty)
            fun k => boundary (bandRow (G.bandColour L p X dir up col (et k))))
          (Sum.elim (fun j => boundary (G.topRow L p (vt j) X dir up col))
            fun _ => Boundary.empty) S₁ ∧
        shapePoints S₁ ⊆ G.core ∧
        (shapeFigure S₁ = ⨆ x, (curveFigureOn (Icc ((top - 1) / 4) (19 / 512))
            (G.lanePoint (lineEdge L p x) (G.lineU L p x))
            (G.laneFraming (lineEdge L p x) (G.lineU L p x))
            (outward (G.lineDir L p dir up x)) (Sum.elim (fun _ => X) col x) ⊔
          curveFigureOn (Icc (493 / 512) (1 - (top - 1) / 4))
            (G.lanePoint (lineEdge L p x) (G.lineU L p x))
            (G.laneFraming (lineEdge L p x) (G.lineU L p x))
            (outward (G.lineDir L p dir up x)) (Sum.elim (fun _ => X) col x))) ∧
        (shapeFigure S₁ ⊔ ⨆ k, ⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512))
            (G.lanePoint (et k) (G.bandU L p (et k) i))
            (G.laneFraming (et k) (G.bandU L p (et k) i))
            (outward (G.bandColour L p X dir up col (et k) i).2)
            (G.bandColour L p X dir up col (et k) i).1 =
          ⨆ x, curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4))
            (G.lanePoint (lineEdge L p x) (G.lineU L p x))
            (G.laneFraming (lineEdge L p x) (G.lineU L p x))
            (outward (G.lineDir L p dir up x)) (Sum.elim (fun _ => X) col x)) := by
  obtain ⟨S₁, hS₁, hcore, hfig⟩ := G.exists_segmentOuter K htop hK hvt Bd het
    (lineEdge L p) (G.lineU L p) (lineU_mem_band (G := G)) (injective_lineU (G := G))
    (G.bandPlace L p) (fun x => (row_bandPlace hBd x).1) (fun x => (row_bandPlace hBd x).2)
    (G.lineDir L p dir up) (Sum.elim (fun _ => X) col)
    (B := fun j => boundary (G.topRow L p (vt j) X dir up col))
    (A := fun k => boundary (bandRow (G.bandColour L p X dir up col (et k))))
    (fun j a => G.mem_boundary_topRow_iff_line (hKtop (vt j)) a)
    (fun k a => mem_boundary_bandRow_iff_line X dir up col (et k) a)
  refine ⟨S₁, hS₁, hcore, hfig, ?_⟩
  have hmid : ⨆ k, ⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512))
      (G.lanePoint (et k) (G.bandU L p (et k) i)) (G.laneFraming (et k) (G.bandU L p (et k) i))
      (outward (G.bandColour L p X dir up col (et k) i).2)
      (G.bandColour L p X dir up col (et k) i).1 =
      ⨆ x, curveFigureOn (Icc (19 / 512) (493 / 512))
        (G.lanePoint (lineEdge L p x) (G.lineU L p x))
        (G.laneFraming (lineEdge L p x) (G.lineU L p x))
        (outward (G.lineDir L p dir up x)) (Sum.elim (fun _ => X) col x) := by
    rw [iSup_lineAt (G := G), ← het.iSup_comp fun e => ⨆ j, _]
    refine iSup_congr fun k => iSup_congr fun i => ?_
    rw [(G.lineAt L p (et k) i).2]
    rfl
  rw [hfig, hmid, ← iSup_sup_eq]
  refine iSup_congr fun x => ?_
  rw [sup_assoc, sup_comm (curveFigureOn (Icc (493 / 512) _) _ _ _ _), ← curveFigureOn_union,
    Icc_union_Icc_eq_Icc (by norm_num) (by linarith [htop.2]), ← curveFigureOn_union,
    Icc_union_Icc_eq_Icc (by linarith [htop.2]) (by linarith [htop.2])]

end ThickGraph

end LatticeConjectures.Skein
