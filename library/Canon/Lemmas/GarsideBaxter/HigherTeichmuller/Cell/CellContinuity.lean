/-
The homomorphism of a point of the cell depends continuously on it.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Continuity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Hom

/-!
# Continuity of the developed polygon and of its homomorphism

The pairings of the developed polygon, the monodromies round its vertices and the twist
that glues them are continuous in the coordinates, so the homomorphism of a point of the cell is
continuous for the topology of pointwise convergence.

## Main statements

* `GarsideBaxter.HigherTeichmuller.continuous_vertexMove`: the pairings of the polygon.
* `GarsideBaxter.HigherTeichmuller.continuous_cellTwist`: the twist.
* `GarsideBaxter.HigherTeichmuller.continuous_cellHom`: the homomorphism.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- Vertex functions are continuous in the coordinates. -/
theorem continuous_faceValue (t : CellFace r) :
    Continuous fun x : CellCoord r m => faceValue x t :=
  continuous_pi fun _ => Real.continuous_exp.comp (continuous_apply _)

/-- Edge functions are continuous in the coordinates. -/
theorem continuous_sideValue (q : CellFace r × Fin 3) (a : ℕ) :
    Continuous fun x : CellCoord r m => sideValue x q a :=
  Real.continuous_exp.comp (sideLog q a).continuous_of_finiteDimensional

/-- The gluing elements are continuous. -/
theorem continuous_cellCrossing (hm : 0 < m) (q : CellFace r × Fin 3) :
    Continuous (Y := RealPGL m) fun x : CellCoord r m => cellCrossing x q :=
  continuous_crossingElement_standardTriple (continuous_faceValue q.1)
    (fun x w => (faceValue_pos x _ w).ne') (continuous_faceValue (mateSide q).1)
    (fun x w => (faceValue_pos x _ w).ne') (fun a _ _ => continuous_sideValue q a)
    (fun x a _ _ => (sideValue_pos x q a).ne') hm q.2 (mateSide q).2

/-- The changes of charts along the diagonals are continuous. -/
theorem continuous_develop (hm : 0 < m) (t : CellFace r) :
    Continuous (Y := RealPGL m) fun x : CellCoord r m => develop x t := by
  induction t using Fin.induction with
  | zero => exact continuous_const
  | succ t ih => exact (continuous_cellCrossing hm _).mul ih

/-- The frames of the sides are continuous. -/
theorem continuous_devFrame (hm : 0 < m) (q : CellFace r × Fin 3) :
    Continuous (Y := RealPGL m) fun x : CellCoord r m => devFrame x q :=
  (continuous_projFrame_standardTriple (continuous_faceValue q.1)
    (fun x w => (faceValue_pos x _ w).ne') hm q.2).mul (continuous_develop hm q.1)

/-- The pairings are continuous. -/
theorem continuous_vertexMove (hm : 0 < m) (j : Fin (4 * r + 6)) :
    Continuous (Y := RealPGL m) fun x : CellCoord r m => vertexMove x j :=
  ((continuous_develop hm _).inv.mul (continuous_cellCrossing hm _)).mul (continuous_develop hm _)

/-- The monodromies are continuous. -/
theorem continuous_cycleMove (hm : 0 < m) (j : Fin (4 * r + 6)) :
    Continuous (Y := RealPGL m) fun x : CellCoord r m => cycleMove x j := by
  suffices h : ∀ n, Continuous (Y := RealPGL m) fun x : CellCoord r m =>
      chainProduct (fun i => vertexMove x (j + i • vertexStep r)) n from h _
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_vertexMove hm _).mul ih

/-- **The twist is continuous.** -/
theorem continuous_cellTwist (hm : 0 < m) :
    Continuous (Y := RealPGL m) fun c : CellParam r m => cellTwist c.1.1 c.2 := by
  have hx : Continuous fun c : CellParam r m => c.1.1 := continuous_subtype_val.comp continuous_fst
  refine continuous_twistClass ((continuous_devFrame hm _).comp hx)
    ((continuous_cycleMove hm _).comp hx) ((continuous_devFrame hm _).comp hx)
    ((continuous_cycleMove hm _).comp hx) ?_ (fun c => ⟨_, isTriangularClass_monodromy _ hm 0,
      (c.1.2.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective⟩)
    fun c => ⟨_, isTriangularClass_monodromy _ hm (halfTurn r),
      (c.1.2.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective⟩
  refine continuous_crossClass (fun a _ _ => ?_) fun c a _ _ => (twistValue_pos c.2 a).ne'
  unfold twistValue
  split_ifs with h
  · exact Real.continuous_exp.comp ((continuous_apply _).comp continuous_snd)
  · exact continuous_const

/-- **The homomorphism of a point of the cell is continuous.** -/
theorem continuous_cellHom (hm : 0 < m) :
    Continuous fun c : CellParam r m => (cellHom c : CellGroup r → RealPGL m) := by
  refine continuous_pi fun γ => ?_
  have hγ : γ ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels :=
      {symmetricWord (FreeGroup.of : Fin (2 * r + 3 + 1) → _)}))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hγ using Subgroup.closure_induction with
  | mem γ hγ =>
    obtain ⟨i, rfl⟩ := hγ
    simp only [cellHom_of]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_cellTwist hm
    · exact ((continuous_vertexMove hm _).comp (continuous_subtype_val.comp continuous_fst)).inv
  | one => simp only [map_one]; exact continuous_const
  | mul γ δ _ _ hγ hδ => simp only [map_mul]; exact hγ.mul hδ
  | inv γ _ hγ => simp only [map_inv]; exact hγ.inv

end GarsideBaxter.HigherTeichmuller
