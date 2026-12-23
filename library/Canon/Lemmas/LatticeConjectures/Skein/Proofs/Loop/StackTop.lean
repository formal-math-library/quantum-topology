/-
The row of the top of a stack box at a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackRows
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.BandBox

/-!
# The top of a stack box

At the top of the box of a vertex lie the ends of the moved loop that go on over an edge and the
three legs. From left to right they form the top row: nothing beside the row of the list of
their signed colours. Profiles send the places of this row to their positions.

## Main definitions

* `LatticeConjectures.Skein.TopLabel`: the points of the top of a stack.
* `LatticeConjectures.Skein.ThickGraph.topLabelAt`: these points from left to right.
* `LatticeConjectures.Skein.ThickGraph.topRow`: their row.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_topProfile`: profiles that send the places of the
  top row to the positions.
* `LatticeConjectures.Skein.ThickGraph.mem_boundary_topRow`: the points of the top row in such
  coordinates.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u w v

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*}

/-- The points of the top of the stack at a vertex: the ends of chords that go on over an edge and
the legs. -/
abbrev TopLabel (L : PlaquetteCurves Γ P) (p : P) (v : V) : Type _ :=
  {i : StackLabel L p v // Sum.elim (fun q => q.1.2.1 = false) (fun _ => True) i}

namespace ThickGraph

variable (G : ThickGraph Γ) {L : PlaquetteCurves Γ P} {p : P} {v : V}

/-- The points of the top can be counted from left to right. -/
theorem exists_strictMono_topPosition :
    ∃ e : Fin (Nat.card (TopLabel L p v)) ≃ TopLabel L p v,
      StrictMono fun i => G.topPosition (e i).1 := by
  have : Finite (TopLabel L p v) := Subtype.finite
  let e₀ := (Finite.equivFin (TopLabel L p v)).symm
  refine ⟨(Tuple.sort fun i => G.topPosition (e₀ i).1).trans e₀, ?_⟩
  exact (Tuple.monotone_sort fun i => G.topPosition (e₀ i).1).strictMono_of_injective
    (((G.topPosition_injective.comp Subtype.val_injective).comp e₀.injective).comp
      (Equiv.injective _))

variable (L p v) in
/-- The points of the top from left to right. -/
def topLabelAt : Fin (Nat.card (TopLabel L p v)) ≃ TopLabel L p v :=
  G.exists_strictMono_topPosition.choose

/-- The points of the top are counted from left to right. -/
theorem strictMono_topPosition : StrictMono fun i => G.topPosition (G.topLabelAt L p v i).1 :=
  G.exists_strictMono_topPosition.choose_spec

/-- The points of the top stand right of the middle of the box. -/
theorem topPosition_mem_top (i : TopLabel L p v) :
    G.topPosition i.1 ∈ Ioo (-(39 / 32) : ℝ) (11 / 8) := by
  obtain ⟨q | d, hi⟩ := i
  · have hq : q.1.2.1 = false := hi
    have hl := legPosition_mem (Γ := Γ) G.base q.1.1
    have hs := abs_lt.1 (legSlot_mem (G := G) hq).2
    simp only [topPosition, Sum.elim_inl, slotEnd, hq, Bool.false_eq_true, if_false]
    constructor <;> linarith [hl.1, hl.2]
  · have hl := legPosition_mem (Γ := Γ) G.base d.1
    simp only [topPosition, Sum.elim_inr]
    constructor <;> linarith [hl.1, hl.2]

variable (L p v) in
/-- The row of the top of a stack: nothing beside the list of the signed colours of its points,
from left to right. -/
def topRow {C : Type w} (X : C) (dir : Bool) (up : E → Bool) (col : E → C) :
    FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.unit.tensor
    (listRow (List.ofFn fun i => G.stackPoint X dir up col (G.topLabelAt L p v i).1))

variable (L p v) in
/-- The place in the cube of a point of the top. -/
def topPlace (i : TopLabel L p v) : ℝ :=
  (1 + laneY (Nat.card (TopLabel L p v)) ((G.topLabelAt L p v).symm i)) / 2

/-- **Profiles with the places of the top row at the positions.** -/
theorem exists_topProfile {top : ℝ} (h : top ∈ Ioo (61 / 64 : ℝ) (5 / 4)) :
    ∃ K : StackProfile, K.upright 1 = top ∧
      ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1 := by
  set n := Nat.card (TopLabel L p v)
  set l : List (ℝ × ℝ) := (0, -(95 / 64)) :: (1 / 2, -(39 / 32)) ::
    ((List.ofFn fun j : Fin n =>
      ((1 + laneY n j) / 2, G.topPosition (G.topLabelAt L p v j).1)) ++ [(1, 11 / 8)]) with hl
  have hm := fun j : Fin n => G.topPosition_mem_top (G.topLabelAt L p v j)
  have hy := laneY_mem n
  obtain ⟨a, ha, ha', ham, hal⟩ := exists_bounded_interpolation (lo := -(3 / 2)) (hi := 3 / 2)
    (by norm_num) l (by
      refine List.pairwise_cons.2 ⟨fun q hq => ?_, List.pairwise_cons.2 ⟨fun q hq => ?_,
        List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i j hij =>
          ⟨by linarith [laneY_lt (n := n) (i := (i : ℕ)) (j := (j : ℕ)) hij j.2],
            G.strictMono_topPosition hij⟩, List.pairwise_singleton _ _, fun q hq r hr => ?_⟩⟩⟩
      · simp only [List.mem_cons, List.mem_append, List.mem_ofFn, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | ⟨j, rfl⟩ | rfl
        · norm_num
        · exact ⟨by linarith [(hy j).1], by linarith [(hm j).1]⟩
        · norm_num
      · simp only [List.mem_cons, List.mem_append, List.mem_ofFn, List.not_mem_nil,
          or_false] at hq
        rcases hq with ⟨j, rfl⟩ | rfl
        · exact ⟨by linarith [(hy j).1], (hm j).1⟩
        · norm_num
      · simp only [List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hq hr
        obtain ⟨j, rfl⟩ := hq
        subst hr
        exact ⟨by linarith [(hy j).2], (hm j).2⟩)
    (by
      intro q hq
      simp only [hl, List.mem_cons, List.mem_append, List.mem_ofFn, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | ⟨j, rfl⟩ | rfl
      · norm_num
      · norm_num
      · exact ⟨by linarith [(hm j).1], by linarith [(hm j).2]⟩
      · norm_num)
  obtain ⟨b, hb, hb', hbm, hbl⟩ := exists_bounded_interpolation
    (lo := -(1 / 2)) (hi := 5 / 4) (by norm_num)
    [(0, 0), (1 / 4, 25 / 32), (1 / 2, 61 / 64), (1, top)]
    (by norm_num; repeat' constructor
        all_goals linarith [h.1, h.2])
    (by simp; norm_num; constructor <;> linarith [h.1, h.2])
  refine ⟨⟨a, b, ha, hb, ha', hb', ham, hbm, hal (0, _) (by simp [hl]),
    hal (1 / 2, _) (by simp [hl]), hal (1, _) (by simp [hl]), hbl (0, _) (by simp),
    hbl (1 / 4, _) (by simp), hbl (1 / 2, _) (by simp)⟩, hbl (1, _) (by simp), fun i => ?_⟩
  have hi : (G.topPlace L p v i, G.topPosition i.1) ∈ l := by
    simp only [hl, List.mem_cons, List.mem_append, List.mem_ofFn]
    refine Or.inr (Or.inr (Or.inl ⟨(G.topLabelAt L p v).symm i, ?_⟩))
    simp [topPlace, n, Equiv.apply_symm_apply]
  exact hal _ hi

/-- In such coordinates a point of the top stands over its place. -/
theorem rowAt_topPosition {K : StackProfile}
    (hK : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    (i : TopLabel L p v) : K.rowAt (G.topPosition i.1) = G.topPlace L p v i := by
  rw [← hK i, K.rowAt_across]

/-- **The points of the top row** stand over the positions of the points of the top. -/
theorem mem_boundary_topRow {C : Type w}
    {X : C} {dir : Bool} {up : E → Bool} {col : E → C} {K : StackProfile}
    (hK : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (boundary (G.topRow L p v X dir up col)).pts ↔ ∃ i : TopLabel L p v,
      a = ((1 / 2, K.rowAt (G.topPosition i.1)), (1, 0),
        (G.stackPoint X dir up col i.1).1, (G.stackPoint X dir up col i.1).2) := by
  change a ∈ (Boundary.empty.tensor (boundary (listRow (List.ofFn fun j =>
    G.stackPoint X dir up col (G.topLabelAt L p v j).1)))).pts ↔ _
  rw [Boundary.empty_tensor_pts, iUnion_const, mem_image]
  simp only [mem_boundary_listRow_ofFn, G.rowAt_topPosition hK]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨G.topLabelAt L p v j, ?_⟩
    simp only [topPlace, Equiv.symm_apply_apply, Boundary.movePt, Block.rHalf, Block.app_rect,
      Block.lin_rect]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl) <;> simp
    ring
  · rintro ⟨i, rfl⟩
    refine ⟨_, ⟨(G.topLabelAt L p v).symm i, rfl⟩, ?_⟩
    simp only [topPlace, Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect,
      Equiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl) <;> simp
    ring

end ThickGraph

end LatticeConjectures.Skein
