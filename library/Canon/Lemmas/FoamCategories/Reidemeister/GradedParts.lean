/-
Maps between corners in all placed diagrams that move the degree by a fixed amount.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.FlatShift
import Canon.Lemmas.FoamCategories.Reidemeister.RigidCorners
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedMatch

/-!
# Graded maps in the disc of a third move

A map between two corners, given by one list of pieces in all placed diagrams, may move the degree
of the cubes by a fixed amount, as the maps of the cubes and of their matching do.  Such maps
compose.  The degree of the cubes and that of foams differ by the number of thick edges, so a map
between rigid corners is zero if it lowers the former by too much.

* `FoamCat.IsGradedPart`: these maps, with `FoamCat.IsGradedPart.comp`.
* `FoamCat.isGradedPart_of_mem_part`: maps that keep the degree of foams.
* `FoamCat.IsGradedPart.eq_zero_of_lt`: **maps of small degree between rigid corners are zero.**

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove
open KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {l l' l'' : Bool} {x y z : BraidCorner} {n n' : ℤ}

/-- A map between corners in all placed diagrams that is made of pieces in the disc, the same in
all diagrams, and moves the degree by `n`. -/
def IsGradedPart (l l' : Bool) (n : ℤ) {x y : BraidCorner}
    (φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y) : Prop :=
  HasTerms (fun P o => φ P o) ∧ ∀ (P : Placed) o j v,
    v ∈ (cubeFamily P.uncoloured P.split (braidThree l) N ℤ).part o x j →
      φ P o v ∈ (cubeFamily P.uncoloured P.split (braidThree l') N ℤ).part o y (j + n)

variable {φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
  {ψ : ∀ (P : Placed) o, PlacedSpace P N l' o y →ₗ[SymPoly N ℤ] PlacedSpace P N l'' o z}

/-- Composites move the degree by the sum. -/
theorem IsGradedPart.comp (hψ : IsGradedPart l' l'' n' ψ) (hφ : IsGradedPart l l' n φ) :
    IsGradedPart l l'' (n + n') fun P o => ψ P o ∘ₗ φ P o :=
  ⟨hψ.1.comp hφ.1, fun P o j v hv => by
    rw [← add_assoc]
    exact hψ.2 P o _ _ (hφ.2 P o j v hv)⟩

/-- Maps that also commute with the steps outside are graded. -/
theorem isGradedPart_of_isShiftedPart (h : HasTerms fun P o => φ P o)
    (hφ : ∀ P, IsShiftedPart (P := P) l l' n (φ P)) : IsGradedPart l l' n φ :=
  ⟨h, fun P => (hφ P).1⟩

/-- **The power of `q` of a corner** counts its thick edges. -/
theorem stateShift_placedState (P : Placed) (l l' : Bool) (o : Fin P.m → Fin 2)
    (x y : BraidCorner) : P.E.stateShift N (placedState P l o x) + x.height =
      P.E.stateShift N (placedState P l' o y) + y.height := by
  have key : ∀ l (x : BraidCorner), P.E.stateShift N (placedState P l o x) + x.height =
      ∑ c, P.E.crossingSign c * ((N : ℤ) - 1) + ∑ i, P.E.crossingSign (P.split (.inl i)) * o i :=
      fun l x => by
    have hx : ∑ i, ((x.mask i : Fin 2) : ℤ) + x.height = 0 := by
      revert x
      decide
    have hs := x.sum_choice (braidThree l) fun a => P.E.crossingSign (P.split (.inr a))
    have hp : ∀ i, P.E.crossingSign (P.split (.inr (braidThree l i))) = 1 := fun i =>
      if_pos (P.isPositive_three l i)
    simp only [hp, one_mul] at hs
    rw [stateShift_of_isUncoloured P.uncoloured]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← P.split.sum_comp fun c => P.E.crossingSign c * ((placedState P l o x c : ℕ) : ℤ),
      Fintype.sum_sum_type]
    simp only [(val_placedState P l o x).1, (val_placedState P l o x).2]
    linarith
  rw [key, key]

/-- **Maps that keep the degree of foams** move that of the cubes by the number of thick edges. -/
theorem isGradedPart_of_mem_part (h : HasTerms fun P o => φ P o)
    (hφ : ∀ P o k v, v ∈ StateSpace.part N ℤ _ k → φ P o v ∈ StateSpace.part N ℤ _ k) :
    IsGradedPart l l' (x.height - y.height) φ := by
  refine ⟨h, fun P o j v hv => ?_⟩
  have e := stateShift_placedState (N := N) P l l' o x y
  show _ ∈ StateSpace.part N ℤ _ (j + (x.height - y.height) - P.E.stateShift N _)
  rw [show j + (x.height - y.height) - P.E.stateShift N (placedState P l' o y) =
    j - P.E.stateShift N (placedState P l o x) by linarith]
  exact hφ P o _ v hv

/-- **Maps of small degree between rigid corners are zero.** -/
theorem IsGradedPart.eq_zero_of_lt (h : IsGradedPart l l' n φ) (hx : IsRigid x) (hy : IsRigid y)
    (hn : n < x.height - y.height) (P : Placed) (o : Fin P.m → Fin 2) : φ P o = 0 := by
  have e := stateShift_placedState (N := N) P l l' o x y
  refine eq_zero_of_neg h.1 hx hy (d := n - (x.height - y.height)) (by omega) fun j v hv => ?_
  set s := P.E.stateShift N (placedState P l o x)
  set s' := P.E.stateShift N (placedState P l' o y)
  have k := h.2 P o (j + s) v (by
    show v ∈ StateSpace.part N ℤ _ (j + s - s)
    rwa [add_sub_cancel_right])
  change _ ∈ StateSpace.part N ℤ _ (j + s + n - s') at k
  rwa [show j + s + n - s' = j + (n - (x.height - y.height)) by linarith] at k

/-! ### The maps of the cubes -/

/-- The steps of a cube. -/
theorem isGradedPart_step {i : Fin 3} (h : IsDrop i x y) :
    IsGradedPart l l 0 (fun P o => (placedCube P N l o).down h) ∧
      IsGradedPart l l 2 fun P o => (placedCube P N l o).up h :=
  ⟨isGradedPart_of_isShiftedPart (hasTerms_down l h) fun _ => isShiftedPart_down l h,
    isGradedPart_of_isShiftedPart (hasTerms_up l h) fun _ => isShiftedPart_up l h⟩

/-- The section and the retraction. -/
theorem isGradedPart_middleMaps : IsGradedPart l l 0 (fun P o => (placedCube P N l o).sec) ∧
    IsGradedPart l l (-2) fun P o => (placedCube P N l o).ret :=
  ⟨isGradedPart_of_isShiftedPart (hasTerms_middleMaps l).1 fun _ => (isShiftedPart_middleMaps l).1,
    isGradedPart_of_isShiftedPart (hasTerms_middleMaps l).2 fun _ => (isShiftedPart_middleMaps l).2⟩

/-- The turn and the way back. -/
theorem isGradedPart_turn : IsGradedPart l l 0 (fun P o => (placedCube P N l o).turn) ∧
    IsGradedPart l l 0 fun P o => (placedCube P N l o).turnBack := by
  obtain ⟨d, u⟩ := isGradedPart_step (N := N) (l := l) (show IsDrop 0 .ac .c by decide)
  obtain ⟨s, r⟩ := isGradedPart_middleMaps (N := N) (l := l)
  have t := d.comp s
  have b := r.comp u
  rw [add_zero] at t
  rw [add_neg_cancel] at b
  exact ⟨t, b⟩

/-- The maps between equal webs with one thick edge, and their inverses. -/
theorem isGradedPart_matchedEdge :
    (IsGradedPart true false 0 (fun P o => (placedMatch P N o).b.toLinearMap) ∧
      IsGradedPart false true 0 fun P o => (placedMatch P N o).b.symm.toLinearMap) ∧
    IsGradedPart true false 0 (fun P o => (placedMatch P N o).c.toLinearMap) ∧
      IsGradedPart false true 0 fun P o => (placedMatch P N o).c.symm.toLinearMap := by
  obtain ⟨-, -, ⟨b, b'⟩, ⟨c, c'⟩, -⟩ := hasTerms_placedMatch (N := N)
  exact ⟨⟨isGradedPart_of_isShiftedPart b fun _ => isShiftedPart_placedMatch.2.2.1.1,
      isGradedPart_of_isShiftedPart b' fun _ => isShiftedPart_placedMatch.2.2.1.2⟩,
    isGradedPart_of_isShiftedPart c fun _ => isShiftedPart_placedMatch.2.2.2.1.1,
    isGradedPart_of_isShiftedPart c' fun _ => isShiftedPart_placedMatch.2.2.2.1.2⟩

/-- The maps between equal webs with two thick edges, and their inverses. -/
theorem isGradedPart_matchedPair :
    (IsGradedPart true false 0 (fun P o => (placedMatch P N o).ab.toLinearMap) ∧
      IsGradedPart false true 0 fun P o => (placedMatch P N o).ab.symm.toLinearMap) ∧
    IsGradedPart true false 0 (fun P o => (placedMatch P N o).bc.toLinearMap) ∧
      IsGradedPart false true 0 fun P o => (placedMatch P N o).bc.symm.toLinearMap := by
  obtain ⟨-, ⟨⟨a, a'⟩, b, b'⟩, -⟩ := hasTerms_placedMatch (N := N)
  exact ⟨⟨isGradedPart_of_isShiftedPart a fun _ => isShiftedPart_placedMatch.2.1.1.1,
      isGradedPart_of_isShiftedPart a' fun _ => isShiftedPart_placedMatch.2.1.1.2⟩,
    isGradedPart_of_isShiftedPart b fun _ => isShiftedPart_placedMatch.2.1.2.1,
    isGradedPart_of_isShiftedPart b' fun _ => isShiftedPart_placedMatch.2.1.2.2⟩

end FoamCat
