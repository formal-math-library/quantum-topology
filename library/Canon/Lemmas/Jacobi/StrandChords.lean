import Canon.Jacobi.StackDiagram
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.Stack
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Mathlib.Tactic.FinCases

/-!
# Products of chords on strands and a weight system that separates them

The weight system of the cross product, with a matrix entry of the product of the matrices of the
colours met along each strand, tells the two ways of stacking the chords `0 — 1` and `1 — 2` on
three strands apart; their difference is a tripod.
-/

noncomputable section

namespace Jacobi

namespace SmallDiagram

open TangleDiagram Diagram

/-- The integral state sum of the chord `0 — 1` followed by the chord `1 — 2` on three strands,
for the matrix entries `(1, 2)`, `(1, 0)`, `(2, 0)`. -/
theorem so3Sum_stack_chord01_chord12 :
    (((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)).so3Sum
      fun s => so3Entry ℤ (![1, 1, 2] s) (![2, 0, 0] s)) = 1 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ stackChordEdge stackChordEdge_surjective
    stackChordEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The integral state sum of the chord `1 — 2` followed by the chord `0 — 1` on three strands,
for the matrix entries `(1, 2)`, `(1, 0)`, `(2, 0)`. -/
theorem so3Sum_stack_chord12_chord01 :
    (((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)).so3Sum
      fun s => so3Entry ℤ (![1, 1, 2] s) (![2, 0, 0] s)) = 0 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ stackChordEdge stackChordEdge_surjective
    stackChordEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- On three strands, the chord `0 — 1` followed by the chord `1 — 2` and the same two chords in
the other order have different classes: the weight system of the cross product separates them. -/
theorem of_stack_chord01_chord12_ne (k : Type*) [CommRing k] [Nontrivial k] :
    TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2))
      ≠ TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)) := by
  intro h
  have h1 := congrArg (so3Strands k ![1, 1, 2] ![2, 0, 0]) h
  rw [so3Strands_of_intCast, so3Strands_of_intCast, so3Sum_stack_chord01_chord12,
    so3Sum_stack_chord12_chord01] at h1
  norm_num at h1

/-- The vertex made by merging two legs of two stacked chords, as the vertex of the tripod. -/
def fuseStackVertex : Option (Empty ⊕ Empty) ≃ Unit where
  toFun _ := ()
  invFun _ := none
  left_inv o := by
    rcases o with _ | (o | o)
    · rfl
    · exact o.elim
    · exact o.elim
  right_inv _ := rfl

/-- The legs of two stacked chords in which the first leg of the second chord is merged into the
second leg of the first, as the legs of the tripod: the remaining leg, then the other leg of the
second chord, then the other leg of the first chord. -/
def fuseStackLeg : {l : Fin 2 ⊕ Fin 2 // l ≠ Sum.inr 0} ≃ Fin 3 where
  toFun l := Sum.elim (fun i => if i = 0 then 2 else 0) (fun _ => 1) l.1
  invFun i := if i = 0 then ⟨Sum.inl 1, by decide⟩ else
    if i = 1 then ⟨Sum.inr 1, by decide⟩ else ⟨Sum.inl 0, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- On three strands, merging the two legs that the chord `0 — 1` followed by the chord `1 — 2`
has on the strand `1` gives the tripod with legs on the strands `1`, `2`, `0`. -/
theorem iso_fuse_stack_chord_strandTripod :
    Iso (fun _ : Fin 3 => SiteKind.interval)
      (((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)).fuse (Sum.inl (1 : Fin 2))
        (Sum.inr (0 : Fin 2)) Sum.inl_ne_inr)
      (strandTripod (1 : Fin 3) 2 0) := by
  refine ⟨fuseStackVertex, fuseStackLeg, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ rfl

/-- On three strands, exchanging the two legs that the chord `0 — 1` followed by the chord
`1 — 2` has on the strand `1` gives the chord `1 — 2` followed by the chord `0 — 1`. -/
theorem iso_permLegs_stack_chord :
    Iso (fun _ : Fin 3 => SiteKind.interval)
      (((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)).permLegs
        (Equiv.swap (Sum.inl (1 : Fin 2)) (Sum.inr (0 : Fin 2))))
      ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)) := by
  refine ⟨Equiv.sumComm Empty Empty, Equiv.sumComm (Fin 2) (Fin 2), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l
    · exact v.elim
    · exact v.elim
    · rcases l with l | l <;> fin_cases l <;> rfl
  · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ rfl

/-- The commutator of the chords `0 — 1` and `1 — 2` on three strands is a tripod: the class of
the first chord followed by the second, minus the class of the second followed by the first, is
the class of the tripod whose vertex sees the strands `1`, `2`, `0` in its cyclic order. -/
theorem of_stack_chord_sub_of_stack_chord (k : Type*) [CommRing k] :
    TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2))
      - TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval)
        ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1))
      = TangleSpace.of k (fun _ : Fin 3 => SiteKind.interval) (strandTripod (1 : Fin 3) 2 0) := by
  have h1 := TangleSpace.of_stu (k := k) (κ := fun _ : Fin 3 => SiteKind.interval)
    ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2)) (s := 1)
    (l₁ := []) (l₂ := []) (p := Sum.inl (1 : Fin 2)) (q := Sum.inr (0 : Fin 2)) Sum.inl_ne_inr
    (Or.inl rfl) rfl
  rw [TangleSpace.of_iso iso_fuse_stack_chord_strandTripod,
    TangleSpace.of_iso iso_permLegs_stack_chord, h1]

end SmallDiagram

end Jacobi

end
