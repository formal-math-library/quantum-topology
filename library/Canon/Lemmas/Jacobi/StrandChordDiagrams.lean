import Canon.Lemmas.Jacobi.SO3Weight
import Mathlib.Tactic.FinCases

/-!
# Chords and tripods on strands, and the weight system of the cross product on strands

A chord between two strands and a tripod with its legs on three strands are the simplest Jacobi
diagrams on a skeleton of strands. The weight system of the cross product, with a matrix entry of
the product of the matrices of the colours met along each strand, is a linear functional on the
space of diagrams on strands. Nothing here depends on the way diagrams are stacked, so these
diagrams and this functional can serve to test a product of diagrams.
-/

noncomputable section

namespace Jacobi

namespace SmallDiagram

/-- The graph of one chord: an edge joining the legs `0` and `1`, no trivalent vertex. -/
def chordGraph : Diagram Empty (Fin 2) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
  pair_pair := by rintro (⟨v, _⟩ | l) <;> simp
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim
    · fin_cases l <;> simp

/-- The chord between the sites `a` and `b`: one edge joining the leg `0`, placed at `a`, to the
leg `1`, placed at `b`, and no trivalent vertex. For `a = b` both legs lie at `a`, the leg `0`
first. -/
def strandChord {S : Type} [DecidableEq S] (a b : S) : TangleDiagram S where
  V := Empty
  L := Fin 2
  graph := chordGraph
  legs s := (if s = a then [0] else []) ++ (if s = b then [1] else [])
  legs_nodup s := by split_ifs <;> decide
  legs_disjoint s t hst := by
    intro x hx hx'
    fin_cases x
    · have h1 : s = a := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = a := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
    · have h1 : s = b := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = b := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
  legs_cover l := by
    fin_cases l
    · exact ⟨a, by simp⟩
    · exact ⟨b, by simp⟩
  linked_leg v := v.elim

/-- The tripod with its three legs at the sites `a`, `b`, `c`: one trivalent vertex whose
half-edge in slot `i` is joined to the leg `i`; the leg `0` lies at `a`, the leg `1` at `b` and
the leg `2` at `c`. -/
def strandTripod {S : Type} [DecidableEq S] (a b c : S) : TangleDiagram S where
  V := Unit
  L := Fin 3
  graph :=
    { pair := (Equiv.sumCongr (Equiv.punitProd (Fin 3)) (Equiv.punitProd (Fin 3)).symm).trans
        (Equiv.sumComm _ _)
      pair_pair := by rintro (⟨v, i⟩ | l) <;> rfl
      pair_ne := by rintro (⟨v, i⟩ | l) <;> simp }
  legs s := (if s = a then [0] else []) ++ ((if s = b then [1] else []) ++
    (if s = c then [2] else []))
  legs_nodup s := by split_ifs <;> decide
  legs_disjoint s t hst := by
    intro x hx hx'
    fin_cases x
    · have h1 : s = a := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = a := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
    · have h1 : s = b := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = b := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
    · have h1 : s = c := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = c := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
  legs_cover l := by
    fin_cases l
    · exact ⟨a, by simp⟩
    · exact ⟨b, by simp⟩
    · exact ⟨c, by simp⟩
  linked_leg v := ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

end SmallDiagram

section weight

variable (R : Type*) [CommRing R]

/-- The factor of a strand of the skeleton: the entry `(i, j)` of the product of the matrices of
the colours met along the strand. -/
def so3Entry (i j : Fin 3) (l : List (Fin 3)) : R :=
  (l.map (so3Matrix R)).prod i j

/-- The factor of a strand turns the exchange of two neighbouring colours into the contraction
with the alternating tensor. -/
theorem so3Entry_stu (i j : Fin 3) (m₁ m₂ : List (Fin 3)) (a b : Fin 3) :
    ∑ e, epsilon R e b a * so3Entry R i j (m₁ ++ e :: m₂) =
      so3Entry R i j (m₁ ++ a :: b :: m₂) - so3Entry R i j (m₁ ++ b :: a :: m₂) := by
  simp only [so3Entry, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← Matrix.sub_apply, ← mul_sub, ← mul_assoc, ← mul_assoc, ← sub_mul,
    ← sum_epsilon_smul_so3Matrix, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- The factor of a strand over any ring is the image of the integral one. -/
theorem so3Entry_intCast (i j : Fin 3) (l : List (Fin 3)) :
    so3Entry R i j l = ((so3Entry ℤ i j l : ℤ) : R) := by
  have h : ∀ a, so3Matrix R a = (Int.castRingHom R).mapMatrix (so3Matrix ℤ a) := by
    intro a
    ext i j
    simp [so3Matrix, epsilon]
  have h2 : (l.map (so3Matrix R)).prod =
      (Int.castRingHom R).mapMatrix (l.map (so3Matrix ℤ)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => h a)
  rw [so3Entry, so3Entry, h2]
  rfl

variable {S : Type} [Fintype S]

/-- The weight system of the cross product on diagrams on strands, with the entry `(i s, j s)`
of the product of the matrices of the colours met along the strand `s`. -/
def so3Strands (i j : S → Fin 3) : TangleSpace R (fun _ : S => SiteKind.interval) →ₗ[R] R :=
  TangleSpace.so3Lift R (fun _ : S => SiteKind.interval) (fun s => so3Entry R (i s) (j s))
    (fun _ h => by cases h) (fun _ _ _ h => congrArg _ (show _ = _ from h))
    (fun s _ => so3Entry_stu R (i s) (j s))

/-- The weight system on the class of a diagram on strands, through its integral state sum. -/
theorem so3Strands_of_intCast (i j : S → Fin 3) (D : TangleDiagram S) :
    so3Strands R i j (TangleSpace.of R _ D)
      = ((D.so3Sum (fun s => so3Entry ℤ (i s) (j s)) : ℤ) : R) := by
  rw [so3Strands, TangleSpace.so3Lift_of, ← TangleDiagram.so3Sum_intCast]
  congr 1
  funext s l
  exact so3Entry_intCast R (i s) (j s) l

end weight

namespace SmallDiagram

open TangleDiagram Diagram

/-- The edge to which a half-edge of two stacked chords belongs. -/
def stackChordEdge : HalfEdge (Empty ⊕ Empty) (Fin 2 ⊕ Fin 2) → Fin 2
  | Sum.inl (v, _) => v.elim (fun e => e.elim) (fun e => e.elim)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- Each of the two edges of two stacked chords has a half-edge. -/
theorem stackChordEdge_surjective : Function.Surjective stackChordEdge := by decide

/-- Two half-edges of two stacked chords belong to the same edge exactly when they are equal or
paired. -/
theorem stackChordEdge_eq_iff : ∀ x y : HalfEdge (Empty ⊕ Empty) (Fin 2 ⊕ Fin 2),
    stackChordEdge x = stackChordEdge y ↔ y = x ∨ y = (chordGraph.sum chordGraph).pair x := by
  decide

/-- The graph of a tripod: the half-edge in slot `i` of the one trivalent vertex is joined to the
leg `i`. -/
def strandTripodGraph : Diagram Unit (Fin 3) where
  pair := (Equiv.sumCongr (Equiv.punitProd (Fin 3)) (Equiv.punitProd (Fin 3)).symm).trans
    (Equiv.sumComm _ _)
  pair_pair := by rintro (⟨v, i⟩ | l) <;> rfl
  pair_ne := by rintro (⟨v, i⟩ | l) <;> simp

/-- The edge to which a half-edge of a tripod belongs: the edge that leaves the vertex by the
slot `i` ends at the leg `i`. -/
def tripodSlotEdge : HalfEdge Unit (Fin 3) → Fin 3
  | Sum.inl (_, i) => i
  | Sum.inr l => l

/-- Each of the three edges of a tripod has a half-edge. -/
theorem tripodSlotEdge_surjective : Function.Surjective tripodSlotEdge := by decide

/-- Two half-edges of a tripod belong to the same edge exactly when they are equal or paired. -/
theorem tripodSlotEdge_eq_iff : ∀ x y : HalfEdge Unit (Fin 3),
    tripodSlotEdge x = tripodSlotEdge y ↔ y = x ∨ y = strandTripodGraph.pair x := by
  decide

/-- The integral state sum of the tripod whose vertex sees the strands `1`, `2`, `0` in its
cyclic order, for the matrix entries `(1, 2)`, `(1, 0)`, `(2, 0)`. -/
theorem so3Sum_strandTripod_one_two_zero :
    ((strandTripod (1 : Fin 3) 2 0).so3Sum
      fun s => so3Entry ℤ (![1, 1, 2] s) (![2, 0, 0] s)) = 1 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ tripodSlotEdge tripodSlotEdge_surjective
    tripodSlotEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

end SmallDiagram

end Jacobi

end
