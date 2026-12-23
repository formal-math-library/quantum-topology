/-
Codes of strands through a crossing set and a list of meetings with a ray.
-/
import Canon.Lemmas.Khovanov.CircleWeight
import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Strand codes and their top annular degree

A strand code has as nodes `n` meetings with a ray and the passages through `m` crossings, and
tells for every node the node that follows it along its strand.  The segments are named by the
node at which they start.  A state joins the segments at the crossings, as the oriented smoothing
does or the other way, and at every meeting the segment before to the segment after.  This is an
abstract cube of resolutions; it needs no planarity, so it can be compared between diagrams that
differ by crossings next to the ray.

## Main definitions and results

* `FloerLinks.GrigsbyNi.Seam.StrandCode`: the codes.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.TopGen`, `topMatrix`: the part of annular degree `n`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.injective_of_deg_eq`: with bounded weights no two
  meetings of a generator of degree `n` share a circle.
-/

open KhovanovB KhovanovB.CircleWeight Function

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam

/-- The nodes of a strand code: the meetings with the ray and the passages through crossings. -/
abbrev Node (n m : ℕ) : Type := Fin n ⊕ Fin m × Bool

/-- The successor of every node along its strand, and the oriented smoothing of every crossing. -/
structure StrandCode (n m : ℕ) where
  /-- The node that follows a node. -/
  succ : Equiv.Perm (Node n m)
  /-- The value of a state that smooths a crossing along the strands. -/
  oriented : Fin m → Bool

namespace StrandCode

variable {n m : ℕ} (S : StrandCode n m)

/-- The segment that ends at a node. -/
def inSeg (z : Node n m) : Node n m := S.succ.symm z

/-- The segment that ends at a node is followed by it. -/
theorem succ_inSeg (z : Node n m) : S.succ (S.inSeg z) = z := S.succ.apply_symm_apply z

/-- The elementary joins of segments in a state. -/
inductive Link (s : Fin m → Bool) : Node n m → Node n m → Prop
  | hit (j : Fin n) : Link s (S.inSeg (Sum.inl j)) (Sum.inl j)
  | straight (c : Fin m) (b : Bool) (h : s c = S.oriented c) :
      Link s (S.inSeg (Sum.inr (c, b))) (Sum.inr (c, !b))
  | turnedIn (c : Fin m) (h : s c ≠ S.oriented c) :
      Link s (S.inSeg (Sum.inr (c, true))) (S.inSeg (Sum.inr (c, false)))
  | turnedOut (c : Fin m) (h : s c ≠ S.oriented c) :
      Link s (Sum.inr (c, true)) (Sum.inr (c, false))

/-- Two segments lie on one circle of a state. -/
def Rel (s : Fin m → Bool) : Node n m → Node n m → Prop := Relation.EqvGen (S.Link s)

/-- The circles of a state. -/
def circleSetoid (s : Fin m → Bool) : Setoid (Node n m) :=
  Relation.EqvGen.setoid (S.Link s)

/-- The circles of a state. -/
abbrev Circle (s : Fin m → Bool) : Type := Quotient (S.circleSetoid s)

instance (s : Fin m → Bool) : DecidableEq (S.Circle s) := Classical.decEq _

instance (s : Fin m → Bool) : Fintype (S.Circle s) := Fintype.ofFinite _

/-- The circle of a segment. -/
def circ (s : Fin m → Bool) (y : Node n m) : S.Circle s := Quotient.mk _ y

/-- Two segments have one circle exactly when they are related. -/
theorem circ_eq_iff {s : Fin m → Bool} {y y' : Node n m} :
    S.circ s y = S.circ s y' ↔ S.Rel s y y' :=
  Quotient.eq (r := S.circleSetoid s)

/-- Every circle passes through a segment. -/
theorem circ_surjective (s : Fin m → Bool) : Surjective (S.circ s) :=
  Quotient.mk_surjective

/-- The weight of a segment: the sign of the meeting at which it starts. -/
def weight : Node n m → ℤ := Sum.elim (fun j => (-1) ^ (j : ℕ)) 0

/-- A generator: a state with a label on each of its circles. -/
abbrev Gen : Type := Σ s : Fin m → Bool, S.Circle s → Bool

/-- The annular degree of a generator. -/
def deg (x : S.Gen) : ℤ := annularDeg S.circ weight x

/-- The generators of annular degree `n`. -/
abbrev TopGen : Type := {x : S.Gen // S.deg x = n}

/-- The incidence matrix of the cube on the generators of degree `n`. -/
def topMatrix : Matrix S.TopGen S.TopGen ℤ :=
  Matrix.of fun x y => CubeCommutes.cubeIncidence S.circ
    (fun c => S.inSeg (Sum.inr (c, false))) (fun c => Sum.inr (c, false))
    CubeCommutes.mulCoeff CubeCommutes.comulCoeff x.1 y.1

/-- The dimension of the homology of degree `n` over a field, from the count of generators and
the rank of the differential. -/
def topDim (K : Type*) [Field K] : ℕ :=
  Fintype.card S.TopGen - 2 * (S.topMatrix.map fun z => (z : K)).rank

/-- Every circle of every state has weight `-1`, `0` or `1`. -/
def IsBounded : Prop := ∀ s C, |circleWeight (S.circ s) weight C| ≤ 1

/-- The weight of a circle is the alternating sum over the meetings on it. -/
theorem circleWeight_eq_sum (s : Fin m → Bool) (C : S.Circle s) :
    circleWeight (S.circ s) weight C =
      ∑ j : Fin n, if S.circ s (Sum.inl j) = C then (-1) ^ (j : ℕ) else 0 := by
  rw [circleWeight, Fintype.sum_sum_type]
  simp [weight]

/-- **With bounded weights the meetings of a generator of degree `n` lie on different circles.** -/
theorem injective_of_deg_eq (hS : S.IsBounded) {x : S.Gen} (hx : S.deg x = n) :
    Injective fun j : Fin n => S.circ x.1 (Sum.inl j) := by
  classical
  set f : Fin n → S.Circle x.1 := fun j => S.circ x.1 (Sum.inl j)
  by_contra hf
  have hlt : (Finset.univ.image f).card < n := by
    have hne : (Finset.univ.image f).card ≠ (Finset.univ : Finset (Fin n)).card := fun h =>
      hf fun a b hab => Finset.card_image_iff.1 h (Finset.mem_univ a) (Finset.mem_univ b) hab
    have h2 := lt_of_le_of_ne (Finset.card_image_le (f := f)) hne
    simpa using h2
  have hle : S.deg x ≤ ((Finset.univ.image f).card : ℤ) := by
    rw [deg, annularDeg, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image f)) fun C _ hC => ?_]
    · refine Finset.sum_le_sum fun C _ => ?_
      have h1 := hS x.1 C
      have h0 := abs_nonneg (circleWeight (S.circ x.1) weight C)
      unfold labelSign
      split_ifs <;> simp <;> omega
    · rw [S.circleWeight_eq_sum, Finset.sum_eq_zero fun j _ => if_neg fun h =>
        hC (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩), abs_zero, zero_mul]
  omega

end StrandCode

end FloerLinks.GrigsbyNi.Seam
