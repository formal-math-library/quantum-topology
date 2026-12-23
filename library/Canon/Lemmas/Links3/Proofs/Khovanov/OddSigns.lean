import Canon.Lemmas.Khovanov.Odd.PointSignExists
import Canon.Lemmas.Khovanov.Odd.TypeAssignments

/-!
# Signs of the odd Khovanov cube

The proofs of invariance of odd Khovanov homology work in the exterior algebra on the arcs of a
diagram, where a split is an inclusion and a merge is a product. The signs for this cube differ from
the official ones by the factor `Published3.Links.OddSigns.correction`, and the two conventions on
ladybug configurations are the official types X and Y.

## Main results

* `Published3.Links.OddSigns.splitDifference_eq_ι_arrowDiff`: the difference of the two circles of a
  split is that of the proofs.
* `Published3.Links.OddSigns.existsUnique_underTail`: the arrows of the proofs, given by an under
  dart at every crossing, are the official ones.
* `Published3.Links.OddSigns.isPointSign_true_iff`, `isPointSign_false_iff`: the signs of the proofs
  are the official assignments of type X and Y, multiplied by the factor.
-/

open Diagram Function KhovanovOdd OddKhovanov

namespace Published3.Links.OddSigns

universe u

variable {D : PD}

/-- **Differences of circles.** At every edge of the cube, the official difference of the two
circles at the turned arrow is the element of degree one given by the vector used in the proofs. -/
theorem splitDifference_eq_ι_arrowDiff (R : Type u) [CommRing R] (a : Arrows D) (e : Edge D) :
    splitDifference R a e = ExteriorAlgebra.ι R (arrowDiff R a e.target e.crossing) :=
  splitDifference_eq a e.2

/-- The factor between the two kinds of signs: `-1` to the number of crossings before that of the
edge that have the 1-smoothing and, if the edge splits a circle, to the number of circles at its
source. -/
def correction (e : Edge D) : ℤˣ :=
  (-1) ^ (Finset.univ.filter fun c => c < e.crossing ∧ e.source c = true).card *
    if e.IsSplit then (-1) ^ Fintype.card (D.Circle e.source) else 1

/-- The factor is that of the existence proof. -/
theorem val_correction (e : Edge D) :
    (correction e : ℤ) = parityCorrection D e.source e.crossing := by
  unfold correction parityCorrection KhovanovB.CubeCommutes.edgeSign
  by_cases h : e.IsSplit
  · rw [if_pos h, if_pos (show D.dartCircle _ (_, 0) = D.dartCircle _ (_, 2) from h)]
    push_cast
    rfl
  · rw [if_neg h, if_neg (show ¬ D.dartCircle _ (_, 0) = D.dartCircle _ (_, 2) from h)]
    push_cast
    rfl

/-- **Arrows.** Every choice of an under dart at every crossing is the choice of the under darts at
the tails of exactly one system of official arrows, each turned a quarter turn. -/
theorem existsUnique_underTail (k : D.Crossing → ZMod 4) (hk : ∀ c, D.isOver (c, k c) = false) :
    ∃! a : Arrows D, underTail a = k := by
  have hu : ∀ (a : Arrows D) c, underTail a c =
      if D.oddOver c then (if a c then 0 else 2) else if a c then 3 else 1 := fun a c => by
    have ht : a.turnedTail c = (c, if a c then 3 else 1) := by
      unfold Arrows.turnedTail Arrows.tail PD.rot
      cases a c <;> rfl
    unfold underTail
    rw [ht, D.isOver_eq]
    cases a c <;> cases D.oddOver c <;> rfl
  have key : ∀ (o : Bool) (i : ZMod 4), (decide (i = 1 ∨ i = 3) == o) = false →
      ∃ b : Bool, (if o then (if b then (0 : ZMod 4) else 2) else if b then 3 else 1) = i ∧
        ∀ b' : Bool, (if o then (if b' then (0 : ZMod 4) else 2) else if b' then 3 else 1) = i →
          b' = b := by
    decide
  choose a ha hua using fun c => key (D.oddOver c) (k c) ((D.isOver_eq c (k c)).symm.trans (hk c))
  exact ⟨a, funext fun c => (hu a c).trans (ha c), fun b hb => funext fun c =>
    hua c (b c) ((hu b c).symm.trans (congrFun hb c))⟩

/-- Signs of the proofs are signs with the prescribed product on every face, after the
correction. -/
theorem isPointSign_iff_forall_face (a : Arrows D) (ty : Bool) (ε : D.State → D.Crossing → ℤˣ) :
    IsPointSign D (underTail a) ty ε ↔ ∀ f : Face D,
      ((f.sign fun e => correction e * ε e.source e.crossing : ℤˣ) : ℤ) =
        squareSign D (underTail a) (!ty) f.source f.fst f.snd := by
  have hk := isOver_underTail a
  have hface : ∀ f : Face D, (((f.sign fun e => ε e.source e.crossing : ℤˣ) : ℤ) =
      pointSquare D (underTail a) ty f.source f.fst f.snd ↔
        ((f.sign fun e => correction e * ε e.source e.crossing : ℤˣ) : ℤ) =
          squareSign D (underTail a) (!ty) f.source f.fst f.snd) := fun f => by
    have hp : ((f.sign correction : ℤˣ) : ℤ) * (f.sign correction : ℤˣ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hs : f.sign (fun e => correction e * ε e.source e.crossing) =
        f.sign correction * f.sign fun e => ε e.source e.crossing := by
      simp only [Face.sign]
      ac_rfl
    have hc : ((f.sign correction : ℤˣ) : ℤ) *
        squareSign D (underTail a) (!ty) f.source f.fst f.snd =
          pointSquare D (underTail a) ty f.source f.fst f.snd := by
      rw [← parityCorrection_mul_squareSign hk ty f.fst_ne_snd f.source_fst f.source_snd]
      simp only [Face.sign, Units.val_mul, val_correction]
      rfl
    rw [hs, Units.val_mul, ← hc]
    constructor
    · intro h
      rw [h, ← mul_assoc, hp, one_mul]
    · intro h
      rw [← h, ← mul_assoc, hp, one_mul]
  constructor
  · exact fun h f => (hface f).1 (h f.source f.fst f.snd f.fst_ne_snd f.source_fst f.source_snd)
  · intro h s x y hxy hx hy
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact (hface ⟨s, x, y, hlt, hx, hy⟩).2 (h _)
    · obtain ⟨σ, hσ⟩ := exists_isPointSign D (underTail a) hk ty
      rw [← hσ s x y hxy hx hy]
      refine Eq.trans ?_ (((hface ⟨s, y, x, hlt, hy, hx⟩).2 (h _)).trans
        ((hσ s y x hxy.symm hy hx).symm.trans ?_))
      · exact congrArg Units.val (mul_comm _ _)
      · exact congrArg Units.val (mul_comm _ _)

/-- **Signs, first convention.** With the arrows given by under darts, the signs of the proofs with
the first convention on ladybug configurations are, after multiplication by the factor, exactly the
official assignments of type X. Only their values on the edges matter. -/
theorem isPointSign_true_iff (a : Arrows D) (ε : D.State → D.Crossing → ℤˣ) :
    IsPointSign D (underTail a) true ε ↔
      IsTypeXAssignment a fun e => correction e * ε e.source e.crossing := by
  rw [isPointSign_iff_forall_face]
  refine forall_congr' fun f => ⟨fun h => ⟨fun hf => Units.ext ?_, fun hf => Units.ext ?_⟩,
    fun h => ?_⟩
  · rw [h, Bool.not_true, squareSign_eq_one_of a false f (by simpa using hf), Units.val_one]
  · rw [h, Bool.not_true, squareSign_eq_neg_one_of a false f (by simpa using hf), Units.val_neg,
      Units.val_one]
  · rcases (face_type a f).1 with ht | ht | ht | ht
    · exact (congrArg Units.val (h.1 (Or.inl ht))).trans
        (squareSign_eq_one_of a false f (Or.inl ht)).symm
    · exact (congrArg Units.val (h.2 (Or.inl ht))).trans
        (squareSign_eq_neg_one_of a false f (Or.inl ht)).symm
    · exact (congrArg Units.val (h.1 (Or.inr ht))).trans
        (squareSign_eq_one_of a false f (Or.inr ht)).symm
    · exact (congrArg Units.val (h.2 (Or.inr ht))).trans
        (squareSign_eq_neg_one_of a false f (Or.inr ht)).symm

/-- **Signs, second convention.** With the other convention on ladybug configurations they are the
official assignments of type Y. -/
theorem isPointSign_false_iff (a : Arrows D) (ε : D.State → D.Crossing → ℤˣ) :
    IsPointSign D (underTail a) false ε ↔
      IsTypeYAssignment a fun e => correction e * ε e.source e.crossing := by
  rw [isPointSign_iff_forall_face]
  refine forall_congr' fun f => ⟨fun h => ⟨fun hf => Units.ext ?_, fun hf => Units.ext ?_⟩,
    fun h => ?_⟩
  · rw [h, Bool.not_false, squareSign_eq_one_of a true f (by simpa using hf), Units.val_one]
  · rw [h, Bool.not_false, squareSign_eq_neg_one_of a true f (by simpa using hf), Units.val_neg,
      Units.val_one]
  · rcases (face_type a f).1 with ht | ht | ht | ht
    · exact (congrArg Units.val (h.1 (Or.inl ht))).trans
        (squareSign_eq_one_of a true f (Or.inl ht)).symm
    · exact (congrArg Units.val (h.2 (Or.inl ht))).trans
        (squareSign_eq_neg_one_of a true f (Or.inl ht)).symm
    · exact (congrArg Units.val (h.2 (Or.inr ht))).trans
        (squareSign_eq_neg_one_of a true f (Or.inr ht)).symm
    · exact (congrArg Units.val (h.1 (Or.inr ht))).trans
        (squareSign_eq_one_of a true f (Or.inr ht)).symm

end Published3.Links.OddSigns
