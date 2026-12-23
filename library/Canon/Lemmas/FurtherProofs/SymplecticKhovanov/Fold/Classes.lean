/-
Graded submanifolds up to isotopy, with the ranks of their Floer cohomology.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Invariance
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Made

/-!
# Graded submanifolds up to isotopy

A braid carries a class of isotopic submanifolds to one class, and a small arc may be added to a
class.  The ranks of the Floer cohomology depend on the classes only.

## Main definitions

* `SeidelSmith.isotopy`: graded submanifolds up to isotopy.
* `SeidelSmith.twistClass`, `SeidelSmith.cupClass`: half twists and small arcs.
* `SeidelSmith.rankClass`: the ranks of the cohomology.

## Main results

* `SeidelSmith.SameFloer.rankClass_eq`: pairs with the same cohomology have the same ranks.
-/

open EmbeddedKahler SymplecticKhovanov Braid
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace SeidelSmith

variable {n m : ℕ} {A B : GradedSubmanifold n}

/-- Graded submanifolds over at least two points are equivalent when they are isotopic. -/
def isotopy : Setoid (Σ n : {n : ℕ // 1 ≤ n}, GradedSubmanifold n.1) where
  r X Y := ∃ h : X.1 = Y.1, Carries 1 (h ▸ X.2) Y.2
  iseqv := {
    refl := fun ⟨_, A⟩ => ⟨rfl, carries_one A⟩
    symm := by
      rintro ⟨n, A⟩ ⟨m, B⟩ ⟨h, H⟩
      obtain rfl : n = m := h
      exact ⟨rfl, by simpa using H.inv⟩
    trans := by
      rintro ⟨n, A⟩ ⟨m, B⟩ ⟨l, C⟩ ⟨h, H⟩ ⟨h', H'⟩
      obtain rfl : n = m := h
      obtain rfl : n = l := h'
      exact ⟨rfl, by simpa using H.mul H'⟩ }

/-- The class of a graded submanifold up to isotopy. -/
def GradedSubmanifold.toClass (A : GradedSubmanifold n) (hn : 1 ≤ n) : Quotient isotopy :=
  Quotient.mk isotopy ⟨⟨n, hn⟩, A⟩

theorem toClass_eq_iff (hn : 1 ≤ n) : A.toClass hn = B.toClass hn ↔ Carries 1 A B := by
  rw [GradedSubmanifold.toClass, GradedSubmanifold.toClass, Quotient.eq]
  exact ⟨fun ⟨_, H⟩ => H, fun H => ⟨rfl, H⟩⟩

theorem exists_toClass_eq (X : Quotient isotopy) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (A : GradedSubmanifold n), A.toClass hn = X := by
  obtain ⟨⟨⟨n, hn⟩, A⟩, rfl⟩ := Quotient.exists_rep X
  exact ⟨n, hn, A, rfl⟩

/-- Half the number of the points. -/
def sizeClass : Quotient isotopy → ℕ :=
  Quotient.lift (fun X => X.1.1) fun _ _ h => congrArg Subtype.val h.1

/-- A half twist of a class. -/
def twistClass (j : ℕ) (b : Bool) : Quotient isotopy → Quotient isotopy :=
  Quotient.map' (fun X => ⟨X.1, (exists_carries X.1.2 (halfTwist X.1 j b) X.2).choose⟩) (by
    rintro ⟨n, A⟩ ⟨m, B⟩ ⟨h, H⟩
    obtain rfl : n = m := h
    refine ⟨rfl, ?_⟩
    simpa using ((exists_carries n.2 (halfTwist n j b) A).choose_spec.inv.mul H).mul
      (exists_carries n.2 (halfTwist n j b) B).choose_spec)

theorem twistClass_toClass (hn : 1 ≤ n) {j : ℕ} {b : Bool} (h : Carries (halfTwist n j b) A B) :
    twistClass j b (A.toClass hn) = B.toClass hn :=
  (toClass_eq_iff hn).2 (by
    simpa using (exists_carries hn (halfTwist n j b) A).choose_spec.inv.mul h)

/-- A class with a small arc. -/
def cupClass (i : ℕ) : Quotient isotopy → Quotient isotopy :=
  Quotient.map' (fun X => ⟨⟨X.1 + 1, by omega⟩,
    (exists_isArc X.1.2 (min_le_right i (2 * X.1)) X.2).choose⟩) (by
    rintro ⟨n, A⟩ ⟨m, B⟩ ⟨h, H⟩
    obtain rfl : n = m := h
    exact ⟨rfl, (exists_isArc n.2 (min_le_right i (2 * n)) A).choose_spec.carries_one n.2
      (min_le_right i (2 * n)) (exists_isArc n.2 (min_le_right i (2 * n)) B).choose_spec H⟩)

theorem cupClass_toClass (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) {L : GradedSubmanifold (n + 1)}
    (h : IsArc i A L) : cupClass i (A.toClass hn) = L.toClass (by omega) :=
  (toClass_eq_iff _).2 ((exists_isArc hn (min_le_right i (2 * n)) A).choose_spec.carries_one hn
    (min_le_right i (2 * n)) ((min_eq_left hi).symm ▸ h) (carries_one A))

/-- The ranks of the Floer cohomology of two classes, in degrees moved by half the number of the
points. -/
def rankClass (F : Type) [Field F] (X Y : Quotient isotopy) (k : ℤ) : ℕ :=
  sInf {r | ∃ (n : ℕ) (hn : 1 ≤ n) (A B : GradedSubmanifold n) (D : A.Data B)
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet), A.toClass hn = X ∧ B.toClass hn = Y ∧
      r = Module.finrank F (D.cohomologyOver F o (k + n))}

theorem rankClass_toClass (F : Type) [Field F] (hn : 1 ≤ n) (D : A.Data B)
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet)
    (k : ℤ) : rankClass F (A.toClass hn) (B.toClass hn) k =
      Module.finrank F (D.cohomologyOver F o (k + n)) := by
  have : {r | ∃ (m : ℕ) (hm : 1 ≤ m) (A' B' : GradedSubmanifold m) (D : A'.Data B')
      (o : CoherentOrientation {D.J} D.firstSet D.secondSet), A'.toClass hm = A.toClass hn ∧
      B'.toClass hm = B.toClass hn ∧
        r = Module.finrank F (D.cohomologyOver F o (k + m))} =
      {Module.finrank F (D.cohomologyOver F o (k + n))} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨n, hn, A, B, D, o, rfl, rfl, rfl⟩, ?_⟩
    rintro _ ⟨m, hm, A', B', D', o', hA, hB, rfl⟩
    obtain rfl : m = n := congrArg sizeClass hA
    obtain ⟨e⟩ := sameFloer_of_carries F hn ((toClass_eq_iff hn).1 hA) ((toClass_eq_iff hn).1 hB)
      D' D o' o (k + m)
    rw [add_zero] at e
    exact e.finrank_eq
  rw [rankClass, this, csInf_singleton]

/-- Pairs with the same cohomology have the same ranks. -/
theorem SameFloer.rankClass_eq {F : Type} [Field F] (hn : 1 ≤ n) (hm : 1 ≤ m)
    {A' B' : GradedSubmanifold m} (h : SameFloer F A B A' B' (m - n)) :
    rankClass F (A'.toClass hm) (B'.toClass hm) = rankClass F (A.toClass hn) (B.toClass hn) := by
  obtain ⟨D, ⟨o⟩⟩ := exists_orientations hn A B
  obtain ⟨D', ⟨o'⟩⟩ := exists_orientations hm A' B'
  funext k
  obtain ⟨e⟩ := h D D' o o' (k + n)
  rw [rankClass_toClass F hn D o, rankClass_toClass F hm D' o', e.finrank_eq,
    add_assoc, add_sub_cancel]

end SeidelSmith
