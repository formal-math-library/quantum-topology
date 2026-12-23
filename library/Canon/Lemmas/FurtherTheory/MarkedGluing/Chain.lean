/-
Chains of starrings given by numbers.
-/
import Canon.Lemmas.FurtherTheory.MarkedGluing.Starring
import Mathlib.Data.List.Chain

/-!
# Chains of starrings

Two gluings with marked edges that are joined by a chain of gluings, of each two consecutive ones
one being a starring of the other, have homeomorphic pairs.  The gluings and the starrings of a
chain are given by numbers, and the chain is checked by evaluation.

## Main definitions

* `FurtherTheory.MarkedGluing.ofCode`: a gluing given by numbers.
* `FurtherTheory.MarkedGluing.Link`: a gluing with its starring with the one before it.
* `FurtherTheory.MarkedGluing.Link.Joins`: the starring is one.

## Main results

* `FurtherTheory.MarkedGluing.Link.exists_homeomorph`: the ends of a chain have homeomorphic pairs.
-/

open Set

namespace FurtherTheory.MarkedGluing

instance {n : ℕ} (G : MarkedGluing n) : Decidable G.IsPaired := by
  unfold IsPaired
  infer_instance

instance {n m : ℕ} (G : MarkedGluing n) (C : MarkedGluing m) (D : Starring n m) :
    Decidable (IsStarring G C D) := by
  unfold IsStarring
  infer_instance

/-- A gluing given by one number for each tetrahedron.  The last four blocks of four hexadecimal
digits belong to the faces: the tetrahedron across, and where the corners go, in base `4`.  The
digits before them have a bit for each pair of corners with a marked edge. -/
def ofCode (n : ℕ) (L : List ℕ) : MarkedGluing (n + 1) where
  next t a := Fin.ofNat (n + 1) (L.getD t 0 / 2 ^ (16 * a.val + 8) % 2 ^ 8)
  perm t a c := Fin.ofNat 4 (L.getD t 0 / 2 ^ (16 * a.val + 2 * c))
  mark t a b := (L.getD t 0).testBit (64 + 4 * a + b)

/-- A gluing in a chain, with its starring with the gluing before. -/
structure Link where
  /-- Whether the gluing is finer than the one before. -/
  isFine : Bool
  /-- The number of the last tetrahedron. -/
  last : ℕ
  /-- The numbers of the gluing. -/
  code : List ℕ
  /-- The corners with the new vertex as barycentre, four bits for each tetrahedron. -/
  star : ℕ
  /-- The pieces: the tetrahedron, then in base `4` the corner that the new vertex replaces and the
  corners that are kept or replaced. -/
  pieces : List ℕ

namespace Link

variable (l : Link)

/-- The gluing of a link. -/
abbrev gluing : MarkedGluing (l.last + 1) :=
  ofCode l.last l.code

/-- The starring of a link. -/
def starring (n m : ℕ) : Starring (n + 1) (m + 1) where
  base k := Fin.ofNat (n + 1) (l.pieces.getD k 0 / 2 ^ 10)
  cut k := Fin.ofNat 4 (l.pieces.getD k 0 / 2 ^ 8)
  label k c := Fin.ofNat 4 (l.pieces.getD k 0 / 2 ^ (2 * c.val))
  star t i := l.star.testBit (4 * t + i)

/-- The starring joins the gluing to a given one. -/
def Joins {n : ℕ} (G : MarkedGluing (n + 1)) : Prop :=
  if l.isFine then G.IsPaired ∧ IsStarring G l.gluing (l.starring n l.last)
  else l.gluing.IsPaired ∧ IsStarring l.gluing G (l.starring l.last n)

instance {n : ℕ} (G : MarkedGluing (n + 1)) : Decidable (l.Joins G) := by
  unfold Joins
  infer_instance

variable {l} {n : ℕ} {G : MarkedGluing (n + 1)}

/-- Joined gluings have homeomorphic pairs. -/
theorem Joins.exists_homeomorph (h : l.Joins G) :
    ∃ φ : G.Space ≃ₜ l.gluing.Space, φ '' G.markedSet = l.gluing.markedSet := by
  unfold Joins at h
  split_ifs at h
  · obtain ⟨φ, hφ⟩ := h.2.exists_homeomorph h.1
    exact ⟨φ.symm, hφ ▸ φ.toEquiv.symm_image_image _⟩
  · exact h.2.exists_homeomorph h.1

/-- **The ends of a chain have homeomorphic pairs.** -/
theorem exists_homeomorph {L : List Link} (h : l.Joins G)
    (hL : (l :: L).IsChain fun l l' => l'.Joins l.gluing) :
    ∃ φ : G.Space ≃ₜ (L.getLastD l).gluing.Space,
      φ '' G.markedSet = (L.getLastD l).gluing.markedSet := by
  induction L generalizing l n with
  | nil => exact h.exists_homeomorph
  | cons l' L ih =>
    rw [List.getLastD_cons]
    obtain ⟨φ, hφ⟩ := h.exists_homeomorph
    obtain ⟨ψ, hψ⟩ := ih (List.isChain_cons_cons.1 hL).1 (List.isChain_cons_cons.1 hL).2
    exact ⟨φ.trans ψ, by rw [← hψ, ← hφ, image_image]; rfl⟩

end Link

end FurtherTheory.MarkedGluing
