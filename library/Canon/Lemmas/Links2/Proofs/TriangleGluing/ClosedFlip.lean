/-
Flips of closed gluings of triangles and official flips of labelled triangles.
-/
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Boundary
import Canon.Lemmas.Topology.TriangleGluing.Flip
import Canon.Published2.SideLabelling.Flip

/-!
# Flips of a closed gluing of triangles

The proofs glue triangles along their sides by bijections of the corners, and flip the common side
of two triangles that are glued by the identity of the corners.  Officially a triangulation of an
oriented surface is given by the edges on the sides of its triangles, which are read
counterclockwise.  For an oriented gluing the flip of the proofs is the official one.

## Main definitions

* `Published2.Links.TriangleGluing.sideLabel`: the edges on the sides, read counterclockwise.
* `Published2.Links.TriangleGluing.edgeEquiv`: the edges before and after a flip.

## Main results

* `Published2.Links.TriangleGluing.isOrientation_flip`: a flip keeps an orientation.
* `Published2.Links.TriangleGluing.isFlip_flip`: the flip of the proofs is an official flip.
-/

open Equiv ClosedTriangleGluing

namespace Published2.Links.TriangleGluing

variable {α τ : Type}

/-- The edges on the sides of the triangles of a gluing with the orientation `σ`, read
counterclockwise: in the order of their numbers when the corners of the triangle are numbered
counterclockwise, and in the opposite order otherwise. -/
def sideLabel (L : ClosedTriangleGluing α) (σ : α → ℤˣ) (t : α) (k : Fin 3) : L.Edge :=
  L.edgeOf (t, if σ t = 1 then k else -k)

/-- The side after a flip that a side before it becomes.  The two sides of the old diagonal become
the sides of the new one. -/
def sideEquiv : Perm ((τ ⊕ Fin 2) × Fin 3) where
  toFun
    | (.inl t, a) => (.inl t, a)
    | (.inr i, a) => ![![(.inr 0, 0), (.inr 1, 1), (.inr 0, 1)],
        ![(.inr 0, 2), (.inr 1, 2), (.inr 1, 0)]] i a
  invFun
    | (.inl t, a) => (.inl t, a)
    | (.inr i, a) => ![![(.inr 0, 0), (.inr 0, 2), (.inr 1, 0)],
        ![(.inr 1, 2), (.inr 0, 1), (.inr 1, 1)]] i a
  left_inv := by
    rintro ⟨t | i, a⟩
    · rfl
    · fin_cases i <;> fin_cases a <;> rfl
  right_inv := by
    rintro ⟨t | i, a⟩
    · rfl
    · fin_cases i <;> fin_cases a <;> rfl

/-- An outer side becomes the side that the proofs give for it. -/
theorem sideEquiv_of_isOuter {s : (τ ⊕ Fin 2) × Fin 3} (hs : IsOuter s) :
    sideEquiv s = (flipTo s).1 := by
  obtain ⟨t | i, a⟩ := s
  · rfl
  · have ha : a ≠ 2 := hs rfl
    fin_cases i <;> fin_cases a <;> first | rfl | exact absurd rfl ha

variable {L : ClosedTriangleGluing (τ ⊕ Fin 2)}

/-- Glued sides become glued sides. -/
theorem sideEquiv_partner (h : L.CanFlip) (s : (τ ⊕ Fin 2) × Fin 3) :
    sideEquiv (L.partner s) = h.flip.partner (sideEquiv s) := by
  by_cases hs : IsOuter s
  · rw [sideEquiv_of_isOuter hs, sideEquiv_of_isOuter (h.isOuter_partner hs), (h.flip_flipTo hs).1]
  · obtain ⟨t | i, a⟩ := s
    · simp [IsOuter] at hs
    · obtain rfl : a = 2 := by simpa [IsOuter] using hs
      fin_cases i
      · exact (congrArg sideEquiv h.shared).trans h.flip_diagonal.1.symm
      · exact (congrArg sideEquiv h.shared'.1).trans h.flip_diagonal.2.2.1.symm

/-- The edges before and after a flip: the old diagonal becomes the new one, and the other edges
stay where they are. -/
noncomputable def edgeEquiv (h : L.CanFlip) : L.Edge ≃ h.flip.Edge :=
  Quotient.congr sideEquiv fun s t => by
    change (t = s ∨ t = L.partner s) ↔
      (sideEquiv t = sideEquiv s ∨ sideEquiv t = h.flip.partner (sideEquiv s))
    rw [← sideEquiv_partner h, sideEquiv.injective.eq_iff, sideEquiv.injective.eq_iff]

/-- The edge of a side before a flip becomes the edge of the side that it becomes. -/
theorem edgeEquiv_edgeOf (h : L.CanFlip) (s : (τ ⊕ Fin 2) × Fin 3) :
    edgeEquiv h (L.edgeOf s) = h.flip.edgeOf (sideEquiv s) :=
  rfl

variable {σ : τ ⊕ Fin 2 → ℤˣ}

/-- In an oriented gluing two triangles that are glued by the identity of the corners have their
corners numbered in opposite directions. -/
theorem orientation_one (h : L.CanFlip) (hσ : IsOrientation L σ) : σ (.inr 1) = -σ (.inr 0) := by
  have := hσ (.inr 0, 2)
  rw [h.shared_map, h.shared, map_one] at this
  generalize σ (.inr 0) = a at this ⊢
  generalize σ (.inr 1) = b at this ⊢
  revert a b
  decide

/-- The orientation after a flip: the two new triangles have their corners numbered in the direction
of the first of the old ones. -/
def orientationFlip (σ : τ ⊕ Fin 2 → ℤˣ) : τ ⊕ Fin 2 → ℤˣ :=
  Sum.elim (fun t => σ (.inl t)) fun _ => σ (.inr 0)

/-- The flip of an oriented gluing is oriented. -/
theorem isOrientation_flip (h : L.CanFlip) (hσ : IsOrientation L σ) :
    IsOrientation h.flip (orientationFlip σ) := by
  have h1 := orientation_one h hσ
  have key : ∀ s : (τ ⊕ Fin 2) × Fin 3, IsOuter s →
      orientationFlip σ (flipTo s).1.1 = Perm.sign (flipTo s).2 * σ s.1 := by
    rintro ⟨t | i, a⟩ hs
    · simp [flipTo, orientationFlip]
    · have ha : a ≠ 2 := hs rfl
      fin_cases i
      · simp [flipTo, orientationFlip]
      · simp [flipTo, orientationFlip, h1, Perm.sign_swap ha]
  intro s
  by_cases hs : IsNewOuter s
  · obtain ⟨k1, k2, -⟩ := flipTo_flipBack hs
    obtain ⟨e1, e2⟩ := h.flip_flipTo k1
    have e3 := key _ k1
    have e4 := key _ (h.isOuter_partner k1)
    rw [k2] at e1 e2 e3
    simp only at e1 e2 e3
    rw [e1, e2, e3, e4, map_mul, map_mul, hσ]
    rw [inv_inv, Perm.sign_inv]
    generalize Perm.sign (flipTo (L.partner (flipBack s).1)).2 = a
    generalize Perm.sign (flipBack s).2 = b
    generalize σ (flipBack s).1.1 = c
    generalize σ (L.partner (flipBack s).1).1 = d
    revert a b c d
    decide
  · obtain ⟨d1, d2, d3, d4⟩ := h.flip_diagonal
    obtain ⟨t | i, a⟩ := s
    · simp [IsNewOuter] at hs
    · fin_cases i <;> fin_cases a <;>
        simp [IsNewOuter, d1, d2, d3, d4, orientationFlip] at hs ⊢

/-- **The flip of the proofs is the official flip.**  Let two triangles of an oriented closed gluing
be glued by the identity of the corners along their sides opposite the corners `2`.  Then the edges
on the sides of the triangles after the flip of the proofs, read counterclockwise, are obtained from
those before it by the official flip of the common edge. -/
theorem isFlip_flip (h : L.CanFlip) (hσ : IsOrientation L σ) :
    SideLabelling.IsFlip (sideLabel L σ) (sideLabel h.flip (orientationFlip σ)) (edgeEquiv h)
      (L.edgeOf (.inr 0, 2)) := by
  have h1 := orientation_one h hσ
  have he : L.edgeOf (.inr 1, 2) = L.edgeOf (.inr 0, 2) := by
    rw [← h.shared, L.edgeOf_partner]
  have hd : h.flip.edgeOf (.inr 1, 0) = h.flip.edgeOf (.inr 0, 1) := by
    rw [← h.flip_diagonal.1, h.flip.edgeOf_partner]
  have n1 : (-1 : Fin 3) = 2 := rfl
  have n2 : (-2 : Fin 3) = 1 := rfl
  rcases Int.units_eq_one_or (σ (.inr 0)) with h0 | h0
  · rw [h0] at h1
    refine ⟨.inr 0, 2, .inr 1, 1, by simp, by simp [sideLabel, h0],
      by simpa [sideLabel, h1, n1] using he, Equiv.sumCongr (Equiv.refl _) (swap 0 1), ?_⟩
    rintro (t | i)
    · refine ⟨0, fun k => ?_⟩
      simp only [Surface.flipSide, reduceCtorEq, false_and, if_false, ite_self, add_zero]
      rfl
    · fin_cases i
      · refine ⟨1, fun k => ?_⟩
        fin_cases k <;> simp [Surface.flipSide, sideLabel, orientationFlip, h0, h1,
          edgeEquiv_edgeOf, sideEquiv, hd, n2]
      · refine ⟨0, fun k => ?_⟩
        fin_cases k <;> simp [Surface.flipSide, sideLabel, orientationFlip, h0, h1,
          edgeEquiv_edgeOf, sideEquiv, hd, n1]
  · rw [h0, neg_neg] at h1
    refine ⟨.inr 0, 1, .inr 1, 2, by simp, by simp [sideLabel, h0, n1],
      by simpa [sideLabel, h1] using he, Equiv.refl _, ?_⟩
    rintro (t | i)
    · refine ⟨0, fun k => ?_⟩
      simp only [Surface.flipSide, reduceCtorEq, false_and, if_false, ite_self, add_zero]
      rfl
    · refine ⟨1, fun k => ?_⟩
      fin_cases i <;> fin_cases k <;> simp [Surface.flipSide, sideLabel, orientationFlip, h0, h1,
        edgeEquiv_edgeOf, sideEquiv, hd, n1, n2]

end Published2.Links.TriangleGluing
