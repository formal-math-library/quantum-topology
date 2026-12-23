/-
The triangulation of a bent surface by centres, corners and midpoints.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Feet

/-!
# Flags of a bent surface

Each face of a bent surface, the part in the chamber of a plane of `A`, is a cone from a centre
over its sides.  A side ends at corners: three pairwise orthogonal planes, or planes tangent in
pairs at an ideal point.  A corner has a canonical vector, the unit point or minus the sum of the
tangent normals, so the triangles of centres and sides are canonical.  Dividing each by the
points `(a + b) / B(a, b)` of its edges leaves at most one ideal generator in a triangle, with the
same product with both others whatever the surface.

## Main definitions

* `Kleinian.Gluing.Pairing.IsCorner`, `Kleinian.Gluing.Pairing.cornerVector`: corners.
* `Kleinian.Gluing.Pairing.IsFlag`, `Kleinian.Gluing.Pairing.flagCells`,
  `Kleinian.Gluing.Pairing.flagPos`: the triangles.
* `Kleinian.Gluing.Pairing.midCells`, `Kleinian.Gluing.Pairing.midPos`: the subdivision.
* `Kleinian.Gluing.Pairing.IsFrame`, `Kleinian.Gluing.Pairing.IsMatchedFrames`: the hypotheses
  on one surface and on two.

This file contains auxiliary definitions only.
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- The point between two vectors normalised by their product. -/
def midVector (a b : Fin 4 → ℝ) : Fin 4 → ℝ := (-lorentz a b)⁻¹ • (a + b)

variable {ι : Type*} (P P' : RightAngledWalls ι) (A : Set ι)

/-- Two planes are orthogonal. -/
def IsOrth (i j : ι) : Prop := (P.wall i).inner (P.wall j) = 0

/-- A corner of a face of `A`: the face with two neighbours orthogonal or tangent to each other,
and in the latter case the further planes orthogonal to both. -/
def IsCorner (s : Finset ι) : Prop :=
  ∃ n ∈ A, ∃ a b, a ≠ b ∧ IsOrth P n a ∧ IsOrth P n b ∧
    (IsOrth P a b ∨ (P.wall a).inner (P.wall b) = -1) ∧
    ∀ i, i ∈ s ↔ i = n ∨ i = a ∨ i = b ∨ (¬ IsOrth P a b ∧ IsOrth P i a ∧ IsOrth P i b)

/-- The planes of a corner are pairwise orthogonal. -/
def IsFinite (s : Finset ι) : Prop := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsOrth P i j

open Classical in
/-- The vector of a corner: the unit point on its planes, or minus the sum of the normals of its
tangent planes. -/
def cornerVector (s : Finset ι) : Fin 4 → ℝ :=
  if IsFinite P s then
    Classical.epsilon fun v => lorentz v v = -1 ∧ 0 < v 0 ∧
      ∀ i ∈ s, lorentz (P.wall i).normalVector v = 0
  else -∑ i ∈ s with ∃ j ∈ s, j ≠ i ∧ ¬ IsOrth P i j, (P.wall i).normalVector

/-- A side of the face of `n` with its two corners. -/
def IsFlag (n : ι) (s t : Finset ι) : Prop :=
  n ∈ A ∧ IsCorner P A s ∧ IsCorner P A t ∧ s ≠ t ∧ n ∈ s ∧ n ∈ t ∧
    ∃ m ∈ s, m ∈ t ∧ IsOrth P n m

open Classical in
/-- The triangles over the sides, on centres and corners. -/
def flagCells : Set (Finset (ι ⊕ Finset ι)) :=
  {c | ∃ n s t, IsFlag P A n s t ∧ c = {Sum.inl n, Sum.inr s, Sum.inr t}}

/-- The vectors of centres and corners. -/
def flagPos (C : ι → Fin 4 → ℝ) : ι ⊕ Finset ι → Fin 4 → ℝ := Sum.elim C (cornerVector P)

open Classical in
/-- The triangles of the subdivision, their vertices named by the centres and corners averaged. -/
def midCells : Set (Finset (Finset (ι ⊕ Finset ι))) :=
  {c | ∃ n s t, IsFlag P A n s t ∧
    (c = {{Sum.inl n}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inl n, Sum.inr s}} ∨
      c = {{Sum.inl n, Sum.inr s}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inr s, Sum.inr t}} ∨
      c = {{Sum.inl n, Sum.inr s}, {Sum.inr s, Sum.inr t}, {Sum.inr s}})}

open Classical in
/-- The vectors of the subdivision: of one vertex itself, of two the point between, of the three
vertices of a flag the point between the centre and that between the corners. -/
def midPos (C : ι → Fin 4 → ℝ) (v : Finset (ι ⊕ Finset ι)) : Fin 4 → ℝ :=
  if h : ∃ x, v = {x} then flagPos P C h.choose
  else if h₂ : ∃ p : (ι ⊕ Finset ι) × (ι ⊕ Finset ι), p.1 ≠ p.2 ∧ v = {p.1, p.2} then
    midVector (flagPos P C h₂.choose.1) (flagPos P C h₂.choose.2)
  else if h₃ : ∃ p : ι × Finset ι × Finset ι,
      p.2.1 ≠ p.2.2 ∧ v = {Sum.inl p.1, Sum.inr p.2.1, Sum.inr p.2.2} then
    midVector (C h₃.choose.1)
      (midVector (cornerVector P h₃.choose.2.1) (cornerVector P h₃.choose.2.2))
  else 0

/-- A choice of centres of the faces of a bent surface, whose ideal points are corners or
centres. -/
structure IsFrame (C : ι → Fin 4 → ℝ) : Prop where
  /-- Local finiteness. -/
  locallyFinite : P.IsLocallyFinite
  /-- The centre is on the plane of its face. -/
  centre_eq_zero : ∀ n ∈ A, lorentz (P.wall n).normalVector (C n) = 0
  /-- The centre points to the future. -/
  centre_future : ∀ n ∈ A, 0 < C n 0 ∧ lorentz (C n) (C n) ≤ 0
  /-- The centre is in the chamber. -/
  centre_nonneg : ∀ n ∈ A, ∀ i, 0 ≤ lorentz (P.wall i).normalVector (C n)
  /-- It is on no side of its face. -/
  centre_pos : ∀ n ∈ A, ∀ a, IsOrth P n a → 0 < lorentz (P.wall a).normalVector (C n)
  /-- An ideal centre is on no other plane of `A`. -/
  centre_only : ∀ n ∈ A, lorentz (C n) (C n) = 0 →
    ∀ n' ∈ A, lorentz (P.wall n').normalVector (C n) = 0 → n' = n
  /-- Its heights over the sides are bounded. -/
  centre_bdd : ∀ n ∈ A, ∃ M, ∀ a, IsOrth P n a → lorentz (P.wall a).normalVector (C n) ≤ M
  /-- An ideal point of a face is a corner or the centre. -/
  ideal_cases : ∀ n ∈ A, ∀ q : OnePoint ℂ, (∀ i, 0 ≤ (P.wall i).idealValue q) →
    (P.wall n).idealValue q = 0 →
    (∃ a b, IsOrth P n a ∧ IsOrth P n b ∧ (P.wall a).inner (P.wall b) = -1 ∧
      (P.wall a).idealValue q = 0 ∧ (P.wall b).idealValue q = 0) ∨
    ∃ c > (0 : ℝ), nullLift q = c • C n

/-- Two bent surfaces with centres and one combinatorial pattern. -/
structure IsMatchedFrames (C C' : ι → Fin 4 → ℝ) : Prop where
  /-- The first surface. -/
  left : IsFrame P A C
  /-- The second surface. -/
  right : IsFrame P' A C'
  /-- The same planes are orthogonal. -/
  orth_iff : ∀ i j, IsOrth P i j ↔ IsOrth P' i j
  /-- The same neighbours of a face are tangent. -/
  tangent_iff : ∀ n ∈ A, ∀ a b, IsOrth P n a → IsOrth P n b →
    ((P.wall a).inner (P.wall b) = -1 ↔ (P'.wall a).inner (P'.wall b) = -1)
  /-- The same centres are ideal. -/
  centre_null_iff : ∀ n ∈ A, lorentz (C n) (C n) = 0 ↔ lorentz (C' n) (C' n) = 0

variable {P P' A}

/-- Orthogonality is symmetric. -/
theorem IsOrth.symm {i j : ι} (h : IsOrth P i j) : IsOrth P j i := by
  rwa [IsOrth, Wall.inner_comm]

/-- Orthogonal planes are different. -/
theorem IsOrth.ne {i j : ι} (h : IsOrth P i j) : i ≠ j := fun e => by
  subst e
  simp [IsOrth, Wall.inner_self] at h

namespace IsMatchedFrames

variable {C C' : ι → Fin 4 → ℝ} (h : IsMatchedFrames P P' A C C')
include h

/-- The matching read backwards. -/
protected theorem symm : IsMatchedFrames P' P A C' C where
  left := h.right
  right := h.left
  orth_iff i j := (h.orth_iff i j).symm
  tangent_iff n hn a b ha hb :=
    (h.tangent_iff n hn a b ((h.orth_iff n a).2 ha) ((h.orth_iff n b).2 hb)).symm
  centre_null_iff n hn := (h.centre_null_iff n hn).symm

/-- Corners correspond. -/
theorem isCorner_iff {s : Finset ι} : IsCorner P A s ↔ IsCorner P' A s := by
  constructor
  · rintro ⟨n, hn, a, b, hab, hna, hnb, hor, hs⟩
    refine ⟨n, hn, a, b, hab, (h.orth_iff _ _).1 hna, (h.orth_iff _ _).1 hnb,
      hor.imp (h.orth_iff _ _).1 (h.tangent_iff n hn a b hna hnb).1, fun i => ?_⟩
    simpa only [← h.orth_iff] using hs i
  · rintro ⟨n, hn, a, b, hab, hna, hnb, hor, hs⟩
    refine ⟨n, hn, a, b, hab, (h.orth_iff _ _).2 hna, (h.orth_iff _ _).2 hnb,
      hor.imp (h.orth_iff _ _).2 (h.symm.tangent_iff n hn a b hna hnb).1, fun i => ?_⟩
    simpa only [h.orth_iff] using hs i

/-- Flags correspond. -/
theorem isFlag_iff {n : ι} {s t : Finset ι} : IsFlag P A n s t ↔ IsFlag P' A n s t := by
  simp only [IsFlag, h.isCorner_iff, h.orth_iff]

/-- The two surfaces have the same triangles. -/
theorem cells_eq : flagCells P A = flagCells P' A ∧ midCells P A = midCells P' A := by
  constructor <;> ext c <;> simp only [flagCells, midCells, mem_ofPred_eq, h.isFlag_iff]

end IsMatchedFrames

end Kleinian.Gluing.Pairing
