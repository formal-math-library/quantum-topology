/-
Lee's splitting for a triangle: on the cube of circles and on the Khovanov chains of a diagram.
-/
import Canon.Khovanov.SplitOff
import Canon.Lemmas.Homology.MatchingSplitting
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram
import Canon.Lemmas.Khovanov.ResolveRange
import Canon.Lemmas.KhovanovR3.FlipCube
import Canon.Lemmas.KhovanovR3.TriangleReduced

/-!
# Lee's splitting for a triangle

## The cube of circles

For a cube of circles with a triangle (`KhovanovR3.IsTriangleCube`) the two matchings of
`KhovanovR3.IsTriangleMatching` form a cancellation in the sense of
`Canon.Lemmas.Homology.MatchingSplitting`: the sources of the matched pairs are the generators
over the states `(k₁, k₂, k₃) = (0, 0, b₃)` and the generators over `(1, 0, b₃)` in which the
small circle is labelled `false`.  So the chains of the cube are the direct sum of

* `X₁`, the chains `w - ψ (d w)` for `w` over the states `(0, 1, b₃)` and the states with `k₃`
  resolved by `!b₃`;
* the chains `z + d y` with `z`, `y` over the states `(0, 0, b₃)`;
* the chains `z + d y` with `z`, `y` over the states `(1, 0, b₃)`, the small circle being
  labelled `false`;

and the last two are acyclic.  This is the splitting `X₁ ⊕ X₂ ⊕ X₃` of Lee's treatment of the
third Reidemeister move.  For two cubes related as the two sides of the move
(`KhovanovR3.IsTrianglePair`) the differentials which the two cubes induce on the remaining
generators correspond (`KhovanovR3.redMatrix_partner`), which gives the isomorphism `ρ` from
`X₁` onto `Y₁`.

## The chains of a planar diagram

The chains of `Canon.Khovanov.Homology` are functions on enhanced states, while the splitting
lives on the generators of a cube of circles.  The second half of the file carries the
cancellation of a triangle to the chains of a planar diagram and expresses its maps in the terms
of the statement of the invariance of Khovanov homology under the third Reidemeister move: the
chains `v - ψ (d v)` of `X₁` are the chains `v + t (δ v)`, where `δ` is an edge map of the cube
without its sign and `t` is `KhovanovB.splitOff`.

## Main results

* `KhovanovR3.IsTriangleMatching.isCancellation`: the matchings of a triangle form a
  cancellation;
* `KhovanovR3.IsTriangleMatching.matchInv_d_apply`: the cancelling map on the remaining
  generators is a lift after an edge map without its sign;
* `KhovanovR3.IsTrianglePair.conj_pW_d_incl_comm`: a map of chains carried by partners commutes
  with the differentials that the two cancellations leave;
* `KhovanovR3.edgeSign_mul_of_adjacent`: the standard signs of the two edges at consecutive
  crossings between the states `(0, 1)`, `(1, 1)` and `(1, 0)` are opposite;
* `KhovanovR3.isSplitOff_iff_smallLift`: `KhovanovB.IsSplitOff` in terms of the cube of circles;
* `KhovanovR3.IsTriangleMatching.cancellation_chains`: the cancellation on the chains of the
  diagram, with its bigrading, its three parts, and the formula for `X₁`;
* `KhovanovR3.isSource_push_iff`, `KhovanovR3.pullChains`: the matchings and the chains of a
  diagram whose crossings are renumbered;
* `KhovanovR3.exists_partner_enhancedState`: the bijection of the enhanced states left over on
  the two sides of a triangle move;
* `KhovanovR3.transport_partner_clauses`: the map of chains that such a bijection induces: the
  parts that it exchanges, its injectivity, its values on enhanced states and its bigrading.
-/

namespace KhovanovR3

open Diagram Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace
  MatchingSplitting

universe u

section Single

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ} {inc : Gen Circ → Gen Circ → ℤ}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
  {R : Type u} [CommRing R]

/-- The sources of the first matching are the generators over the states `(0, 0, b₃)`. -/
theorem IsTriangleMatching.exists_src_iff (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (g : Gen Circ) : (∃ T : Src Circ k₁ k₂ k₃ b₃, e (Sum.inl (Sum.inl T)) = g) ↔
      g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ := by
  constructor
  · rintro ⟨T, rfl⟩
    rw [hM.src T]
    exact T.2
  · intro h
    exact ⟨⟨g, h⟩, hM.src _⟩

/-- The sources of the second matching are the generators over the states `(1, 0, b₃)` in which
the small circle is labelled `false`. -/
theorem IsTriangleMatching.exists_tgtLift_iff (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (g : Gen Circ) :
    (∃ T : Tgt Circ k₁ k₂ k₃ b₃, e (Sum.inl (Sum.inr T)) = g) ↔
      g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧ ∀ w ∈ W, g.2 (circ g.1 w) = false := by
  constructor
  · rintro ⟨T, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
    exact ⟨h1, h2, h3, (hM.tgtLift T).2.1⟩
  · rintro ⟨h1, h2, h3, hl⟩
    obtain ⟨C, hC, hCl⟩ := exists_coarse hT.surj g (hT.absorbs₂ h1 h2 h3)
    have hCt : C.1 k₁ = true ∧ C.1 k₂ = true ∧ C.1 k₃ = b₃ := by
      rw [hC]
      exact ⟨by rw [update_of_ne hT.ne₁₂, h1], update_self k₂ true g.1,
        by rw [update_of_ne hT.ne₂₃.symm, h3]⟩
    refine ⟨⟨C, hCt⟩, ?_⟩
    obtain ⟨hst, hL⟩ := hM.tgtLift ⟨C, hCt⟩
    refine hL.unique_fine hT.surj ⟨hl, hCl⟩ ?_
    rw [hst]
    show update C.1 k₂ false = g.1
    rw [hC, update_idem, update_eq_self_iff]
    exact h2.symm

/-- The sources of the matched pairs of a triangle, by states and labels. -/
theorem IsTriangleMatching.isSource_iff (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (g : Gen Circ) :
    IsSource e g ↔ (g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃) ∨
      (g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧ ∀ w ∈ W, g.2 (circ g.1 w) = false) := by
  rw [← hM.exists_src_iff, ← hM.exists_tgtLift_iff hT]
  constructor
  · rintro ⟨T | T, h⟩
    · exact Or.inl ⟨T, h⟩
    · exact Or.inr ⟨T, h⟩
  · rintro (⟨T, h⟩ | ⟨T, h⟩)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

/-- The generators that are neither sources nor targets of matched pairs are those over the
states `(0, 1, b₃)` and over the states with `k₃` resolved by `!b₃`. -/
theorem IsTriangleMatching.restState_iff (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (g : Gen Circ) : RestState k₁ k₂ k₃ b₃ g.1 ↔ ¬ IsSource e g ∧ ¬ IsTarget e g := by
  constructor
  · intro h
    have hg : g = e (Sum.inr (Sum.inr ⟨g, h⟩)) := (hM.rest ⟨g, h⟩).symm
    rw [hg]
    exact ⟨not_isSource_inr _, not_isTarget_inr_inr _⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | k | w
    · exact absurd (isSource_inl k) h1
    · exact absurd (isTarget_inr_inl k) h2
    · rw [hM.rest w]
      exact w.2

/-- The targets of the matched pairs are the generators that are neither sources of matched
pairs nor left over. -/
theorem IsTriangleMatching.isTarget_iff (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (g : Gen Circ) : IsTarget e g ↔ ¬ IsSource e g ∧ ¬ RestState k₁ k₂ k₃ b₃ g.1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨not_isSource_inr _, fun h => ((hM.restState_iff _).1 h).2 (isTarget_inr_inl k)⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ((hM.restState_iff g).2 ⟨h1, h3⟩)

open Classical in
/-- The projection onto the rest part keeps the coefficients of the remaining generators. -/
theorem IsTriangleMatching.pW_apply (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (f : Gen Circ → R) (g : Gen Circ) :
    pW (restr R (IsSource e)) (restr R (IsTarget e)) f g =
      if RestState k₁ k₂ k₃ b₃ g.1 then f g else 0 := by
  rw [MatchingSplitting.pW_apply, Pi.sub_apply, Pi.sub_apply, restr_apply, restr_apply]
  by_cases h : RestState k₁ k₂ k₃ b₃ g.1
  · obtain ⟨h1, h2⟩ := (hM.restState_iff g).1 h
    rw [if_pos h, if_neg h1, if_neg h2, sub_zero, sub_zero]
  · rw [if_neg h]
    by_cases h1 : IsSource e g
    · have h2 : ¬ IsTarget e g := by
        obtain ⟨k, rfl⟩ := h1
        exact not_isTarget_inl k
      rw [if_pos h1, if_neg h2, sub_self, sub_zero]
    · have h2 : IsTarget e g := by
        by_contra h2
        exact h ((hM.restState_iff g).2 ⟨h1, h2⟩)
      rw [if_neg h1, if_pos h2, sub_zero, sub_self]

open Classical in
/-- The sources of the matched pairs of a triangle fall into two parts: the generators over the
states `(0, 0, b₃)`, and the generators over the states `(1, 0, b₃)` in which the small circle
is labelled `false`. -/
theorem IsTriangleMatching.isTwoParts (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) :
    IsTwoParts (restr R (IsSource e))
      (restr R fun g : Gen Circ => g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃)
      (restr R fun g : Gen Circ => g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧
        ∀ w ∈ W, g.2 (circ g.1 w) = false) := by
  have hdisj : ∀ g : Gen Circ, (g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃) →
      ¬ (g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧ ∀ w ∈ W, g.2 (circ g.1 w) = false) :=
    fun g h1 h2 => Bool.false_ne_true (h1.1.symm.trans h2.1)
  refine ⟨fun x => funext fun g => ?_, fun x => funext fun g => ?_, fun x => funext fun g => ?_,
    fun x => funext fun g => ?_, fun x => funext fun g => ?_⟩
  · rw [Pi.add_apply, restr_apply, restr_apply, restr_apply]
    by_cases h1 : g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃
    · rw [if_pos h1, if_neg (hdisj g h1), if_pos ((hM.isSource_iff hT g).2 (Or.inl h1)),
        add_zero]
    · by_cases h2 : g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧
          ∀ w ∈ W, g.2 (circ g.1 w) = false
      · rw [if_neg h1, if_pos h2, if_pos ((hM.isSource_iff hT g).2 (Or.inr h2)), zero_add]
      · rw [if_neg h1, if_neg h2, if_neg, add_zero]
        exact fun h => (hM.isSource_iff hT g).1 h |>.elim h1 h2
  · simp only [restr_apply]
    split_ifs <;> rfl
  · simp only [restr_apply]
    split_ifs <;> rfl
  · show (if g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ then
      (if g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧ ∀ w ∈ W, g.2 (circ g.1 w) = false then
        x g else 0) else 0) = 0
    by_cases h1 : g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃
    · rw [if_pos h1, if_neg (hdisj g h1)]
    · rw [if_neg h1]
  · show (if g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧
        ∀ w ∈ W, g.2 (circ g.1 w) = false then
      (if g.1 k₁ = false ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ then x g else 0) else 0) = 0
    by_cases h2 : g.1 k₁ = true ∧ g.1 k₂ = false ∧ g.1 k₃ = b₃ ∧
        ∀ w ∈ W, g.2 (circ g.1 w) = false
    · rw [if_pos h2, if_neg fun h1 => hdisj g h1 h2]
    · rw [if_neg h2]

variable [Fintype (Gen Circ)] {d : (Gen Circ → R) →ₗ[R] (Gen Circ → R)}

open Classical in
/-- **The matchings of a triangle form a cancellation.**  For a linear map `d` with the
incidence numbers of the cube as its matrix and with `d ∘ d = 0`, the restrictions to the
sources and to the targets of the matched pairs of a triangle, with the inverse of the diagonal
block, form a cancellation. -/
theorem IsTriangleMatching.isCancellation (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hU : IsUnital m Δ) (hsgn : ∀ s c, sgn s c * sgn s c = 1)
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R)) (hsq : ∀ f, d (d f) = 0) :
    IsCancellation d (restr R (IsSource e)) (restr R (IsTarget e))
      (matchInv e fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) := by
  refine isCancellation_of_matching (fun x y => (inc x y : R)) d hd hsq e _ (fun k => ?_)
    (fun k k' => ?_)
  · rcases k with T | T
    · show ((sgn T.1.1 k₁ : ℤ) : R) * ((sgn T.1.1 k₁ : ℤ) : R) = 1
      rw [← Int.cast_mul, hsgn, Int.cast_one]
    · show ((sgn (update T.1.1 k₂ false) k₂ : ℤ) : R) *
        ((sgn (update T.1.1 k₂ false) k₂ : ℤ) : R) = 1
      rw [← Int.cast_mul, hsgn, Int.cast_one]
  · by_cases h : k = k'
    · subst h
      rw [if_pos rfl, hM.inc_matched hT hI hU]
    · rw [if_neg h, hM.inc_offdiag hT hI hU h, Int.cast_zero]

open Classical in
/-- **The differential on `X₁`.**  The differential of the chain `w - ψ (d w)` of `X₁`, for the
component `w` of `f` over the remaining generators, has the coefficients of `w` multiplied by
the matrix left after cancelling the matched pairs. -/
theorem IsTriangleMatching.d_incl_apply (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hU : IsUnital m Δ) (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R)) (f : Gen Circ → R)
    (y : Gen Circ) :
    d (incl d (restr R (IsSource e)) (restr R (IsTarget e))
        (matchInv e fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) f) y =
      ∑ x, (if RestState k₁ k₂ k₃ b₃ x.1 then f x else 0) * ((redMatrix inc e x y : ℤ) : R) := by
  rw [MatchingSplitting.d_incl_apply (fun x y => (inc x y : R)) d hd e _ f y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hM.pW_apply]
  congr 1
  unfold redMatrix zig
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hM.inc_matched hT hI hU k]

end Single

section Lift

variable {ι X : Type*} [DecidableEq ι] [Fintype X] {Circ : (ι → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] {circ : ∀ s, X → Circ s} {p q : ι → X} {k₁ k₂ k₃ : ι} {W : Set X}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ} {inc : Gen Circ → Gen Circ → ℤ}
  {e : (Src Circ k₁ k₂ k₃ false ⊕ Tgt Circ k₁ k₂ k₃ false) ⊕
    (Src Circ k₁ k₂ k₃ false ⊕ Tgt Circ k₁ k₂ k₃ false) ⊕ Rest Circ k₁ k₂ k₃ false ≃ Gen Circ}
  {R : Type u} [CommRing R]

/-- For structure constants that are not negative, the absolute value of an incidence number
along an edge is the incidence number times the sign of the edge. -/
theorem natAbs_inc_eq (hI : IsCubeIncidence circ p q m Δ sgn inc) (hm0 : ∀ a b c, 0 ≤ m a b c)
    (hΔ0 : ∀ a b c, 0 ≤ Δ a b c) (hsq : ∀ s c, sgn s c * sgn s c = 1) {x y : Gen Circ} {c : ι}
    (hc : x.1 c = false) (hy : y.1 = update x.1 c true) :
    ((inc x y).natAbs : ℤ) = sgn x.1 c * inc x y := by
  rw [eq_edgeCoeff hI hc hy, ← mul_assoc, hsq, one_mul, Int.natAbs_mul,
    Int.natAbs_of_isUnit (IsUnit.of_mul_eq_one _ (hsq _ _)), one_mul]
  refine Int.natAbs_of_nonneg ?_
  unfold edgeCoeff
  split_ifs
  · exact hΔ0 _ _ _
  · exact hm0 _ _ _
  · exact le_rfl

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- A generator over the state with `k₂` changed to the 0-resolution that lifts the target `T`
of a pair of the second matching, the small circle being labelled `false`, is the source of
that pair. -/
theorem IsTriangleMatching.eq_tgtLift {b₃ : Bool}
    {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
      (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) (T : Tgt Circ k₁ k₂ k₃ b₃) {g : Gen Circ}
    (hg : g.1 = update T.1.1 k₂ false) (hl : SmallLift circ W false T.1 g) :
    g = e (Sum.inl (Sum.inr T)) := by
  obtain ⟨hst, hL⟩ := hM.tgtLift T
  exact hl.unique_fine hT.surj hL (hg.trans hst.symm)

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- If the image of a chain under the edge map at `k₁` out of the states `(0, 1, 0)`, taken
without its sign, does not vanish at a generator, the generator lies over a state
`(1, 1, 0)`. -/
theorem tgtState_of_sum_ne_zero [Fintype (Gen Circ)]
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ false W) (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (f : Gen Circ → R) (T : Gen Circ)
    (h : ∑ x, f x * (if x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧ T.1 k₁ = true then
      ((inc x T).natAbs : R) else 0) ≠ 0) :
    T.1 k₁ = true ∧ T.1 k₂ = true ∧ T.1 k₃ = false := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hcond : x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧ T.1 k₁ = true := by
    by_contra hc
    exact hx (by rw [if_neg hc, mul_zero])
  rw [if_pos hcond] at hx
  have h0 : inc x T ≠ 0 := by
    intro h0
    exact hx (by rw [h0, Int.natAbs_zero, Nat.cast_zero, mul_zero])
  obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
  have hck : c = k₁ := by
    by_contra hck
    have h1 := congrFun hy k₁
    rw [update_of_ne (Ne.symm hck), hcond.2.2.2, hcond.2.1] at h1
    exact Bool.noConfusion h1
  subst hck
  exact ⟨hcond.2.2.2, by rw [hy, update_of_ne hT.ne₁₂.symm, hcond.1],
    by rw [hy, update_of_ne hT.ne₁₃.symm, hcond.2.2.1]⟩

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
open Classical in
/-- **The cancelling map on the rest part.**  For a chain `f` over the generators that the
matchings of a triangle leave over, `ψ (d f)` is minus the image of `f` under the edge map at
`k₁` out of the states `(0, 1, 0)`, taken without its sign, followed by the map that changes
`k₂` to the 0-resolution and labels the small circle `false`: here the signs of the two edges
at `k₁` and `k₂` between the states `(0, 1, 0)`, `(1, 1, 0)` and `(1, 0, 0)` are opposite. -/
theorem IsTriangleMatching.matchInv_d_apply [Fintype (Gen Circ)]
    {d : (Gen Circ → R) →ₗ[R] (Gen Circ → R)}
    (hM : IsTriangleMatching circ k₁ k₂ k₃ false W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ false W) (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R)) (hsq : ∀ s c, sgn s c * sgn s c = 1)
    (hnn : ∀ x y : Gen Circ, x.1 k₁ = false → y.1 = update x.1 k₁ true →
      ((inc x y).natAbs : ℤ) = sgn x.1 k₁ * inc x y)
    (hsg : ∀ s : ι → Bool, s k₁ = true → s k₂ = true →
      sgn (update s k₂ false) k₂ * sgn (update s k₁ false) k₁ = -1)
    (f : Gen Circ → R) (hf : ∀ x, f x ≠ 0 → RestState k₁ k₂ k₃ false x.1) (g : Gen Circ) :
    matchInv e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ false k : R)) (d f) g =
      -∑ T : Gen Circ, (∑ x, f x * (if x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧
          T.1 k₁ = true then ((inc x T).natAbs : R) else 0)) *
        (if T.1 k₂ = true ∧ g.1 = update T.1 k₂ false ∧ SmallLift circ W false T g then 1
          else 0) := by
  let F : Gen Circ → R := fun T => ∑ x, f x * (if x.1 k₂ = true ∧ x.1 k₁ = false ∧
    x.1 k₃ = false ∧ T.1 k₁ = true then ((inc x T).natAbs : R) else 0)
  have hL0 : ∀ T : Gen Circ, F T ≠ 0 → T.1 k₁ = true ∧ T.1 k₂ = true ∧ T.1 k₃ = false :=
    fun T h => tgtState_of_sum_ne_zero hT hI f T h
  show _ = -∑ T : Gen Circ, F T * (if T.1 k₂ = true ∧ g.1 = update T.1 k₂ false ∧
    SmallLift circ W false T g then 1 else 0)
  obtain ⟨t, rfl⟩ := e.surjective g
  rcases t with (T₀ | T₀) | t
  · -- a source of the first matching
    rw [matchInv_apply_inl, hd]
    have hz : ∑ x, f x * (inc x (e (Sum.inr (Sum.inl (Sum.inl T₀)))) : R) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hfx : f x = 0
      · rw [hfx, zero_mul]
      · have hx := hf x hfx
        have h0 : inc x (e (Sum.inr (Sum.inl (Sum.inl T₀)))) = 0 := by
          by_contra h0
          obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
          obtain ⟨-, t2, t3⟩ := hM.srcLift_state hT T₀
          rcases hx with h3 | ⟨-, h2⟩
          · have h := edge_apply hy k₃
            rw [t3] at h
            by_cases hk : k₃ = c
            · rw [if_pos hk] at h
              exact Bool.noConfusion h
            · rw [if_neg hk] at h
              exact h3 h.symm
          · have h := edge_apply hy k₂
            rw [t2] at h
            by_cases hk : k₂ = c
            · rw [if_pos hk] at h
              exact Bool.noConfusion h
            · rw [if_neg hk, h2] at h
              exact Bool.noConfusion h
        rw [h0, Int.cast_zero, mul_zero]
    rw [hz, mul_zero, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases h1 : F T = 0
    · rw [h1, zero_mul]
    · obtain ⟨t1, -, -⟩ := hL0 T h1
      rw [if_neg, mul_zero]
      rintro ⟨-, hg, -⟩
      rw [hM.src T₀] at hg
      have h := congrFun hg k₁
      rw [update_of_ne hT.ne₁₂, T₀.2.1, t1] at h
      exact Bool.noConfusion h
  · -- a source of the second matching
    have hR : ∑ T : Gen Circ, F T * (if T.1 k₂ = true ∧
        (e (Sum.inl (Sum.inr T₀))).1 = update T.1 k₂ false ∧
        SmallLift circ W false T (e (Sum.inl (Sum.inr T₀))) then 1 else 0) = F T₀.1 := by
      rw [Finset.sum_eq_single T₀.1]
      · rw [if_pos ⟨T₀.2.2.1, (hM.tgtLift T₀).1, (hM.tgtLift T₀).2⟩, mul_one]
      · intro T _ hne
        by_cases h1 : F T = 0
        · rw [h1, zero_mul]
        · have hTt := hL0 T h1
          rw [if_neg, mul_zero]
          rintro ⟨-, hg, hl⟩
          have h2 := hM.eq_tgtLift hT ⟨T, hTt⟩ hg hl
          have h3 : (⟨T, hTt⟩ : Tgt Circ k₁ k₂ k₃ false) = T₀ :=
            Sum.inr_injective (Sum.inl_injective (e.injective h2.symm))
          exact hne (congrArg Subtype.val h3)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hR, matchInv_apply_inl, hd, hM.tgt T₀, Finset.mul_sum]
    show _ = -∑ x, f x * (if x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧
      T₀.1.1 k₁ = true then ((inc x T₀.1).natAbs : R) else 0)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hfx : f x = 0
    · rw [hfx, zero_mul, zero_mul, mul_zero, neg_zero]
    · have hx := hf x hfx
      by_cases h0 : inc x T₀.1 = 0
      · rw [h0, Int.cast_zero, mul_zero, mul_zero, Int.natAbs_zero, Nat.cast_zero, ite_self,
          mul_zero, neg_zero]
      · obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
        have hx3 : x.1 k₃ = false := by
          have h := edge_apply hy k₃
          rw [T₀.2.2.2] at h
          by_cases hk : k₃ = c
          · rw [if_pos hk] at h
            exact Bool.noConfusion h
          · rw [if_neg hk] at h
            exact h.symm
        obtain ⟨hx1, hx2⟩ := hx.resolve_left fun h => h hx3
        have hck : c = k₁ := by
          by_contra hck
          have h1 := congrFun hy k₁
          rw [update_of_ne (Ne.symm hck), T₀.2.1, hx1] at h1
          exact Bool.noConfusion h1
        subst hck
        rw [if_pos ⟨hx2, hx1, hx3, T₀.2.1⟩]
        have hxs : x.1 = update T₀.1.1 c false := by
          rw [hy, update_idem]
          exact (update_eq_self_iff.2 hx1.symm).symm
        have hA := hsg T₀.1.1 T₀.2.1 T₀.2.2.1
        have hB := hsq x.1 c
        have hN := hnn x T₀.1 hx1 hy
        rw [← hxs] at hA
        have key : (sgn (update T₀.1.1 k₂ false) k₂ : ℤ) * inc x T₀.1 =
            -((inc x T₀.1).natAbs : ℤ) := by
          rw [hN]
          have : sgn (update T₀.1.1 k₂ false) k₂ = -sgn x.1 c := by
            calc sgn (update T₀.1.1 k₂ false) k₂
                = sgn (update T₀.1.1 k₂ false) k₂ * (sgn x.1 c * sgn x.1 c) := by
                  rw [hB, mul_one]
              _ = -sgn x.1 c := by rw [← mul_assoc, hA]; ring
          rw [this]
          ring
        show ((sgn (update T₀.1.1 k₂ false) k₂ : ℤ) : R) * (f x * (inc x T₀.1 : R)) =
          -(f x * ((inc x T₀.1).natAbs : R))
        have key' := congrArg (Int.cast : ℤ → R) key
        rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast] at key'
        linear_combination f x * key'
  · -- not a source
    rw [matchInv_apply_inr, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases h1 : F T = 0
    · rw [h1, zero_mul]
    · have hTt := hL0 T h1
      rw [if_neg, mul_zero]
      rintro ⟨-, hg, hl⟩
      have h2 := hM.eq_tgtLift hT ⟨T, hTt⟩ hg hl
      exact Sum.inr_ne_inl (e.injective h2)

end Lift

section Pair

variable {ι X X' Y : Type*} [DecidableEq ι] [Fintype X] [Fintype X']
  {Circ Circ' : (ι → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι → X'}
  {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn sgn' : (ι → Bool) → ι → ℤ}
  {inc : Gen Circ → Gen Circ → ℤ} {inc' : Gen Circ' → Gen Circ' → ℤ}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
  {e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
    (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ'}
  {R : Type u} [CommRing R]

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] in
/-- The generators that the matchings of the two cubes of a triangle leave over correspond
bijectively, each to its partner. -/
theorem IsTrianglePair.exists_partner_equiv
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ') :
    ∃ β : Rest Circ k₁ k₂ k₃ b₃ ≃ Rest Circ' k₁ k₂ k₃ b₃,
      ∀ w, Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w.1 (β w).1 := by
  have hT := hP.tri
  have hT' := hP.tri'
  exact exists_equiv_of_rel
    (fun (w : Rest Circ k₁ k₂ k₃ b₃) (x : Rest Circ' k₁ k₂ k₃ b₃) =>
      Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w.1 x.1)
    (fun w => by
      obtain ⟨x, hx, gm⟩ := (hP.matches_partnerState w.2).exists_gen hT'.surj w.1
      have hxr : RestState k₁ k₂ k₃ b₃ x.1 := by
        rw [hx]
        exact RestState.partnerState hT.ne₁₃ hT.ne₂₃ w.2
      exact ⟨⟨x, hxr⟩, gm, hx⟩)
    (fun x => by
      obtain ⟨w, hw, gm⟩ := (hP.symm.matches_partnerState x.2).exists_gen hT.surj x.1
      have hwr : RestState k₁ k₂ k₃ b₃ w.1 := by
        rw [hw]
        exact RestState.partnerState hT.ne₁₃ hT.ne₂₃ x.2
      exact ⟨⟨w, hwr⟩, gm.symm, by rw [hw, partnerState_partnerState hT.ne₁₃ hT.ne₂₃]⟩)
    (fun w x x' h h' => Subtype.ext (h.1.unique_right hT'.surj h'.1 (h.2.trans h'.2.symm)))
    (fun w w' x h h' => Subtype.ext (h.1.symm.unique_right hT.surj h'.1.symm (by
      have e1 := (h.symm hT.ne₁₃ hT.ne₂₃).2
      have e2 := (h'.symm hT.ne₁₃ hT.ne₂₃).2
      exact e1.trans e2.symm)))

omit [DecidableEq ι] [∀ s, DecidableEq (Circ s)] in
open Classical in
/-- A sum over the generators that the matchings leave over. -/
theorem sum_restState [Fintype (Gen Circ)] (F : Gen Circ → R) :
    ∑ g, (if RestState k₁ k₂ k₃ b₃ g.1 then F g else 0) =
      ∑ w : Rest Circ k₁ k₂ k₃ b₃, F w.1 := by
  rw [← Cancellation.sum_subtype_of_zero
    (fun T : Gen Circ => T.1 k₃ ≠ b₃ ∨ (T.1 k₁ = false ∧ T.1 k₂ = true))
    (fun g => if RestState k₁ k₂ k₃ b₃ g.1 then F g else 0) (fun g hg => if_neg hg)]
  exact Finset.sum_congr rfl fun w _ => if_pos w.2

variable [Fintype (Gen Circ)] [Fintype (Gen Circ')]
  {d : (Gen Circ → R) →ₗ[R] (Gen Circ → R)} {d' : (Gen Circ' → R) →ₗ[R] (Gen Circ' → R)}
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

open Classical in
/-- **The differentials on `X₁` and `Y₁` correspond.**  Let two cubes be related as the two
sides of the third Reidemeister move, the signs of the second being those of the first read
through the exchange of `k₁` and `k₂`, and let the rescaling signs of the comparison be `1`.
Let the chains over the remaining generators of the two cubes be parametrised by `j` and `j'`,
and let `σ` carry each parameter to one whose chain has, at the partner of every remaining
generator, the coefficient of the original chain at that generator.  Then `σ` carries the
differential induced on the rest part of the first cube to the one of the second. -/
theorem IsTrianglePair.pW_d_incl_comm
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hS : IsSignSystem sgn)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hM' : IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e')
    (hgauge : ∀ s, RestState k₁ k₂ k₃ b₃ s → triGauge sgn k₁ k₂ k₃ b₃ s = 1)
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    (hd' : ∀ f y, d' f y = ∑ x, f x * (inc' x y : R))
    (j : M →ₗ[R] (Gen Circ → R)) (j' : M' →ₗ[R] (Gen Circ' → R)) (σ : M → M')
    (hj' : ∀ m x, ¬ RestState k₁ k₂ k₃ b₃ x.1 → j' m x = 0)
    (hpart : ∀ m (w : Gen Circ) (x : Gen Circ'), RestState k₁ k₂ k₃ b₃ w.1 →
      Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x → j' (σ m) x = j m w)
    (m₀ m₁ : M)
    (h : pW (restr R (IsSource e)) (restr R (IsTarget e))
        (d (incl d (restr R (IsSource e)) (restr R (IsTarget e))
          (matchInv e fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) (j m₀))) = j m₁) :
    pW (restr R (IsSource e')) (restr R (IsTarget e'))
        (d' (incl d' (restr R (IsSource e')) (restr R (IsTarget e'))
          (matchInv e' fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) (j' (σ m₀)))) =
      j' (σ m₁) := by
  funext x
  rw [hM'.pW_apply]
  by_cases hx : RestState k₁ k₂ k₃ b₃ x.1
  · obtain ⟨β, hβ⟩ := hP.exists_partner_equiv
    obtain ⟨w, hw⟩ := β.surjective ⟨x, hx⟩
    have hwx : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w.1 x := by
      have := hβ w
      rwa [hw] at this
    have h1 : j' (σ m₁) x = d (incl d (restr R (IsSource e)) (restr R (IsTarget e))
        (matchInv e fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) (j m₀)) w.1 := by
      rw [hpart m₁ w.1 x w.2 hwx, ← h, hM.pW_apply,
        if_pos (show RestState k₁ k₂ k₃ b₃ w.1.1 from w.2)]
    rw [if_pos hx, h1, hM'.d_incl_apply hP.tri' hI' hU hd', hM.d_incl_apply hP.tri hI hU hd]
    simp only [ite_mul, zero_mul]
    rw [sum_restState, sum_restState]
    refine (Fintype.sum_equiv β _ _ fun w₀ => ?_).symm
    have hr := redMatrix_partner hP hm hΔ hU hS hs hI hI' hM hM' w₀.2 w.2 (hβ w₀) hwx
    rw [hgauge _ w₀.2, hgauge _ w.2, one_mul, one_mul] at hr
    rw [hpart m₀ w₀.1 (β w₀).1 w₀.2 (hβ w₀), hr]
  · rw [if_neg hx, hj' _ x hx]

open Classical in
/-- **The differentials on `X₁` and `Y₁` correspond**, for chains in other coordinates.  In the
setting of `KhovanovR3.IsTrianglePair.pW_d_incl_comm`, let the chains of the two cubes be
identified with modules `N`, `N'` by linear equivalences, and let `J : N → N'` carry every chain
to one that vanishes off the remaining generators of the second cube and has, at the partner of
every remaining generator of the first cube, the coefficient of the original chain at that
generator.  Then `J` carries the differential induced on the rest part of the first cube to the
one of the second. -/
theorem IsTrianglePair.conj_pW_d_incl_comm
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hS : IsSignSystem sgn)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hM' : IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e')
    (hgauge : ∀ s, RestState k₁ k₂ k₃ b₃ s → triGauge sgn k₁ k₂ k₃ b₃ s = 1)
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    (hd' : ∀ f y, d' f y = ∑ x, f x * (inc' x y : R))
    (Φ : (Gen Circ → R) ≃ₗ[R] M) (Φ' : (Gen Circ' → R) ≃ₗ[R] M') (J : M →ₗ[R] M')
    (hJ0 : ∀ v x, ¬ RestState k₁ k₂ k₃ b₃ x.1 → Φ'.symm (J v) x = 0)
    (hJ1 : ∀ v (w : Gen Circ) (x : Gen Circ'), RestState k₁ k₂ k₃ b₃ w.1 →
      Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x → Φ'.symm (J v) x = Φ.symm v w)
    (v : M) :
    J (pW (Φ.conj (restr R (IsSource e))) (Φ.conj (restr R (IsTarget e)))
        (Φ.conj d (incl (Φ.conj d) (Φ.conj (restr R (IsSource e)))
          (Φ.conj (restr R (IsTarget e)))
          (Φ.conj (matchInv e fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R))) v))) =
      pW (Φ'.conj (restr R (IsSource e'))) (Φ'.conj (restr R (IsTarget e')))
        (Φ'.conj d' (incl (Φ'.conj d') (Φ'.conj (restr R (IsSource e')))
          (Φ'.conj (restr R (IsTarget e')))
          (Φ'.conj (matchInv e' fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R))) (J v))) := by
  rw [pW_d_incl_conj_apply, pW_d_incl_conj_apply]
  have hrest : ∀ u : M, pW (restr R (IsSource e')) (restr R (IsTarget e')) (Φ'.symm (J u)) =
      Φ'.symm (J u) := by
    intro u
    funext x
    rw [hM'.pW_apply]
    by_cases hx : RestState k₁ k₂ k₃ b₃ x.1
    · rw [if_pos hx]
    · rw [if_neg hx, hJ0 u x hx]
  have key := hP.pW_d_incl_comm hm hΔ hU hS hs hI hI' hM hM' hgauge hd hd'
    (Φ.symm : M →ₗ[R] (Gen Circ → R))
    (pW (restr R (IsSource e')) (restr R (IsTarget e')) ∘ₗ
      (Φ'.symm : M' →ₗ[R] (Gen Circ' → R))) J
    (fun u x hx => by
      rw [LinearMap.comp_apply, hM'.pW_apply, if_neg hx])
    (fun u w x hw hp => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hrest]
      exact hJ1 u w x hw hp) v
    (Φ (pW (restr R (IsSource e)) (restr R (IsTarget e))
      (d (incl d (restr R (IsSource e)) (restr R (IsTarget e))
        (matchInv e fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) (Φ.symm v)))))
    (by rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hrest, hrest] at key
  rw [key, LinearEquiv.apply_symm_apply]

end Pair

section Signs

variable {n : ℕ}

/-- Two consecutive crossings that both carry the 0-resolution have the same standard sign. -/
theorem edgeSign_eq_of_adjacent {k₁ k₂ : Fin n} (hadj : (k₁ : ℕ) = k₂ + 1 ∨ (k₂ : ℕ) = k₁ + 1)
    {s : Fin n → Bool} (h1 : s k₁ = false) (h2 : s k₂ = false) :
    CubeCommutes.edgeSign s k₁ = CubeCommutes.edgeSign s k₂ := by
  unfold CubeCommutes.edgeSign
  congr 2
  refine Finset.filter_congr fun k _ => ?_
  by_cases hk1 : k = k₁
  · subst hk1
    simp [h1]
  · by_cases hk2 : k = k₂
    · subst hk2
      simp [h2]
    · have e1 : (k : ℕ) ≠ k₁ := fun h => hk1 (Fin.ext h)
      have e2 : (k : ℕ) ≠ k₂ := fun h => hk2 (Fin.ext h)
      have : k < k₁ ↔ k < k₂ := by
        rw [Fin.lt_def, Fin.lt_def]
        omega
      rw [this]

/-- The standard signs of the two edges at consecutive crossings `k₁`, `k₂` between the states
`(0, 1)`, `(1, 1)` and `(1, 0)` are opposite. -/
theorem edgeSign_mul_of_adjacent {k₁ k₂ : Fin n} (hadj : (k₁ : ℕ) = k₂ + 1 ∨ (k₂ : ℕ) = k₁ + 1)
    {s : Fin n → Bool} (h1 : s k₁ = true) (h2 : s k₂ = true) :
    CubeCommutes.edgeSign (update s k₂ false) k₂ *
      CubeCommutes.edgeSign (update s k₁ false) k₁ = -1 := by
  have hne : k₁ ≠ k₂ := by
    rintro rfl
    omega
  set s₀ : Fin n → Bool := update (update s k₁ false) k₂ false with hs₀
  have e1 : update s k₂ false = update s₀ k₁ true := by
    funext k
    by_cases hk1 : k = k₁
    · subst hk1
      rw [update_self, update_of_ne hne, h1]
    · rw [update_of_ne hk1, hs₀]
      by_cases hk2 : k = k₂
      · subst hk2
        rw [update_self, update_self]
      · rw [update_of_ne hk2, update_of_ne hk2, update_of_ne hk1]
  have e2 : update s k₁ false = update s₀ k₂ true := by
    funext k
    by_cases hk2 : k = k₂
    · subst hk2
      rw [update_self, update_of_ne hne.symm, h2]
    · rw [update_of_ne hk2, hs₀, update_of_ne hk2]
  have z1 : s₀ k₁ = false := by rw [hs₀, update_of_ne hne, update_self]
  have z2 : s₀ k₂ = false := by rw [hs₀, update_self]
  rw [e1, e2, edgeSign_update s₀ k₁ k₂ z1, edgeSign_update s₀ k₂ k₁ z2,
    edgeSign_eq_of_adjacent hadj z1 z2]
  have hsq := KhovanovB.CubeRelabel.edgeSign_mul_self s₀ k₂
  rcases hadj with h | h
  · have h21 : k₂ < k₁ := by rw [Fin.lt_def]; omega
    rw [if_neg (not_lt_of_gt h21), if_pos h21, mul_neg, hsq]
  · have h12 : k₁ < k₂ := by rw [Fin.lt_def]; omega
    rw [if_pos h12, if_neg (not_lt_of_gt h12), neg_mul, hsq]

end Signs

section SplitOff

variable {D : PD}

/-- For a crossing `c` whose 0-resolution, at the state of `T`, makes the arcs of `W` a circle
of their own, exactly one of the two arcs through `c` being among them, the relation
`KhovanovB.IsSplitOff` at `c`, for a dart `w` on the small circle and the label `1`, is the
relation "lift with the small circle labelled `false`" of the cube of circles. -/
theorem isSplitOff_iff_smallLift {c : D.Crossing} {w : D.Dart} {W : Set D.Edge}
    (hw : D.edgeOf w ∈ W) {T S : EnhancedState D}
    (hpq : (D.edgeOf (c, 0) ∈ W ∧ D.edgeOf (c, 2) ∉ W) ∨
      (D.edgeOf (c, 2) ∈ W ∧ D.edgeOf (c, 0) ∉ W))
    (hsmall : ∀ x ∈ W, ∀ y, D.circleOf (update T.state c false) x =
      D.circleOf (update T.state c false) y ↔ y ∈ W) :
    IsSplitOff D c w false T S ↔ T.state c = true ∧ S.state = update T.state c false ∧
      SmallLift D.circleOf W false (EnhancedState.equivSigma D T)
        (EnhancedState.equivSigma D S) := by
  constructor
  · rintro ⟨hTc, hS, -, hlab, hd, hl⟩
    rw [← hS] at hsmall
    refine ⟨hTc, hS, fun x hx => ?_, fun x hx => ?_⟩
    · show S.label (D.circleOf S.state x) = false
      rw [(hsmall x hx (D.edgeOf w)).2 hw]
      exact hlab
    · show S.label (D.circleOf S.state x) = T.label (D.circleOf T.state x)
      induction x using D.edge_cases with
      | dart d =>
        refine hd d fun h => hx ?_
        exact (hsmall (D.edgeOf w) hw (D.edgeOf d)).1 h.symm
      | loop l => exact hl l
  · rintro ⟨hTc, hS, hW, hN⟩
    rw [← hS] at hsmall
    refine ⟨hTc, hS, ?_, hW _ hw, fun d hd => hN (D.edgeOf d) fun h => hd ?_,
      fun l => hN (Sum.inr l) fun h => ?_⟩
    · rcases hpq with ⟨h0, h2⟩ | ⟨h2, h0⟩
      · exact ⟨(c, 0), rfl, (hsmall _ h0 (D.edgeOf w)).2 hw,
          fun h => h2 ((hsmall _ hw (D.edgeOf (c, 2))).1 h.symm)⟩
      · exact ⟨(c, 2), rfl, (hsmall _ h2 (D.edgeOf w)).2 hw,
          fun h => h0 ((hsmall _ hw (D.edgeOf (c, 0))).1 h.symm)⟩
    · exact (hsmall (D.edgeOf d) h (D.edgeOf w)).2 hw
    · exact D.dartCircle_ne_loopCircle S.state w l ((hsmall (D.edgeOf w) hw (Sum.inr l)).2 h)

end SplitOff

section Package

variable {R : Type u} [CommRing R] {D : PD} {k₁ k₂ k₃ : D.Crossing} {W : Set D.Edge}

/-- The restriction of the chains on pairs to the generators with a property, on the chains on
enhanced states. -/
theorem sigmaChains_conj_restr_apply (P : Gen D.Circle → Prop) [DecidablePred P]
    (f : EnhancedState D → R) (S : EnhancedState D) :
    (sigmaChains R D).conj (restr R P) f S =
      if P (EnhancedState.equivSigma D S) then f S else 0 :=
  rfl

/-- The chains on enhanced states that the restriction to the generators with a property keeps are
those that vanish off the enhanced states with this property. -/
theorem mem_range_sigmaChains_conj_restr {P : Gen D.Circle → Prop} {hP : DecidablePred P}
    (f : EnhancedState D → R) : f ∈ LinearMap.range ((sigmaChains R D).conj (restr R P)) ↔
      ∀ S, f S ≠ 0 → P (EnhancedState.equivSigma D S) := by
  constructor
  · rintro ⟨u, rfl⟩ S hS
    by_contra hn
    exact hS (by rw [sigmaChains_conj_restr_apply, if_neg hn])
  · intro hf
    refine ⟨f, funext fun S => ?_⟩
    rw [sigmaChains_conj_restr_apply]
    by_cases h0 : f S = 0
    · rw [h0, ite_self]
    · rw [if_pos (hf S h0)]

/-- The values of the map that splits off the small circle of a triangle and labels it by `1`, on
the chains over the states `(1, 1, 0)`: they are the chains over the states `(1, 0, 0)` in which the
small circle is labelled by `1`. -/
theorem IsTriangleMatching.exists_splitOff_eq_iff
    {e : (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
      (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
        Rest D.Circle k₁ k₂ k₃ false ≃ Gen D.Circle}
    (hM : IsTriangleMatching D.circleOf k₁ k₂ k₃ false W e)
    (hT : IsTriangleCube D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      k₁ k₂ k₃ false W) {w : D.Dart} (hw : D.edgeOf w ∈ W) (f : EnhancedState D → R) :
    (∃ u : EnhancedState D → R, (∀ T, u T ≠ 0 →
        T.state k₁ = true ∧ T.state k₂ = true ∧ T.state k₃ = false) ∧
        splitOff R D k₂ w false u = f) ↔
      ∀ S, f S ≠ 0 → S.state k₁ = true ∧ S.state k₂ = false ∧ S.state k₃ = false ∧
        ∀ x ∈ W, S.label (D.circleOf S.state x) = false := by
  classical
  have hiff : ∀ T S : EnhancedState D, T.state k₁ = true → T.state k₂ = true →
      T.state k₃ = false → (IsSplitOff D k₂ w false T S ↔
        (EnhancedState.equivSigma D S).1 = update (EnhancedState.equivSigma D T).1 k₂ false ∧
          SmallLift D.circleOf W false (EnhancedState.equivSigma D T)
            (EnhancedState.equivSigma D S)) := fun T S t1 t2 t3 =>
    (isSplitOff_iff_smallLift hw hT.pq₂ (hT.small _ (by rw [update_of_ne hT.ne₁₂]; exact t1)
      (update_self _ _ _) (by rw [update_of_ne hT.ne₂₃.symm]; exact t3))).trans
      ⟨fun h => h.2, fun h => ⟨t2, h⟩⟩
  constructor
  · rintro ⟨u, hu, rfl⟩ S hS
    obtain ⟨T, -, hTS⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ T, u T * (if IsSplitOff D k₂ w false T S then (1 : R) else 0) ≠ 0 from hS)
    obtain ⟨t1, t2, t3⟩ := hu T fun h => hTS (by rw [h, zero_mul])
    have hs : IsSplitOff D k₂ w false T S := by
      by_contra h
      exact hTS (by rw [if_neg h, mul_zero])
    obtain ⟨hst, hl⟩ := (hiff T S t1 t2 t3).1 hs
    have hst' : S.state = update T.state k₂ false := hst
    exact ⟨by rw [hst', update_of_ne hT.ne₁₂, t1], by rw [hst', update_self],
      by rw [hst', update_of_ne hT.ne₂₃.symm, t3], hl.1⟩
  · intro hf
    refine ⟨fun T => if h : T.state k₁ = true ∧ T.state k₂ = true ∧ T.state k₃ = false then
      f ((EnhancedState.equivSigma D).symm (e (Sum.inl (Sum.inr
        ⟨EnhancedState.equivSigma D T, h⟩)))) else 0, fun T h => ?_, ?_⟩
    · by_contra hn
      exact h (dif_neg hn)
    · funext S
      show ∑ T, _ * (if IsSplitOff D k₂ w false T S then (1 : R) else 0) = f S
      by_cases hS : f S = 0
      · rw [hS]
        refine Finset.sum_eq_zero fun T _ => ?_
        by_cases h : T.state k₁ = true ∧ T.state k₂ = true ∧ T.state k₃ = false
        · by_cases hs : IsSplitOff D k₂ w false T S
          · obtain ⟨hst, hl⟩ := (hiff T S h.1 h.2.1 h.2.2).1 hs
            have := hM.eq_tgtLift hT ⟨EnhancedState.equivSigma D T, h⟩ hst hl
            rw [dif_pos h, ← this, Equiv.symm_apply_apply, hS, zero_mul]
          · rw [if_neg hs, mul_zero]
        · rw [dif_neg h, zero_mul]
      · obtain ⟨T₀, hT₀⟩ := (hM.exists_tgtLift_iff hT (EnhancedState.equivSigma D S)).2 (hf S hS)
        have h0 : (EnhancedState.equivSigma D).symm (e (Sum.inl (Sum.inr T₀))) = S := by
          rw [hT₀, Equiv.symm_apply_apply]
        have hs0 : IsSplitOff D k₂ w false ((EnhancedState.equivSigma D).symm T₀.1) S := by
          refine (hiff _ S T₀.2.1 T₀.2.2.1 T₀.2.2.2).2 ?_
          rw [Equiv.apply_symm_apply, ← hT₀]
          exact hM.tgtLift T₀
        rw [Finset.sum_eq_single ((EnhancedState.equivSigma D).symm T₀.1)]
        · have h : ((EnhancedState.equivSigma D).symm T₀.1).state k₁ = true ∧
              ((EnhancedState.equivSigma D).symm T₀.1).state k₂ = true ∧
              ((EnhancedState.equivSigma D).symm T₀.1).state k₃ = false := T₀.2
          rw [dif_pos h, if_pos hs0, mul_one]
          refine congrArg f ?_
          rw [← h0]
          congr 4
        · intro T _ hne
          by_cases h : T.state k₁ = true ∧ T.state k₂ = true ∧ T.state k₃ = false
          · rw [if_neg, mul_zero]
            intro hs
            obtain ⟨hst, hl⟩ := (hiff T S h.1 h.2.1 h.2.2).1 hs
            have h2 := hM.eq_tgtLift hT ⟨EnhancedState.equivSigma D T, h⟩ hst hl
            rw [← hT₀] at h2
            have h3 : (⟨EnhancedState.equivSigma D T, h⟩ : Tgt D.Circle k₁ k₂ k₃ false) = T₀ :=
              (Sum.inr_injective (Sum.inl_injective (e.injective h2))).symm
            apply hne
            rw [← h3, Equiv.symm_apply_apply]
          · rw [dif_neg h, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h

open Classical in
/-- **Lee's cancellation for the chains of a planar diagram with a triangle.**  Let the
crossings `k₁`, `k₂`, `k₃` of a planar diagram form a triangle of its cube of circles, the arcs
of `W` forming a circle in the states `(1, 0, 0)`, let `k₁` and `k₂` be consecutive in the order
of the crossings, let `w` be a dart on an arc of `W` and let `e` list the generators as matched
pairs and remaining generators (`KhovanovR3.IsTriangleMatching`).  Then the restrictions of the
chains of the diagram to the sources and to the targets of the matched pairs, with the inverse
`ψ` of the diagonal block of the differential `d`, form a cancellation; the sources fall into
two parts (the enhanced states over `(0, 0, 0)` and those over `(1, 0, 0)` in which the small
circle is labelled `1`, whose chains are the images under `KhovanovB.splitOff` of the chains over
`(1, 1, 0)`); everything respects the bigrading; and on the chains `v` over the
remaining enhanced states the map `v ↦ v - ψ (d v)` is `v ↦ v + t (δ v)`, where `δ` is the edge
map at `k₁` out of the states `(0, 1, 0)` without its sign and `t` is `KhovanovB.splitOff` at
`k₂` for the circle through `w` and the label `1`. -/
theorem IsTriangleMatching.cancellation_chains
    {e : (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
      (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
        Rest D.Circle k₁ k₂ k₃ false ≃ Gen D.Circle}
    (hM : IsTriangleMatching D.circleOf k₁ k₂ k₃ false W e) (hD : D.IsPlanar)
    (hT : IsTriangleCube D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      k₁ k₂ k₃ false W)
    (hadj : (k₁ : ℕ) = k₂ + 1 ∨ (k₂ : ℕ) = k₁ + 1) {w : D.Dart} (hw : D.edgeOf w ∈ W) :
    IsCancellation (differential R D) ((sigmaChains R D).conj (restr R (IsSource e)))
        ((sigmaChains R D).conj (restr R (IsTarget e)))
        ((sigmaChains R D).conj
          (matchInv e fun k => (matchSign (Λ := ℤ) CubeCommutes.edgeSign k₁ k₂ k₃ false k : R))) ∧
      (∃ p₁ p₂ : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R),
        IsTwoParts ((sigmaChains R D).conj (restr R (IsSource e))) p₁ p₂ ∧
        (∀ j, IsGraded (fun i => bracketPiece R D i j) (differential R D)
          ((sigmaChains R D).conj (restr R (IsSource e)))
          ((sigmaChains R D).conj (restr R (IsTarget e)))
          ((sigmaChains R D).conj
            (matchInv e fun k => (matchSign (Λ := ℤ) CubeCommutes.edgeSign k₁ k₂ k₃ false k : R)))
          p₁ p₂) ∧
        (∀ f, f ∈ LinearMap.range p₁ ↔ ∀ S, f S ≠ 0 →
          S.state k₁ = false ∧ S.state k₂ = false ∧ S.state k₃ = false) ∧
        ∀ f, f ∈ LinearMap.range p₂ ↔ ∃ u : EnhancedState D → R, (∀ T, u T ≠ 0 →
          T.state k₁ = true ∧ T.state k₂ = true ∧ T.state k₃ = false) ∧
          splitOff R D k₂ w false u = f) ∧
      (∀ (f : EnhancedState D → R) (S : EnhancedState D),
        pW ((sigmaChains R D).conj (restr R (IsSource e)))
          ((sigmaChains R D).conj (restr R (IsTarget e))) f S =
          if RestState k₁ k₂ k₃ false S.state then f S else 0) ∧
      ∀ v : EnhancedState D → R, (∀ S, v S ≠ 0 → RestState k₁ k₂ k₃ false S.state) →
        incl (differential R D) ((sigmaChains R D).conj (restr R (IsSource e)))
            ((sigmaChains R D).conj (restr R (IsTarget e)))
            ((sigmaChains R D).conj
              (matchInv e fun k => (matchSign (Λ := ℤ) CubeCommutes.edgeSign k₁ k₂ k₃ false k : R))) v =
          v + splitOff R D k₂ w false
            (Matrix.vecMulLinear (Matrix.of fun S T : EnhancedState D =>
              if S.state k₂ = true ∧ S.state k₁ = false ∧ S.state k₃ = false ∧
                  T.state k₁ = true
              then ((incidence D S T).natAbs : R) else 0) v) := by
  have hI : IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff CubeCommutes.edgeSign
      (PlanarCube.incidence D) :=
    CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _
  have hU := isUnital_mulCoeff_comulCoeff
  have hsq : ∀ (s : D.State) (c : D.Crossing),
      CubeCommutes.edgeSign s c * CubeCommutes.edgeSign s c = 1 :=
    KhovanovB.CubeRelabel.edgeSign_mul_self
  have hd : ∀ (f : Gen D.Circle → R) (y : Gen D.Circle),
      (sigmaChains R D).symm.conj (differential R D) f y =
        ∑ x, f x * (PlanarCube.incidence D x y : R) :=
    sigmaChains_symm_conj_differential hD
  have hdd : ∀ f : Gen D.Circle → R, (sigmaChains R D).symm.conj (differential R D)
      ((sigmaChains R D).symm.conj (differential R D) f) = 0 := by
    intro f
    have h := LinearMap.congr_fun (differential_comp_differential R hD) (sigmaChains R D f)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, h, map_zero]
  have hc₀ := hM.isCancellation (R := R) hT hI hU hsq hd hdd
  have hc := hc₀.conj (sigmaChains R D)
  rw [sigmaChains_conj_symm_conj] at hc
  have h2 := (hM.isTwoParts (R := R) hT).conj (sigmaChains R D)
  have hz : ∀ k : Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false,
      (matchSign CubeCommutes.edgeSign k₁ k₂ k₃ false k : ℤ) ≠ 0 := by
    intro k hk
    rcases k with T | T
    · have := hsq T.1.1 k₁
      rw [show CubeCommutes.edgeSign T.1.1 k₁ = 0 from hk] at this
      simp at this
    · have := hsq (update T.1.1 k₂ false) k₂
      rw [show CubeCommutes.edgeSign (update T.1.1 k₂ false) k₂ = 0 from hk] at this
      simp at this
  have hpW : ∀ (f : EnhancedState D → R) (S : EnhancedState D),
      pW ((sigmaChains R D).conj (restr R (IsSource e)))
        ((sigmaChains R D).conj (restr R (IsTarget e))) f S =
        if RestState k₁ k₂ k₃ false S.state then f S else 0 := by
    intro f S
    rw [pW_conj_apply, sigmaChains_apply, hM.pW_apply]
    rfl
  refine ⟨hc, ⟨_, _, h2, fun j => ⟨fun i x hx => differential_mem_bracketPiece R hD hx,
    fun i x hx S hS => hx S fun h0 => hS ?_, fun i x hx S hS => hx S fun h0 => hS ?_,
    fun i x hx S hS => hx S fun h0 => hS ?_, fun i x hx S hS => hx S fun h0 => hS ?_,
    fun i x hx S hS => ?_⟩, mem_range_sigmaChains_conj_restr,
    fun f => (mem_range_sigmaChains_conj_restr f).trans
      (hM.exists_splitOff_eq_iff hT hw f).symm⟩, hpW, fun v hv => ?_⟩
  · rw [sigmaChains_conj_restr_apply, h0, ite_self]
  · rw [sigmaChains_conj_restr_apply, h0, ite_self]
  · rw [sigmaChains_conj_restr_apply, h0, ite_self]
  · rw [sigmaChains_conj_restr_apply, h0, ite_self]
  · -- `ψ` lowers the height by one
    rw [sigmaChains_conj_apply] at hS
    obtain ⟨t, ht⟩ := e.surjective (EnhancedState.equivSigma D S)
    rw [← ht] at hS
    rcases t with k | t
    · rw [matchInv_apply_inl] at hS
      have hT0 : x ((EnhancedState.equivSigma D).symm (e (Sum.inr (Sum.inl k)))) ≠ 0 :=
        fun h0 => hS (by rw [h0, mul_zero])
      obtain ⟨h1, h2'⟩ := hx _ hT0
      have hinc : incidence D S ((EnhancedState.equivSigma D).symm (e (Sum.inr (Sum.inl k))))
          ≠ 0 := by
        rw [incidence_eq_planarCube hD, Equiv.apply_symm_apply, ← ht,
          hM.inc_matched hT hI hU k]
        exact hz k
      obtain ⟨h3, h4⟩ := incidence_ne_zero hD hinc
      exact ⟨by omega, by omega⟩
    · rw [matchInv_apply_inr] at hS
      exact absurd rfl hS
  · -- the chains `v - ψ (d v)`
    have hpWv : pW ((sigmaChains R D).conj (restr R (IsSource e)))
        ((sigmaChains R D).conj (restr R (IsTarget e))) v = v := by
      funext S
      rw [hpW]
      by_cases h0 : v S = 0
      · rw [h0, ite_self]
      · rw [if_pos (hv S h0)]
    have hm0 : ∀ a b c, 0 ≤ CubeCommutes.mulCoeff a b c := by decide
    have hΔ0 : ∀ a b c, 0 ≤ CubeCommutes.comulCoeff a b c := by decide
    rw [incl_apply, hpWv, sub_eq_add_neg]
    congr 1
    funext S
    rw [Pi.neg_apply, sigmaChains_conj_apply]
    have hdv : (fun x => differential R D v ((EnhancedState.equivSigma D).symm x)) =
        (sigmaChains R D).symm.conj (differential R D) ((sigmaChains R D).symm v) := by
      funext x
      rfl
    rw [hdv, hM.matchInv_d_apply hT hI hd hsq
      (fun x y hx hy => natAbs_inc_eq hI hm0 hΔ0 hsq hx hy)
      (fun s h1 h2 => edgeSign_mul_of_adjacent hadj h1 h2) ((sigmaChains R D).symm v)
      (fun x hx => hv _ hx), neg_neg]
    show _ = ∑ T : EnhancedState D, (∑ x : EnhancedState D, v x *
      (if x.state k₂ = true ∧ x.state k₁ = false ∧ x.state k₃ = false ∧ T.state k₁ = true
        then ((incidence D x T).natAbs : R) else 0)) *
      (if IsSplitOff D k₂ w false T S then (1 : R) else 0)
    refine (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun T => ?_).symm
    have h1 : (∑ x : EnhancedState D, v x *
        (if x.state k₂ = true ∧ x.state k₁ = false ∧ x.state k₃ = false ∧ T.state k₁ = true
          then ((incidence D x T).natAbs : R) else 0)) =
        ∑ x : Gen D.Circle, (sigmaChains R D).symm v x *
          (if x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧
            (EnhancedState.equivSigma D T).1 k₁ = true
          then ((PlanarCube.incidence D x (EnhancedState.equivSigma D T)).natAbs : R) else 0) :=
      Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => by
        rw [incidence_eq_planarCube hD]
        rfl
    rw [h1]
    by_cases h0 : (∑ x : Gen D.Circle, (sigmaChains R D).symm v x *
          (if x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧
            (EnhancedState.equivSigma D T).1 k₁ = true
          then ((PlanarCube.incidence D x (EnhancedState.equivSigma D T)).natAbs : R) else 0)) = 0
    · rw [h0, zero_mul, zero_mul]
    · obtain ⟨t1, t2, t3⟩ := tgtState_of_sum_ne_zero hT hI _ _ h0
      have hiff : IsSplitOff D k₂ w false T S ↔ (EnhancedState.equivSigma D T).1 k₂ = true ∧
          (EnhancedState.equivSigma D S).1 = update (EnhancedState.equivSigma D T).1 k₂ false ∧
          SmallLift D.circleOf W false (EnhancedState.equivSigma D T)
            (EnhancedState.equivSigma D S) :=
        isSplitOff_iff_smallLift hw hT.pq₂
          (hT.small _ (by rw [update_of_ne hT.ne₁₂]; exact t1) (update_self _ _ _)
            (by rw [update_of_ne hT.ne₂₃.symm]; exact t3))
      congr 1
      by_cases hs : IsSplitOff D k₂ w false T S
      · rw [if_pos hs, if_pos (hiff.1 hs)]
      · rw [if_neg hs, if_neg fun h => hs (hiff.2 h)]

end Package

section Push

variable {ι ι' X' : Type*} [DecidableEq ι] [DecidableEq ι'] {Circ' : (ι' → Bool) → Type*}
  {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W' : Set X'}
  (e : ι ≃ ι')
  {e₀ : (Src (pullCirc e Circ') k₁ k₂ k₃ b₃ ⊕ Tgt (pullCirc e Circ') k₁ k₂ k₃ b₃) ⊕
    (Src (pullCirc e Circ') k₁ k₂ k₃ b₃ ⊕ Tgt (pullCirc e Circ') k₁ k₂ k₃ b₃) ⊕
      Rest (pullCirc e Circ') k₁ k₂ k₃ b₃ ≃ Gen (pullCirc e Circ')}
  {e₁ : (Src Circ' (e k₁) (e k₂) (e k₃) b₃ ⊕ Tgt Circ' (e k₁) (e k₂) (e k₃) b₃) ⊕
    (Src Circ' (e k₁) (e k₂) (e k₃) b₃ ⊕ Tgt Circ' (e k₁) (e k₂) (e k₃) b₃) ⊕
      Rest Circ' (e k₁) (e k₂) (e k₃) b₃ ≃ Gen Circ'}

omit [DecidableEq ι] [DecidableEq ι'] in
/-- The states left over by the matchings of a triangle, in the relabelled cube and in the
original one. -/
theorem restState_push_iff (g : Gen (pullCirc e Circ')) :
    RestState k₁ k₂ k₃ b₃ g.1 ↔ RestState (e k₁) (e k₂) (e k₃) b₃ (push e Circ' g).1 := by
  unfold RestState
  rw [push_fst]
  simp only [comp_apply, Equiv.symm_apply_apply]

/-- The sources of the matched pairs of a triangle, in the relabelled cube and in the original
one. -/
theorem isSource_push_iff (hT : IsTriangleCube circ' p' q' (e k₁) (e k₂) (e k₃) b₃ W')
    (hM₀ : IsTriangleMatching (pullCircle e circ') k₁ k₂ k₃ b₃ W' e₀)
    (hM₁ : IsTriangleMatching circ' (e k₁) (e k₂) (e k₃) b₃ W' e₁)
    (g : Gen (pullCirc e Circ')) : IsSource e₀ g ↔ IsSource e₁ (push e Circ' g) := by
  rw [hM₀.isSource_iff (hT.pull e), hM₁.isSource_iff hT]
  obtain ⟨s, l⟩ := g
  have hp : push e Circ' ⟨s, l⟩ = ⟨s ∘ e.symm, l⟩ := rfl
  rw [hp]
  simp only [comp_apply, Equiv.symm_apply_apply]

/-- The targets of the matched pairs of a triangle, in the relabelled cube and in the original
one. -/
theorem isTarget_push_iff (hT : IsTriangleCube circ' p' q' (e k₁) (e k₂) (e k₃) b₃ W')
    (hM₀ : IsTriangleMatching (pullCircle e circ') k₁ k₂ k₃ b₃ W' e₀)
    (hM₁ : IsTriangleMatching circ' (e k₁) (e k₂) (e k₃) b₃ W' e₁)
    (g : Gen (pullCirc e Circ')) : IsTarget e₀ g ↔ IsTarget e₁ (push e Circ' g) := by
  rw [hM₀.isTarget_iff, hM₁.isTarget_iff, isSource_push_iff e hT hM₀ hM₁, restState_push_iff e]

end Push

section Chains

variable {R : Type u} [CommRing R] {D D' : PD}

/-- The chains on the generators of the cube of circles of `D'`, with its crossings named by the
crossings of `D`, as chains on the enhanced states of `D'`. -/
def pullChains (R : Type u) [CommRing R] (e : D.Crossing ≃ D'.Crossing) :
    (Gen (pullCirc e D'.Circle) → R) ≃ₗ[R] (EnhancedState D' → R) :=
  LinearEquiv.funCongrLeft R R ((EnhancedState.equivSigma D').trans (push e D'.Circle).symm)

variable (e : D.Crossing ≃ D'.Crossing)

/-- Pulling chains back relabels the enhanced states. -/
theorem pullChains_apply (f : Gen (pullCirc e D'.Circle) → R) (S : EnhancedState D') :
    pullChains R e f S = f ((push e D'.Circle).symm (EnhancedState.equivSigma D' S)) :=
  rfl

/-- Pushing chains forward relabels the generators. -/
theorem pullChains_symm_apply (f : EnhancedState D' → R) (x : Gen (pullCirc e D'.Circle)) :
    (pullChains R e).symm f x = f ((EnhancedState.equivSigma D').symm (push e D'.Circle x)) :=
  rfl

/-- The restriction of the chains of the relabelled cube to the generators with a property, on
the chains on enhanced states. -/
theorem pullChains_conj_restr_apply (P : Gen (pullCirc e D'.Circle) → Prop) [DecidablePred P]
    (f : EnhancedState D' → R) (S : EnhancedState D') :
    (pullChains R e).conj (restr R P) f S =
      if P ((push e D'.Circle).symm (EnhancedState.equivSigma D' S)) then f S else 0 := by
  show restr R P ((pullChains R e).symm f) _ = _
  rw [restr_apply, pullChains_symm_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

/-- The differential of `D'`, carried to the chains of the relabelled cube, has the incidence
numbers of the cube of resolutions of `D'` as its matrix. -/
theorem pullChains_symm_conj_differential (hD' : D'.IsPlanar)
    (f : Gen (pullCirc e D'.Circle) → R) (y : Gen (pullCirc e D'.Circle)) :
    (pullChains R e).symm.conj (differential R D') f y =
      ∑ x, f x * (PlanarCube.incidence D' (push e D'.Circle x) (push e D'.Circle y) : R) := by
  show differential R D' (pullChains R e f)
    ((EnhancedState.equivSigma D').symm (push e D'.Circle y)) = _
  rw [differential_apply]
  refine Fintype.sum_equiv ((EnhancedState.equivSigma D').trans (push e D'.Circle).symm) _ _
    fun x => ?_
  rw [incidence_eq_planarCube hD', Equiv.apply_symm_apply, pullChains_apply]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Conjugating by the pullback undoes conjugating by its inverse. -/
theorem pullChains_conj_symm_conj (g : Module.End R (EnhancedState D' → R)) :
    (pullChains R e).conj ((pullChains R e).symm.conj g) = g := by
  ext f S
  simp [LinearEquiv.conj_apply]

end Chains

section Partner

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {k₁ k₂ k₃ : D.Crossing} {b₃ : Bool}
  {W : Set D.Edge} {W' : Set D'.Edge} {Y : Type*} {φ : Y → D.Edge} {φ' : Y → D'.Edge}
  {p q : D.Crossing → D.Edge} {p' q' : D.Crossing → D'.Edge}

/-- **The partner bijection on enhanced states.**  For two diagrams whose cubes of circles are
related as the two sides of the third Reidemeister move, the enhanced states of the first over
the states left over by the matchings correspond bijectively to those of the second, each to
its partner. -/
theorem exists_partner_enhancedState
    (hP : IsTrianglePair D.circleOf p q (pullCircle e D'.circleOf) p' q' k₁ k₂ k₃ b₃ W W' φ φ') :
    ∃ β : {S : EnhancedState D // RestState k₁ k₂ k₃ b₃ S.state} ≃
        {S' : EnhancedState D' // RestState (e k₁) (e k₂) (e k₃) b₃ S'.state},
      (∀ S, ∃ x : Gen (pullCirc e D'.Circle),
        Partner φ φ' D.circleOf (pullCircle e D'.circleOf) k₁ k₂ k₃ b₃
          (EnhancedState.equivSigma D S.1) x ∧
          (β S).1 = (EnhancedState.equivSigma D').symm (push e D'.Circle x)) ∧
      ∀ (w : Gen D.Circle) (hw : RestState k₁ k₂ k₃ b₃ w.1) (x : Gen (pullCirc e D'.Circle)),
        Partner φ φ' D.circleOf (pullCircle e D'.circleOf) k₁ k₂ k₃ b₃ w x →
          (β ⟨(EnhancedState.equivSigma D).symm w, hw⟩).1 =
            (EnhancedState.equivSigma D').symm (push e D'.Circle x) := by
  obtain ⟨β₀, hβ₀⟩ := hP.exists_partner_equiv
  let E₁ : {S : EnhancedState D // RestState k₁ k₂ k₃ b₃ S.state} ≃ Rest D.Circle k₁ k₂ k₃ b₃ :=
    (EnhancedState.equivSigma D).subtypeEquiv fun S => Iff.rfl
  let E₂ : Rest (pullCirc e D'.Circle) k₁ k₂ k₃ b₃ ≃
      {S' : EnhancedState D' // RestState (e k₁) (e k₂) (e k₃) b₃ S'.state} :=
    ((push e D'.Circle).trans (EnhancedState.equivSigma D').symm).subtypeEquiv
      fun g => restState_push_iff e g
  refine ⟨E₁.trans (β₀.trans E₂), fun S => ⟨(β₀ (E₁ S)).1, hβ₀ (E₁ S), rfl⟩,
    fun w hw x hx => ?_⟩
  have h1 := hβ₀ ⟨w, hw⟩
  have h2 : (β₀ ⟨w, hw⟩).1 = x :=
    h1.1.unique_right hP.tri'.surj hx.1 (h1.2.trans hx.2.symm)
  have h3 : E₁ ⟨(EnhancedState.equivSigma D).symm w, hw⟩ = ⟨w, hw⟩ :=
    Subtype.ext (Equiv.apply_symm_apply _ _)
  show (EnhancedState.equivSigma D').symm (push e D'.Circle
    (β₀ (E₁ ⟨(EnhancedState.equivSigma D).symm w, hw⟩)).1) = _
  rw [h3, h2]

end Partner

section Transport

variable {R : Type u} [CommRing R] {D D' : PD} {a b c : D.Crossing}

/-- **The chains left over on the two sides of a triangle move.**  A bijection `β` between the
enhanced states left over by the matchings on the two sides, which carries the state of an
enhanced state to the state with the two crossings `a`, `b` exchanged where the third crossing
`c` carries the 1-smoothing and which keeps the height and the degree, induces a map of chains
with the following properties: it carries the chains over the states `(a, b, c) = (1, 0, 0)` onto
the chains over the corresponding states and the chains over the states with `c = 1` onto the
chains over the states with `c = 1`; it is injective on the sum of the two; it carries an
enhanced state to an enhanced state with the state described above; and it keeps the
bigrading. -/
theorem transport_partner_clauses (e : D.Crossing ≃ D'.Crossing) (hac : a ≠ c) (hbc : b ≠ c)
    (β : {S : EnhancedState D // RestState b a c false S.state} ≃
      {S' : EnhancedState D' // RestState (e b) (e a) (e c) false S'.state})
    (hβs : ∀ S k, (β S).1.state (e k) =
      S.1.state (if S.1.state c = true then Equiv.swap a b k else k))
    (hβd : ∀ S, (β S).1.height = S.1.height ∧ (β S).1.qDegree = S.1.qDegree)
    (P₀ P₁ : Submodule R (EnhancedState D → R)) (Q₀ Q₁ : Submodule R (EnhancedState D' → R))
    (hP₀ : ∀ f, f ∈ P₀ ↔
      ∀ S, f S ≠ 0 → S.state c = false ∧ S.state b = false ∧ S.state a = true)
    (hP₁ : ∀ f, f ∈ P₁ ↔ ∀ S, f S ≠ 0 → S.state c = true)
    (hQ₀ : ∀ f, f ∈ Q₀ ↔
      ∀ S, f S ≠ 0 → S.state (e c) = false ∧ S.state (e a) = true ∧ S.state (e b) = false)
    (hQ₁ : ∀ f, f ∈ Q₁ ↔ ∀ S, f S ≠ 0 → S.state (e c) = true) :
    (∀ f, f ∈ P₀ ⊔ P₁ ↔ ∀ S, f S ≠ 0 → RestState b a c false S.state) ∧
    (∀ f, f ∈ Q₀ ⊔ Q₁ ↔ ∀ S, f S ≠ 0 → RestState (e b) (e a) (e c) false S.state) ∧
    P₀.map (transport R β) = Q₀ ∧ P₁.map (transport R β) = Q₁ ∧
    (∀ v ∈ P₀ ⊔ P₁, transport R β v = 0 → v = 0) ∧
    (∀ S, Pi.single S (1 : R) ∈ P₀ ⊔ P₁ →
      ∃ S', transport R β (Pi.single S 1) = Pi.single S' 1 ∧
        ∀ k, S'.state (e k) =
          S.state (if S.state c = true then Equiv.swap a b k else k : Fin D.numCrossings)) ∧
    ∀ i j, ∀ v ∈ (P₀ ⊔ P₁) ⊓ bracketPiece R D i j, transport R β v ∈ bracketPiece R D' i j := by
  -- the state at the third crossing is kept
  have hc : ∀ S, (β S).1.state (e c) = S.1.state c := fun S => by
    rw [hβs S c]
    by_cases h : S.1.state c = true
    · rw [if_pos h, Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
    · rw [if_neg h]
  have hk : ∀ S, S.1.state c = false → ∀ k, (β S).1.state (e k) = S.1.state k := fun S h k => by
    rw [hβs S k, if_neg (by rw [h]; exact Bool.false_ne_true)]
  have hP : ∀ f, f ∈ P₀ ⊔ P₁ ↔ ∀ S, f S ≠ 0 → RestState b a c false S.state := fun f => by
    rw [mem_sup_iff_of_support _ _ P₀ P₁ hP₀ hP₁]
    refine forall_congr' fun S => imp_congr_right fun _ => ?_
    unfold RestState
    constructor
    · rintro (⟨-, h2, h3⟩ | h)
      · exact Or.inr ⟨h2, h3⟩
      · exact Or.inl (by rw [h]; exact Bool.false_ne_true.symm)
    · rintro (h | ⟨h2, h3⟩)
      · exact Or.inr (by simpa using h)
      · by_cases h : S.state c = true
        · exact Or.inr h
        · exact Or.inl ⟨by simpa using h, h2, h3⟩
  have hQ : ∀ f, f ∈ Q₀ ⊔ Q₁ ↔ ∀ S, f S ≠ 0 → RestState (e b) (e a) (e c) false S.state :=
    fun f => by
    rw [mem_sup_iff_of_support _ _ Q₀ Q₁ hQ₀ hQ₁]
    refine forall_congr' fun S => imp_congr_right fun _ => ?_
    unfold RestState
    constructor
    · rintro (⟨-, h2, h3⟩ | h)
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl (by rw [h]; exact Bool.false_ne_true.symm)
    · rintro (h | ⟨h2, h3⟩)
      · exact Or.inr (by simpa using h)
      · by_cases h : S.state (e c) = true
        · exact Or.inr h
        · exact Or.inl ⟨by simpa using h, h3, h2⟩
  have hback : ∀ g : EnhancedState D' → R,
      (∀ S, g S ≠ 0 → RestState (e b) (e a) (e c) false S.state) →
        transport R β (transport R β.symm g) = g := fun g hg => by
    have := transport_symm_transport (R := R) β.symm hg
    rwa [Equiv.symm_symm] at this
  refine ⟨hP, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · -- the chains over `(a, b, c) = (1, 0, 0)`
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      refine (hQ₀ _).2 fun S' hS' => ?_
      obtain ⟨w, rfl, hw⟩ := exists_of_transport_ne_zero β hS'
      obtain ⟨h1, h2, h3⟩ := (hP₀ f).1 hf w.1 hw
      exact ⟨(hc w).trans h1, (hk w h1 a).trans h3, (hk w h1 b).trans h2⟩
    · intro g hg
      have hg' := (hQ₀ g).1 hg
      refine ⟨transport R β.symm g, (hP₀ _).2 fun S hS => ?_, hback g fun S hS =>
        Or.inr ⟨(hg' S hS).2.2, (hg' S hS).2.1⟩⟩
      obtain ⟨w', rfl, hw'⟩ := exists_of_transport_ne_zero β.symm hS
      obtain ⟨h1, h2, h3⟩ := hg' w'.1 hw'
      have e1 : β (β.symm w') = w' := β.apply_symm_apply w'
      have h1' : (β.symm w').1.state c = false := by
        rw [← hc, e1]; exact h1
      refine ⟨h1', ?_, ?_⟩
      · rw [← hk _ h1' b, e1]; exact h3
      · rw [← hk _ h1' a, e1]; exact h2
  · -- the chains over the states with `c = 1`
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      refine (hQ₁ _).2 fun S' hS' => ?_
      obtain ⟨w, rfl, hw⟩ := exists_of_transport_ne_zero β hS'
      exact (hc w).trans ((hP₁ f).1 hf w.1 hw)
    · intro g hg
      have hg' := (hQ₁ g).1 hg
      refine ⟨transport R β.symm g, (hP₁ _).2 fun S hS => ?_, hback g fun S hS =>
        Or.inl (by rw [hg' S hS]; exact Bool.false_ne_true.symm)⟩
      obtain ⟨w', rfl, hw'⟩ := exists_of_transport_ne_zero β.symm hS
      rw [← hc, β.apply_symm_apply]
      exact hg' w'.1 hw'
  · -- injectivity
    intro v hv h0
    rw [← transport_symm_transport (R := R) β ((hP v).1 hv), h0, map_zero]
  · -- enhanced states
    intro S hS
    rcases subsingleton_or_nontrivial R with hR | hR
    · refine ⟨(EnhancedState.equivSigma D').symm
        ⟨fun k' => S.state (if S.state c = true then Equiv.swap a b (e.symm k') else e.symm k'),
          fun _ => false⟩, Subsingleton.elim _ _, fun k => ?_⟩
      show S.state (if S.state c = true then Equiv.swap a b (e.symm (e k)) else e.symm (e k)) = _
      rw [Equiv.symm_apply_apply]
    · have hS' : RestState b a c false S.state :=
        (hP _).1 hS S (by rw [Pi.single_eq_same]; exact one_ne_zero)
      exact ⟨(β ⟨S, hS'⟩).1, transport_single β ⟨S, hS'⟩, fun k => hβs ⟨S, hS'⟩ k⟩
  · -- the bigrading
    intro i j v hv S' hS'
    obtain ⟨w, rfl, hw⟩ := exists_of_transport_ne_zero β hS'
    obtain ⟨h1, h2⟩ := hv.2 w.1 hw
    exact ⟨(hβd w).1.trans h1, (hβd w).2.trans h2⟩

end Transport

end KhovanovR3
