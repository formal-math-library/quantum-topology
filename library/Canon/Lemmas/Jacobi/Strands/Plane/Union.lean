/-
The end value of two pieces is the product at their crossing.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.UnionClass
import Canon.Lemmas.Jacobi.Strands.Plane.UnionSystem
import Canon.Lemmas.Jacobi.Strands.Sweep.Instance

/-!
# The end value of two pieces

Along the line of two pieces only their relative height moves, so the parameters stay at the
crossing of the two lines of the pieces, and the jumps telescope to the difference of the weights
with either piece above.  The end value of the pair is therefore the commutator of the values times
the integral of the densities of the crossing.

## Main results

* `Jacobi.Strands.endDensity_pair`: for given slopes.
* `Jacobi.Strands.pairEndValue_eq`
* `Jacobi.Strands.integral_crossIntegrand_swap`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {n : ℕ} (p v w : Feet n) (P Q : Piece n)

/-- The tails of a pair of pieces. -/
abbrev pairTails : Finset (HalfEdge (Fin (P.t + Q.t)) (Fin ((P.s + 1) + (Q.s + 1)))) :=
  unionTails P.graph.edgeTails Q.graph.edgeTails

/-- The line system of a pair of pieces. -/
abbrev pairSystem : LineSystem (HalfEdge (Fin (P.t + Q.t)) (Fin ((P.s + 1) + (Q.s + 1)))) :=
  unionSystem p v w P.col Q.col P.graph Q.graph P.graph.edgeTails Q.graph.edgeTails

/-- The height of the second piece over the first. -/
abbrev pairGap : PlaneCoord (P.t + Q.t) ((P.s + 1) + (Q.s + 1)) →ᵃ[ℝ] ℝ :=
  unionGap p v w P.col Q.col P.graph Q.graph P.graph.edgeTails Q.graph.edgeTails

theorem isEdgeDirection_pairTails : (pairDiagram P Q).IsEdgeDirection (pairTails P Q) :=
  isEdgeDirection_unionTails P.graph Q.graph (Invariance.isEdgeDirection_edgeTails _)
    (Invariance.isEdgeDirection_edgeTails _)

theorem legPair_cases (q : LegPair (pairCol P Q)) :
    (∃ z, q = LegPair.inLeft P Q z) ∨ (∃ z, q = LegPair.inRight P Q z) ∨ IsAcross P Q q ∨
      ∃ q', IsAcross P Q q' ∧ q.1 = q'.1.swap := by
  obtain ⟨⟨a, b⟩, hne, hcol⟩ := q
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      exact Or.inl ⟨⟨(a, b), fun e => hne (congrArg (Fin.castAdd _) e),
        by simpa [pairCol] using hcol⟩, rfl⟩
    | right b => exact Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩))
  | right a =>
    induction b using Fin.addCases with
    | left b => exact Or.inr (Or.inr (Or.inr ⟨⟨(_, _), hne.symm, hcol.symm⟩, ⟨b, a, rfl⟩, rfl⟩))
    | right b =>
      exact Or.inr (Or.inl ⟨⟨(a, b), fun e => hne (congrArg (Fin.natAdd _) e),
        by simpa [pairCol] using hcol⟩, rfl⟩)

theorem planeConstraint_pair_left (c : Constraint P.t P.col) :
    planeConstraint p v w (pairCol P Q) (pairDiagram P Q)
        (Sum.map (fun h => unionHalfEdge (Sum.inl h)) (LegPair.inLeft P Q) c) =
      (planeConstraint p v w P.col P.graph c).comp leftPart := by
  rcases c with h | q
  · exact planeDiff_union_inl p v w P.col Q.col P.graph Q.graph h 2
  · ext x
    simp [planeConstraint, LegPair.inLeft, leftPart, selectCoord_apply, unionHalfEdge]

theorem planeConstraint_pair_right (c : Constraint Q.t Q.col) :
    planeConstraint p v w (pairCol P Q) (pairDiagram P Q)
        (Sum.map (fun h => unionHalfEdge (Sum.inr h)) (LegPair.inRight P Q) c) =
      (planeConstraint p v w Q.col Q.graph c).comp rightPart := by
  rcases c with h | q
  · exact planeDiff_union_inr p v w P.col Q.col P.graph Q.graph h 2
  · ext x
    simp [planeConstraint, LegPair.inRight, rightPart, selectCoord_apply, unionHalfEdge]

theorem planeConstraint_pair_swap {q q' : LegPair (pairCol P Q)} (h : q'.1 = q.1.swap) :
    planeConstraint p v w (pairCol P Q) (pairDiagram P Q) (Sum.inr q') =
      -planeConstraint p v w (pairCol P Q) (pairDiagram P Q) (Sum.inr q) := by
  simp [planeConstraint, h]

/-- A point of the line of a pair without gap gives points of the lines of the pieces. -/
theorem onLine_parts {u₁ : Coord P.t (P.s + 1)} {u₂ : Coord Q.t (Q.s + 1)}
    {x : PlaneCoord (P.t + Q.t) ((P.s + 1) + (Q.s + 1))}
    (hx : (pairSystem p v w P Q).OnLine (unionSlopes u₁ u₂) x) (hgap : pairGap p v w P Q x = 0) :
    (pieceSystem p v w P).OnLine u₁ (leftPart x) ∧
      (pieceSystem p v w Q).OnLine u₂ (rightPart x) := by
  have hn := hx.2
  rw [norm_union_apply p v w P.col Q.col P.graph Q.graph P.graph.edgeTails Q.graph.edgeTails
    P.s.succ_pos Q.s.succ_pos] at hn
  simp only [pairGap, unionGap, AffineMap.coe_sub, Pi.sub_apply, AffineMap.coe_comp,
    Function.comp_apply, sub_eq_zero] at hgap
  rw [hgap] at hn
  have h0 : (leftSystem p v w P.col P.graph P.graph.edgeTails).norm (leftPart x) = 0 := by
    rw [← add_mul] at hn
    refine (mul_eq_zero.1 hn).resolve_left ?_
    rw [← add_div, div_self (by positivity)]
    exact one_ne_zero
  refine ⟨⟨fun h => ?_, h0⟩, ⟨fun h => ?_, hgap.trans h0⟩⟩
  · have := hx.1 (unionHalfEdge (Sum.inl h))
    obtain ⟨e, e'⟩ := num_den_union_inl p v w P.col Q.col P.graph Q.graph P.graph.edgeTails
      Q.graph.edgeTails h
    simp only [pairSystem, e, e', AffineMap.coe_comp, Function.comp_apply] at this
    simpa [unionSlopes] using this
  · have := hx.1 (unionHalfEdge (Sum.inr h))
    obtain ⟨e, e'⟩ := num_den_union_inr p v w P.col Q.col P.graph Q.graph P.graph.edgeTails
      Q.graph.edgeTails h
    simp only [pairSystem, e, e', AffineMap.coe_comp, Function.comp_apply] at this
    simpa [unionSlopes] using this

variable (u₁ : Coord P.t (P.s + 1)) (u₂ : Coord Q.t (Q.s + 1))

/-- The rate of the gap of a pair. -/
abbrev gapRate : ℝ := ((pairSystem p v w P Q).borderedMatrix (pairGap p v w P Q)
  (unionSlopes u₁ u₂)).det

/-- The configuration of a pair without gap. -/
abbrev pairPoint : PlaneCoord (P.t + Q.t) ((P.s + 1) + (Q.s + 1)) :=
  (pairSystem p v w P Q).crossing (pairGap p v w P Q) (unionSlopes u₁ u₂)

/-- The weight of a piece at a configuration. -/
abbrev pieceWeight (y : PlaneCoord P.t (P.s + 1)) : ℝ :=
  orientedWeight P.col P.graph.edgeTails (indexOrder P.col) fun c =>
    SignType.sign (planeConstraint p v w P.col P.graph c y)

theorem direction_pair : (pairSystem p v w P Q).direction (unionSlopes u₁ u₂) =
    gapRate p v w P Q u₁ u₂ • unionShift :=
  direction_union p v w P.col Q.col P.graph Q.graph P.graph.edgeTails Q.graph.edgeTails
    P.s.succ_pos Q.s.succ_pos _

theorem linear_planeConstraint_upShift (c : Constraint P.t P.col) :
    (planeConstraint p v w P.col P.graph c).linear (upShift P.t (P.s + 1)) = 0 := by
  rcases c with h | q
  · exact linear_planeDiff_upShift _ _ _ _ _ _ _
  · simp [planeConstraint, planeCoordinate, upShift]

theorem constraintRate_pair_left (c : Constraint P.t P.col) :
    constraintRate p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q) (unionSlopes u₁ u₂)
      (Sum.map (fun h => unionHalfEdge (Sum.inl h)) (LegPair.inLeft P Q) c) = 0 := by
  rw [constraintRate, planeConstraint_pair_left]
  change ((planeConstraint p v w P.col P.graph c).linear.comp leftPart.linear)
    ((pairSystem p v w P Q).direction (unionSlopes u₁ u₂)) = 0
  rw [direction_pair, map_smul, LinearMap.comp_apply, linear_leftPart_unionShift, map_smul,
    linear_planeConstraint_upShift, smul_zero, smul_zero]

theorem constraintRate_pair_right (c : Constraint Q.t Q.col) :
    constraintRate p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q) (unionSlopes u₁ u₂)
      (Sum.map (fun h => unionHalfEdge (Sum.inr h)) (LegPair.inRight P Q) c) = 0 := by
  rw [constraintRate, planeConstraint_pair_right]
  change ((planeConstraint p v w Q.col Q.graph c).linear.comp rightPart.linear)
    ((pairSystem p v w P Q).direction (unionSlopes u₁ u₂)) = 0
  rw [direction_pair, map_smul, LinearMap.comp_apply, linear_rightPart_unionShift, map_smul,
    linear_planeConstraint_upShift, smul_zero, smul_zero]

theorem constraintRate_pair_across {q : LegPair (pairCol P Q)} (hq : IsAcross P Q q) :
    constraintRate p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q) (unionSlopes u₁ u₂)
      (Sum.inr q) = gapRate p v w P Q u₁ u₂ := by
  obtain ⟨a, b, e⟩ := hq
  change (planeConstraint p v w (pairCol P Q) (pairDiagram P Q) (Sum.inr q)).linear
    ((pairSystem p v w P Q).direction (unionSlopes u₁ u₂)) = _
  rw [direction_pair, map_smul]
  have h : (planeConstraint p v w (pairCol P Q) (pairDiagram P Q) (Sum.inr q)).linear
      unionShift = 1 := by
    simp [planeConstraint, planeCoordinate, e, linear_leg_unionShift_left,
      linear_leg_unionShift_right]
    field_simp
    ring
  rw [h, smul_eq_mul, mul_one]

variable (φ : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)

/-- **The weight at either end of the line of a pair.** -/
theorem orientedWeight_farSigns_pair (hl : gapRate p v w P Q u₁ u₂ ≠ 0) {sg : SignType}
    (hsg : sg = 1 ∨ sg = -1) :
    orientedWeight (pairCol P Q) (pairTails P Q) (pairWeight P Q φ)
        (farSigns (fun c => planeConstraint p v w (pairCol P Q) (pairDiagram P Q) c
            (pairPoint p v w P Q u₁ u₂))
          (constraintRate p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q)
            (unionSlopes u₁ u₂)) sg) =
      pieceWeight p v w P (leftPart (pairPoint p v w P Q u₁ u₂)) *
        pieceWeight p v w Q (rightPart (pairPoint p v w P Q u₁ u₂)) *
        ((P.namingCount : ℝ) * Q.namingCount *
          φ (if sg * SignType.sign (gapRate p v w P Q u₁ u₂) = 1 then P.value * Q.value
            else Q.value * P.value)) := by
  set x := pairPoint p v w P Q u₁ u₂
  set σ := farSigns (fun c => planeConstraint p v w (pairCol P Q) (pairDiagram P Q) c x)
    (constraintRate p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q) (unionSlopes u₁ u₂)) sg
    with hσ
  set σ₁ := fun c => SignType.sign (planeConstraint p v w P.col P.graph c (leftPart x)) with hσ₁
  set σ₂ := fun c => SignType.sign (planeConstraint p v w Q.col Q.graph c (rightPart x)) with hσ₂
  set ε := sg * SignType.sign (gapRate p v w P Q u₁ u₂) with hε
  have hL : ∀ c, σ (Sum.map (fun h => unionHalfEdge (Sum.inl h)) (LegPair.inLeft P Q) c) =
      σ₁ c := fun c => by
    rw [hσ, farSigns, if_pos (constraintRate_pair_left p v w P Q u₁ u₂ c),
      planeConstraint_pair_left]
    rfl
  have hR : ∀ c, σ (Sum.map (fun h => unionHalfEdge (Sum.inr h)) (LegPair.inRight P Q) c) =
      σ₂ c := fun c => by
    rw [hσ, farSigns, if_pos (constraintRate_pair_right p v w P Q u₁ u₂ c),
      planeConstraint_pair_right]
    rfl
  have hA : ∀ q, IsAcross P Q q → σ (Sum.inr q) = ε := fun q hq => by
    rw [hσ, farSigns, constraintRate_pair_across p v w P Q u₁ u₂ hq, if_neg hl]
  have hanti : ∀ q q' : LegPair (pairCol P Q), q'.1 = q.1.swap →
      σ (Sum.inr q') = -σ (Sum.inr q) := fun q q' h => by
    simp only [hσ, farSigns, constraintRate, planeConstraint_pair_swap p v w P Q h,
      AffineMap.neg_linear, LinearMap.neg_apply, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero,
      Left.sign_neg]
    by_cases hb : (planeConstraint p v w (pairCol P Q) (pairDiagram P Q) (Sum.inr q)).linear
        ((planeSystem p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q)).direction
          (unionSlopes u₁ u₂)) = 0
    · simp only [hb, if_true]
    · simp only [hb, if_false, mul_neg]
  have hε0 : ε ≠ 0 := by
    rcases lt_or_gt_of_ne hl with h | h <;> rcases hsg with rfl | rfl <;>
      simp [hε, sign_neg, sign_pos, h]
  have hz : (∃ c, σ c = 0) ↔ (∃ c, σ₁ c = 0) ∨ ∃ c, σ₂ c = 0 := by
    refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩
    · rcases c with h | q
      · obtain ⟨h | h, rfl⟩ := unionHalfEdge.surjective h
        · exact Or.inl ⟨Sum.inl h, (hL (Sum.inl h)).symm.trans hc⟩
        · exact Or.inr ⟨Sum.inl h, (hR (Sum.inl h)).symm.trans hc⟩
      · rcases legPair_cases P Q q with ⟨z, rfl⟩ | ⟨z, rfl⟩ | hq | ⟨q', hq', e⟩
        · exact Or.inl ⟨Sum.inr z, (hL (Sum.inr z)).symm.trans hc⟩
        · exact Or.inr ⟨Sum.inr z, (hR (Sum.inr z)).symm.trans hc⟩
        · exact absurd ((hA q hq).symm.trans hc) hε0
        · rw [hanti q' q e, hA q' hq', SignType.neg_eq_zero_iff] at hc
          exact absurd hc hε0
    · rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨_, (hL c).trans hc⟩
      · exact ⟨_, (hR c).trans hc⟩
  have hw : ∀ {t s : ℕ} (col : Fin s → Fin n) (T : Finset (HalfEdge (Fin t) (Fin s))) Φ τ,
      (∃ c, τ c = 0) → orientedWeight col T Φ τ = 0 := fun col T Φ τ h => if_pos h
  by_cases h₁ : ∃ c, σ₁ c = 0
  · rw [hw _ _ _ σ (hz.2 (Or.inl h₁)), pieceWeight, hw _ _ _ σ₁ h₁, zero_mul, zero_mul]
  by_cases h₂ : ∃ c, σ₂ c = 0
  · rw [hw _ _ _ σ (hz.2 (Or.inr h₂)), pieceWeight, pieceWeight, hw _ _ _ σ₂ h₂, mul_zero,
      zero_mul]
  simp only [pieceWeight, orientedWeight]
  rw [if_neg (fun h => (hz.1 h).elim h₁ h₂), if_neg h₁, if_neg h₂]
  have hprod : ∏ h ∈ pairTails P Q, (σ (Sum.inl h) : ℝ) =
      (∏ h ∈ P.graph.edgeTails, (σ₁ (Sum.inl h) : ℝ)) *
        ∏ h ∈ Q.graph.edgeTails, (σ₂ (Sum.inl h) : ℝ) := by
    rw [pairTails, unionTails, Finset.prod_map, Finset.prod_disjSum]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun h _ => congrArg _ (hL (Sum.inl h)))
      (Finset.prod_congr rfl fun h _ => congrArg _ (hR (Sum.inl h)))
  rw [hprod]
  have e₁ : indexOrder P.col (fun z => σ (Sum.inr (LegPair.inLeft P Q z))) =
      indexOrder P.col fun q => σ₁ (Sum.inr q) :=
    congrArg _ (funext fun z => hL (Sum.inr z))
  have e₂ : indexOrder Q.col (fun z => σ (Sum.inr (LegPair.inRight P Q z))) =
      indexOrder Q.col fun q => σ₂ (Sum.inr q) :=
    congrArg _ (funext fun z => hR (Sum.inr z))
  by_cases i₁ : indexOrder P.col (fun q => σ₁ (Sum.inr q)) = 1
  swap
  · have h0 : indexOrder P.col (fun q => σ₁ (Sum.inr q)) = 0 := by
      by_contra h
      exact i₁ (indexOrder_ne_zero_iff.1 h)
    rw [pairWeight, e₁, h0]
    simp
  by_cases i₂ : indexOrder Q.col (fun q => σ₂ (Sum.inr q)) = 1
  swap
  · have h0 : indexOrder Q.col (fun q => σ₂ (Sum.inr q)) = 0 := by
      by_contra h
      exact i₂ (indexOrder_ne_zero_iff.1 h)
    rw [pairWeight, e₂, h0]
    simp
  rw [i₁, i₂, mul_one, mul_one]
  congr 1
  by_cases h1 : ε = 1
  · rw [if_pos h1]
    exact pairWeight_of_above (σ := fun q => σ (Sum.inr q)) (e₁.trans i₁) (e₂.trans i₂) hanti φ
      fun q hq => (hA q hq).trans h1
  · rw [if_neg h1]
    exact pairWeight_of_below (σ := fun q => σ (Sum.inr q)) (e₁.trans i₁) (e₂.trans i₂) hanti φ
      fun q hq => (hA q hq).trans (by revert h1 hε0; generalize ε = e; revert e; decide)

variable (ψ' : (Fin 2 → ℝ) → ℝ)

theorem slopeProduct_pair :
    slopeProduct (pairDiagram P Q) (pairTails P Q) (unionSlopes u₁ u₂) =
      slopeProduct P.graph P.graph.edgeTails u₁ * slopeProduct Q.graph Q.graph.edgeTails u₂ := by
  rw [slopeProduct, pairTails, unionTails, Finset.prod_map, Finset.prod_disjSum]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun h _ => ?_)
    (Finset.prod_congr rfl fun h _ => ?_)
  · rw [Equiv.coe_toEmbedding, show (pairDiagram P Q).pair (unionHalfEdge (Sum.inl h)) = _ from
      unionDiagram_pair_inl P.graph Q.graph h]
    simp [unionSlopes]
  · rw [Equiv.coe_toEmbedding, show (pairDiagram P Q).pair (unionHalfEdge (Sum.inr h)) = _ from
      unionDiagram_pair_inr P.graph Q.graph h]
    simp [unionSlopes]

/-- **The end density of a pair**: the commutator at the point without gap. -/
theorem endDensity_pair :
    endDensity p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q) (pairWeight P Q φ)
        (fun x => ψ' (planeParameter x)) (unionSlopes u₁ u₂) =
      (P.namingCount : ℝ) * Q.namingCount * φ (P.value * Q.value - Q.value * P.value) *
        (Real.sign (gapRate p v w P Q u₁ u₂) *
          (slopeProduct P.graph P.graph.edgeTails u₁ *
              pieceWeight p v w P (leftPart (pairPoint p v w P Q u₁ u₂))) *
            (slopeProduct Q.graph Q.graph.edgeTails u₂ *
              pieceWeight p v w Q (rightPart (pairPoint p v w P Q u₁ u₂))) *
          ψ' (planeParameter (pairPoint p v w P Q u₁ u₂))) := by
  set L := pairSystem p v w P Q with hLdef
  set x := pairPoint p v w P Q u₁ u₂ with hxdef
  set u := unionSlopes u₁ u₂ with hu
  set a := fun c => planeConstraint p v w (pairCol P Q) (pairDiagram P Q) c x with ha
  set b := constraintRate p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q) u with hb
  set F := orientedWeight (pairCol P Q) (pairTails P Q) (pairWeight P Q φ) with hF
  rcases eq_or_ne (gapRate p v w P Q u₁ u₂) 0 with hl | hl
  · have h0 : ∀ c, b c = 0 := fun c => by
      change (planeConstraint p v w (pairCol P Q) (pairDiagram P Q) c).linear (L.direction u) = 0
      rw [hLdef, hu, direction_pair, hl, zero_smul, map_zero]
    simp [endDensity, endTerm, ← hb, h0, hl]
  have hterm : ∀ c, endTerm p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q)
      (pairWeight P Q φ) (fun x => ψ' (planeParameter x)) c u =
      (if b c ≠ 0 then
        (tightCount (atTime a b (-a c / b c)) b : ℝ)⁻¹ • jump F (atTime a b (-a c / b c)) b
        else 0) * ψ' (planeParameter x) := fun c => by
    rw [endTerm]
    by_cases hc : b c = 0
    · rw [if_pos hc, if_neg (not_not.2 hc), zero_mul]
    rw [if_neg hc, if_pos hc]
    set γ := planeConstraint p v w (pairCol P Q) (pairDiagram P Q) c
    have hdet : (L.borderedMatrix γ u).det ≠ 0 := by rwa [← L.linear_direction]
    obtain ⟨hon, hzero⟩ := LineSystem.onLine_crossing hdet
    set y := L.crossing γ u
    have hy := LineSystem.eq_crossing_add (c := pairGap p v w P Q) hl hon
    set μ := pairGap p v w P Q y / gapRate p v w P Q u₁ u₂
    have hμ : μ = -a c / b c := by
      rw [eq_div_iff hc]
      have : γ (x + μ • L.direction u) = 0 := (congrArg γ hy).symm.trans hzero
      rw [SlopeSystem.affine_add_smul] at this
      change a c + μ * b c = 0 at this
      linarith
    have hv : crossingValue p v w (pairCol P Q) (pairDiagram P Q) (pairTails P Q) c u =
        atTime a b (-a c / b c) := by
      funext c'
      rw [← hμ]
      change planeConstraint p v w (pairCol P Q) (pairDiagram P Q) c' y = _
      rw [hy, SlopeSystem.affine_add_smul]
      rfl
    have hparam : planeParameter y = planeParameter x := by
      rw [hy]
      funext k
      simp [planeParameter, direction_pair, unionShift, x]
    rw [hv, ← hparam, smul_eq_mul]
    rfl
  rw [endDensity, slopeProduct_pair]
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_mul, ← Finset.sum_filter,
    sum_jump_eq F a b, hF, ha, hb, hu,
    orientedWeight_farSigns_pair p v w P Q u₁ u₂ φ hl (Or.inl rfl),
    orientedWeight_farSigns_pair p v w P Q u₁ u₂ φ hl (Or.inr rfl), map_sub]
  rcases lt_or_gt_of_ne hl with h | h
  · rw [sign_neg h, Real.sign_of_neg h, if_neg (by decide), if_pos (by decide)]
    ring
  · rw [sign_pos h, Real.sign_of_pos h, if_pos (by decide), if_neg (by decide)]
    ring

/-- A rigid piece whose line moves has no weight on it. -/
theorem pieceWeight_eq_zero_of_isRigid {S : Finset (Fin P.t ⊕ Fin (P.s + 1))}
    (hS : IsRigid P.col P.graph S) (hd : (pieceSystem p v w P).direction u₁ ≠ 0)
    {y : PlaneCoord P.t (P.s + 1)} (hy : (pieceSystem p v w P).OnLine u₁ y) :
    pieceWeight p v w P y = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hd
  obtain ⟨h₀, hh₀⟩ := hS.2.1
  have hdet : ((pieceSystem p v w P).borderedMatrix (planeCoordinate k) u₁).det ≠ 0 := by
    rw [← LineSystem.linear_direction]
    simpa [planeCoordinate] using hk
  refine if_pos ⟨Sum.inl h₀, sign_eq_zero_iff.2 ?_⟩
  exact planeDiff_eq_zero_of_isRigid p v w P.col P.graph hS hh₀ hdet hy

/-- A line on one level has no direction or the piece is rigid, for almost all slopes. -/
theorem ae_direction_or_isRigid (hgen : ∀ a b, v a = v b → w a = w b) :
    ∀ᵐ u : Coord P.t (P.s + 1), pieceRate p v w P u = 0 →
      (pieceSystem p v w P).direction u = 0 ∨ ∃ S, IsRigid P.col P.graph S := by
  by_cases hR : ∀ S', ¬IsRigid P.col P.graph S'
  · filter_upwards [ae_direction_eq_zero p v w P.col P.graph
      (Invariance.isEdgeDirection_edgeTails P.graph) hgen (linked_piece P) hR] with u hu hr
    exact Or.inl (hu hr)
  · push Not at hR
    exact ae_of_all _ fun u _ => Or.inr hR

section Field

variable {D : ℕ} (i k : BoundedPiece n D) (ψ : ℝ × ℝ → ℝ)

/-- The integrand of the crossing of two pieces. -/
abbrev crossIntegrand (u : Coord i.1.t (i.1.s + 1)) (u' : Coord k.1.t (k.1.s + 1)) : ℝ :=
  Real.sign (((planeField p v w D).line i u).2 - ((planeField p v w D).line k u').2) *
    ((planeField p v w D).density i
        ((planeField p v w D).crossTime ((planeField p v w D).line i u) k u') u *
      (planeField p v w D).density k
        ((planeField p v w D).crossTime ((planeField p v w D).line i u) k u') u') *
    ψ ((planeField p v w D).point i
      ((planeField p v w D).crossTime ((planeField p v w D).line i u) k u') u)

/-- The end density of a pair is the commutator times the integrand of the crossing. -/
theorem endDensity_pair_eq (u : Coord i.1.t (i.1.s + 1)) (u' : Coord k.1.t (k.1.s + 1))
    (hi : pieceRate p v w i.1 u = 0 →
      (pieceSystem p v w i.1).direction u = 0 ∨ ∃ S, IsRigid i.1.col i.1.graph S)
    (hk : pieceRate p v w k.1 u' = 0 →
      (pieceSystem p v w k.1).direction u' = 0 ∨ ∃ S, IsRigid k.1.col k.1.graph S) :
    endDensity p v w (pairCol i.1 k.1) (pairDiagram i.1 k.1) (pairTails i.1 k.1)
        (pairWeight i.1 k.1 φ) (fun x => ψ (x (Sum.inr 0), x (Sum.inr 1))) (unionSlopes u u') =
      (i.1.namingCount : ℝ) * k.1.namingCount *
        φ (i.1.value * k.1.value - k.1.value * i.1.value) * crossIntegrand p v w i k ψ u u' := by
  refine (endDensity_pair p v w i.1 k.1 u u' φ fun q => ψ (q 0, q 1)).trans ?_
  congr 1
  set lam := gapRate p v w i.1 k.1 u u' with hlam
  set x := pairPoint p v w i.1 k.1 u u' with hx
  set dP := (pieceSystem p v w i.1).direction u with hdP
  set dQ := (pieceSystem p v w k.1).direction u' with hdQ
  have hdens : ∀ (R : BoundedPiece n D) (τ : ℝ) (z : Coord R.1.t (R.1.s + 1)),
      (planeField p v w D).density R τ z = -(slopeProduct R.1.graph R.1.graph.edgeTails z *
        Real.sign (pieceRate p v w R.1 z) *
          pieceWeight p v w R.1 ((pieceSystem p v w R.1).crossing (levelMap τ) z)) :=
    fun R τ z => by
      change crossDensity p v w R.1.col R.1.graph R.1.graph.edgeTails _ (levelMap τ) z = _
      rw [crossDensity, ← levelRate_eq_det]
  have hline : lam ≠ 0 → (pieceSystem p v w i.1).OnLine u (leftPart x) ∧
      (pieceSystem p v w k.1).OnLine u' (rightPart x) := fun hl => by
    obtain ⟨h1, h2⟩ := LineSystem.onLine_crossing (show _ ≠ 0 from hl)
    exact onLine_parts p v w i.1 k.1 h1 h2
  -- where a piece is rigid and moves on one level both sides vanish
  by_cases hP : pieceRate p v w i.1 u = 0 ∧ dP ≠ 0
  · obtain ⟨S, hS⟩ := (hi hP.1).resolve_left hP.2
    rcases eq_or_ne lam 0 with hl | hl
    · simp [crossIntegrand, hdens, hl, show pieceRate p v w i.1 u = 0 from hP.1]
    · rw [pieceWeight_eq_zero_of_isRigid p v w i.1 u hS hP.2 (hline hl).1]
      simp [crossIntegrand, hdens, show pieceRate p v w i.1 u = 0 from hP.1]
  by_cases hQ : pieceRate p v w k.1 u' = 0 ∧ dQ ≠ 0
  · obtain ⟨S, hS⟩ := (hk hQ.1).resolve_left hQ.2
    rcases eq_or_ne lam 0 with hl | hl
    · simp [crossIntegrand, hdens, hl, show pieceRate p v w k.1 u' = 0 from hQ.1]
    · rw [pieceWeight_eq_zero_of_isRigid p v w k.1 u' hS hQ.2 (hline hl).2]
      simp [crossIntegrand, hdens, show pieceRate p v w k.1 u' = 0 from hQ.1]
  push Not at hP hQ
  have hlam' : lam = dP (Sum.inr 0) * dQ (Sum.inr 1) - dP (Sum.inr 1) * dQ (Sum.inr 0) :=
    det_unionGap p v w i.1.col k.1.col i.1.graph k.1.graph i.1.graph.edgeTails
      k.1.graph.edgeTails u u'
      i.1.s.succ_pos k.1.s.succ_pos (by
        by_cases h : pieceRate p v w i.1 u = 0
        · exact Or.inr (hP h)
        · exact Or.inl h)
  rcases eq_or_ne (pieceRate p v w i.1 u) 0 with hrP | hrP
  · simp [crossIntegrand, hdens, hlam', hP hrP, show pieceRate p v w i.1 u = 0 from hrP]
  rcases eq_or_ne (pieceRate p v w k.1 u') 0 with hrQ | hrQ
  · simp [crossIntegrand, hdens, hlam', hQ hrQ, show pieceRate p v w k.1 u' = 0 from hrQ]
  set bP := ((planeField p v w D).line i u).2 with hbP
  set bQ := ((planeField p v w D).line k u').2 with hbQ
  have hslope : lam = pieceRate p v w i.1 u * pieceRate p v w k.1 u' * (bP - bQ) := by
    rw [hlam', show bP = dP (Sum.inr 0) / pieceRate p v w i.1 u from rfl,
      show bQ = dQ (Sum.inr 0) / pieceRate p v w k.1 u' from rfl,
      show dP (Sum.inr 1) = pieceRate p v w i.1 u from rfl,
      show dQ (Sum.inr 1) = pieceRate p v w k.1 u' from rfl]
    field_simp
  rcases eq_or_ne bP bQ with hb | hb
  · simp [crossIntegrand, hslope, ← hbP, ← hbQ, hb]
  have hl : lam ≠ 0 := hslope ▸ mul_ne_zero (mul_ne_zero hrP hrQ) (sub_ne_zero.2 hb)
  obtain ⟨hxP, hxQ⟩ := hline hl
  set β := x (Sum.inr 1) with hβ
  have eP : leftPart x = (pieceSystem p v w i.1).crossing (levelMap β) u :=
    LineSystem.eq_crossing (det_levelMap_ne_zero hrP β) hxP (by
      simp [levelMap_apply, leftPart, selectCoord_apply, hβ])
  have eQ : rightPart x = (pieceSystem p v w k.1).crossing (levelMap β) u' :=
    LineSystem.eq_crossing (det_levelMap_ne_zero hrQ β) hxQ (by
      simp [levelMap_apply, rightPart, selectCoord_apply, hβ])
  have aP : (planeField p v w D).param i β u = x (Sum.inr 0) := by
    rw [param_planeField]
    exact (congrFun eP (Sum.inr 0)).symm
  have aQ : (planeField p v w D).param k β u' = x (Sum.inr 0) := by
    rw [param_planeField]
    exact (congrFun eQ (Sum.inr 0)).symm
  have hcross : (planeField p v w D).crossTime ((planeField p v w D).line i u) k u' = β := by
    rw [Sweep.Field.crossTime, ← hbP, ← hbQ, div_eq_iff (sub_ne_zero.2 (Ne.symm hb))]
    have := aP.trans aQ.symm
    simp only [Sweep.Field.param, Sweep.lineAt, ← hbP, ← hbQ] at this
    linarith
  rw [crossIntegrand, hcross, hdens, hdens, ← eP, ← eQ]
  simp only [Sweep.Field.point, aP, ← hbP, ← hbQ, planeParameter]
  have hsign : ∀ a b : ℝ, Real.sign (a * b) = Real.sign a * Real.sign b := fun a b => by
    rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
        mul_neg_of_pos_of_neg, *]
  rw [hslope, hsign, hsign]
  ring

theorem pairEndValue_eq (hgen : ∀ a b, v a = v b → w a = w b) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ q, |ψ q| ≤ C) :
    pairEndValue i.1 k.1 φ p v w (fun q => ψ (q 0, q 1)) =
      φ (i.1.value * k.1.value - k.1.value * i.1.value) *
        ∫ u, ∫ u', crossIntegrand p v w i k ψ u u' := by
  set G := endDensity p v w (pairCol i.1 k.1) (pairDiagram i.1 k.1) (pairTails i.1 k.1)
    (pairWeight i.1 k.1 φ) (fun x => ψ (x (Sum.inr 0), x (Sum.inr 1))) with hG
  have hψm : Measurable fun x : PlaneCoord (i.1.t + k.1.t) ((i.1.s + 1) + (k.1.s + 1)) =>
      ψ (x (Sum.inr 0), x (Sum.inr 1)) := by fun_prop
  have hint : Integrable G := integrable_endDensity p v w _ _ _ _
    (isEdgeDirection_pairTails i.1 k.1) hψm fun x => hC _
  set E := (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      (unionHalfEdge (t₁ := i.1.t) (s₁ := i.1.s + 1) (t₂ := k.1.t) (s₂ := k.1.s + 1))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : HalfEdge (Fin i.1.t) (Fin (i.1.s + 1)) ⊕
      HalfEdge (Fin k.1.t) (Fin (k.1.s + 1)) => ℝ) with hE
  have hEmp : MeasurePreserving E volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) unionHalfEdge).symm _).trans
      (volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ)
  have hEG : (fun u => G (unionSlopes (E u).1 (E u).2)) = G := by
    funext u
    congr 1
    funext h
    obtain ⟨h | h, rfl⟩ := unionHalfEdge.surjective h <;>
      simp only [unionSlopes, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> rfl
  set H := fun z : Coord i.1.t (i.1.s + 1) × Coord k.1.t (k.1.s + 1) => G (unionSlopes z.1 z.2)
  have hH : Integrable H := by
    rw [← hEmp.integrable_comp_emb E.measurableEmbedding]
    exact (show H ∘ E = G from hEG) ▸ hint
  have h1 : ∫ u, G u = ∫ z, H z := by
    rw [← hEmp.integral_comp' H]
    exact congrArg _ hEG.symm
  have hV : endValue p v w (pairCol i.1 k.1) (pairDiagram i.1 k.1) (pairDiagram i.1 k.1).edgeTails
      (pairWeight i.1 k.1 φ) (fun x => ψ (x (Sum.inr 0), x (Sum.inr 1))) = ∫ u, G u :=
    endValue_tails p v w _ _ _ _ (isEdgeDirection_pairTails i.1 k.1)
      (Invariance.isEdgeDirection_edgeTails _)
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])] at h1
  have h2 : ∫ u, ∫ u', H (u, u') = (i.1.namingCount : ℝ) * k.1.namingCount *
      φ (i.1.value * k.1.value - k.1.value * i.1.value) *
        ∫ u, ∫ u', crossIntegrand p v w i k ψ u u' := by
    simp only [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_direction_or_isRigid p v w i.1 hgen] with u hu
    refine integral_congr_ae ?_
    filter_upwards [ae_direction_or_isRigid p v w k.1 hgen] with u' hu'
    exact endDensity_pair_eq p v w φ i k ψ u u' hu hu'
  rw [pairEndValue]
  change _ * endValue p v w _ _ _ _ (fun x => ψ (x (Sum.inr 0), x (Sum.inr 1))) = _
  rw [hV, h1, h2, Nat.cast_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (namingCount_ne_zero i.1) (namingCount_ne_zero k.1)), one_mul]

omit φ in
/-- The integrand changes its sign when the two pieces are exchanged. -/
theorem crossIntegrand_swap (u : Coord i.1.t (i.1.s + 1)) (u' : Coord k.1.t (k.1.s + 1)) :
    crossIntegrand p v w k i ψ u' u = -crossIntegrand p v w i k ψ u u' := by
  set F := planeField p v w D
  rcases eq_or_ne (F.line i u).2 (F.line k u').2 with h | h
  · simp [crossIntegrand, F, h]
  have hneg : Real.sign ((F.line k u').2 - (F.line i u).2) =
      -Real.sign ((F.line i u).2 - (F.line k u').2) := by rw [← Real.sign_neg, neg_sub]
  have ht : F.crossTime (F.line k u') i u = F.crossTime (F.line i u) k u' := by
    rw [Sweep.Field.crossTime, Sweep.Field.crossTime, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hp : F.point k (F.crossTime (F.line i u) k u') u' =
      F.point i (F.crossTime (F.line i u) k u') u := by
    simp only [Sweep.Field.point, Sweep.Field.lineAt_crossTime F _ k u' h.symm]
    rfl
  simp only [crossIntegrand]
  rw [ht, hp, hneg]
  ring

omit φ in
/-- The integrand of a crossing is integrable. -/
theorem integrable_crossIntegrand (hψ : Measurable ψ) {C : ℝ} (hC : ∀ q, |ψ q| ≤ C) :
    Integrable (Function.uncurry (crossIntegrand p v w i k ψ)) (volume.prod volume) := by
  set F := planeField p v w D
  have hb : ∀ R : BoundedPiece n D, Integrable fun z : Coord R.1.t (R.1.s + 1) =>
      slopeProduct R.1.graph R.1.graph.edgeTails z * ∑ ρ, |indexOrder R.1.col ρ| := fun R =>
    (integrable_prod_hemisphereDensity R.1.graph.pair_pair
      (Invariance.isEdgeDirection_edgeTails R.1.graph)).mul_const _
  have hd : ∀ R : BoundedPiece n D, Measurable fun q : ℝ × Coord R.1.t (R.1.s + 1) =>
      F.density R q.1 q.2 := fun R => measurable_crossDensity_level R.1.col R.1.graph _ _
  have hi : Measurable fun z : Coord i.1.t (i.1.s + 1) × Coord k.1.t (k.1.s + 1) =>
      F.line i z.1 := (measurable_planeField_line i).comp measurable_fst
  have hk : Measurable fun z : Coord i.1.t (i.1.s + 1) × Coord k.1.t (k.1.s + 1) =>
      F.line k z.2 := (measurable_planeField_line k).comp measurable_snd
  have hS : Measurable Real.sign :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have ht : Measurable fun z : Coord i.1.t (i.1.s + 1) × Coord k.1.t (k.1.s + 1) =>
      F.crossTime (F.line i z.1) k z.2 := by
    unfold Sweep.Field.crossTime
    fun_prop
  have hp : Measurable fun z : Coord i.1.t (i.1.s + 1) × Coord k.1.t (k.1.s + 1) =>
      F.point i (F.crossTime (F.line i z.1) k z.2) z.1 := by
    unfold Sweep.Field.point Sweep.Field.param Sweep.lineAt
    fun_prop
  refine (((hb i).mul_prod (hb k)).mul_const C).mono' (Measurable.aestronglyMeasurable ?_)
    (ae_of_all _ fun z => ?_)
  · exact ((hS.comp ((measurable_snd.comp hi).sub (measurable_snd.comp hk))).mul
      (((hd i).comp (ht.prodMk measurable_fst)).mul
        ((hd k).comp (ht.prodMk measurable_snd)))).mul (hψ.comp hp)
  · simp only [Function.uncurry, crossIntegrand, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hC _) (abs_nonneg _) ?_
    · refine (mul_le_of_le_one_left (by positivity) ?_).trans
        (mul_le_mul (abs_crossDensity_le _ _ _ _ _ _) (abs_crossDensity_le _ _ _ _ _ _)
          (abs_nonneg _) ?_)
      · obtain h | h | h := Real.sign_apply_eq ((F.line i z.1).2 - (F.line k z.2).2) <;> simp [F, h]
      · exact mul_nonneg (slopeProduct_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · exact mul_nonneg (mul_nonneg (slopeProduct_nonneg _ _ _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (mul_nonneg (slopeProduct_nonneg _ _ _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))

omit φ in
/-- **The integral of a crossing is antisymmetric.** -/
theorem integral_crossIntegrand_swap (hψ : Measurable ψ) {C : ℝ} (hC : ∀ q, |ψ q| ≤ C) :
    ∫ u', ∫ u, crossIntegrand p v w k i ψ u' u = -∫ u, ∫ u', crossIntegrand p v w i k ψ u u' := by
  rw [integral_integral_swap (integrable_crossIntegrand p v w k i ψ hψ hC), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun u' => crossIntegrand_swap p v w i k ψ u u')

end Field

end Jacobi.Strands

end
