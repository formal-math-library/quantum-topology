/-
The end density split by the collapsed sets.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Classify

/-!
# The end density by blocks

The jumps at which a given set is the block form the density of this set.  They are one jump at
one point.  The integral of the end density is the sum over the possible shapes of blocks of the
integrals of their densities.

## Main definitions

* `Jacobi.Strands.blockSum`, `Jacobi.Strands.blockValue`

## Main results

* `Jacobi.Strands.blockSum_eq`
* `Jacobi.Strands.endValue_eq_sum_blockValue`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  {T : Finset (HalfEdge (Fin t) (Fin s))} (Φ : (LegPair col → SignType) → ℝ)
  (ψ : PlaneCoord t s → ℝ)

/-- The two ends of a constraint. -/
def constraintEnds : Constraint t col → (Fin t ⊕ Fin s) × (Fin t ⊕ Fin s) :=
  Sum.elim (fun h => (vertexOf h, vertexOf (D.pair h))) fun q => (Sum.inr q.1.1, Sum.inr q.1.2)

/-- The jump of the step function at a configuration against the test function. -/
def pointJump (T : Finset (HalfEdge (Fin t) (Fin s))) (x : PlaneCoord t s)
    (u : HalfEdge (Fin t) (Fin s) → ℝ) : ℝ :=
  jump (orientedWeight col T Φ) (fun c => planeConstraint p v w col D c x)
    (constraintRate p v w col D T u) * ψ x

/-- The jumps at which the set is the block. -/
def blockSum (T : Finset (HalfEdge (Fin t) (Fin s))) (S : Finset (Fin t ⊕ Fin s))
    (u : HalfEdge (Fin t) (Fin s) → ℝ) : ℝ :=
  ∑ c, if IsBlock p v w col S
      ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u) then
    endTerm p v w col D T Φ ψ c u else 0

/-- The integral of the density of a block. -/
def blockValue (T : Finset (HalfEdge (Fin t) (Fin s))) (S : Finset (Fin t ⊕ Fin s)) : ℝ :=
  ∫ u, slopeProduct D T u * blockSum p v w col D Φ ψ T S u

/-- A constraint that vanishes at a configuration of the line joins two vertices there. -/
theorem planePoint_constraintEnds (hT : D.IsEdgeDirection T)
    {u : HalfEdge (Fin t) (Fin s) → ℝ} {x : PlaneCoord t s}
    (hx : (planeSystem p v w col D T).OnLine u x) {c : Constraint t col}
    (hc : planeConstraint p v w col D c x = 0) (i : Fin 3) :
    planePoint p v w col (constraintEnds col D c).1 i x =
      planePoint p v w col (constraintEnds col D c).2 i x := by
  rcases c with h | q
  · have := planeDiff_eq_zero p v w col D hT hx hc i
    simp only [planeDiff, AffineMap.coe_sub, Pi.sub_apply, sub_eq_zero] at this
    exact this.symm
  · have hz : x (Sum.inl (Sum.inr q.1.2)) = x (Sum.inl (Sum.inr q.1.1)) := by
      simpa [planeConstraint, sub_eq_zero] using hc
    fin_cases i
    · simp [constraintEnds, planePoint, footMap, q.2.2]
    · simp [constraintEnds, planePoint, footMap, q.2.2]
    · exact hz.symm

/-- At a block a constraint vanishes exactly if it joins two of its vertices or is a small loop. -/
theorem planeConstraint_eq_zero_iff (hT : D.IsEdgeDirection T)
    {u : HalfEdge (Fin t) (Fin s) → ℝ} {x : PlaneCoord t s}
    (hx : (planeSystem p v w col D T).OnLine u x) {S : Finset (Fin t ⊕ Fin s)}
    (hS : IsBlock p v w col S x) (c : Constraint t col) :
    planeConstraint p v w col D c x = 0 ↔ (constraintEnds col D c).1 = (constraintEnds col D c).2 ∨
      (constraintEnds col D c).1 ∈ S ∧ (constraintEnds col D c).2 ∈ S := by
  refine ⟨fun h => (hS _ _).1 (planePoint_constraintEnds p v w col D hT hx h), fun h => ?_⟩
  have e := ((hS _ _).2 h) 2
  rcases c with h | q
  · exact sub_eq_zero.2 e.symm
  · exact sub_eq_zero.2 e.symm

/-- Two constraints that vanish at one configuration of the line cross at the same one. -/
theorem crossing_eq_of_zero {u : HalfEdge (Fin t) (Fin s) → ℝ} {x : PlaneCoord t s}
    (hx : (planeSystem p v w col D T).OnLine u x) {c : Constraint t col}
    (hc : planeConstraint p v w col D c x = 0) (hr : constraintRate p v w col D T u c ≠ 0) :
    (planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u = x :=
  (LineSystem.eq_crossing (by rwa [← LineSystem.linear_direction]) hx hc).symm

/-- Where a constraint stays zero along the line the step function is zero on both sides. -/
theorem pointJump_eq_zero {x : PlaneCoord t s} {u : HalfEdge (Fin t) (Fin s) → ℝ}
    {c : Constraint t col} (hc : planeConstraint p v w col D c x = 0)
    (hr : constraintRate p v w col D T u c = 0) : pointJump p v w col D Φ ψ T x u = 0 := by
  have hz : ∀ sg, orientedWeight col T Φ (sideSigns (fun c => planeConstraint p v w col D c x)
      (constraintRate p v w col D T u) sg) = 0 := fun sg =>
    if_pos ⟨c, by simp [sideSigns, hc, hr]⟩
  simp [pointJump, jump, hz]

/-- **The jumps at a block are one jump.** -/
theorem blockSum_eq (hT : D.IsEdgeDirection T) {u : HalfEdge (Fin t) (Fin s) → ℝ}
    {x : PlaneCoord t s} (hx : (planeSystem p v w col D T).OnLine u x)
    {S : Finset (Fin t ⊕ Fin s)} (hS : IsBlock p v w col S x) {c₀ : Constraint t col}
    (h0 : planeConstraint p v w col D c₀ x = 0) (hr0 : constraintRate p v w col D T u c₀ ≠ 0) :
    blockSum p v w col D Φ ψ T S u = pointJump p v w col D Φ ψ T x u := by
  set L := planeSystem p v w col D T
  by_cases hall : ∃ c, planeConstraint p v w col D c x = 0 ∧ constraintRate p v w col D T u c = 0
  · obtain ⟨c₁, h1, hr1⟩ := hall
    rw [pointJump_eq_zero p v w col D Φ ψ h1 hr1]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with hb
    · rw [endTerm]
      split_ifs with hc
      · rfl
      have hd : (L.borderedMatrix (planeConstraint p v w col D c) u).det ≠ 0 := by
        rwa [← LineSystem.linear_direction]
      obtain ⟨hline, hcz⟩ := LineSystem.onLine_crossing hd
      have hin := (planeConstraint_eq_zero_iff p v w col D hT hline hb c₁).2
        ((planeConstraint_eq_zero_iff p v w col D hT hx hS c₁).1 h1)
      have hz : ∀ sg, orientedWeight col T Φ (sideSigns (crossingValue p v w col D T c u)
          (constraintRate p v w col D T u) sg) = 0 := fun sg =>
        if_pos ⟨c₁, by
          have e : crossingValue p v w col D T c u c₁ = 0 := hin
          simp [sideSigns, e, hr1]⟩
      simp [jump, hz]
    · rfl
  set J := Finset.univ.filter fun c => planeConstraint p v w col D c x = 0 ∧
    constraintRate p v w col D T u c ≠ 0 with hJ
  rw [blockSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c => planeConstraint p v w col D c x = 0 ∧ constraintRate p v w col D T u c ≠ 0),
    ← hJ, Finset.sum_eq_zero (s := Finset.univ.filter fun c =>
      ¬(planeConstraint p v w col D c x = 0 ∧ constraintRate p v w col D T u c ≠ 0)), add_zero]
  · have hterm : ∀ c ∈ J, (if IsBlock p v w col S (L.crossing (planeConstraint p v w col D c) u) then
        endTerm p v w col D T Φ ψ c u else 0) =
          (J.card : ℝ)⁻¹ * pointJump p v w col D Φ ψ T x u := fun c hc => by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hc
      have e := crossing_eq_of_zero p v w col D hx h1 h2
      rw [e, if_pos hS, endTerm, if_neg h2]
      have hv : crossingValue p v w col D T c u = fun c' => planeConstraint p v w col D c' x := by
        funext c'
        rw [crossingValue, e]
      rw [hv, e, pointJump, mul_assoc]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
        ⟨c₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, hr0⟩⟩)), one_mul]
  · intro c hc
    obtain ⟨-, hn⟩ := Finset.mem_filter.1 hc
    split_ifs with hb
    · rw [endTerm]
      split_ifs with hcr
      · rfl
      exfalso
      have hd : (L.borderedMatrix (planeConstraint p v w col D c) u).det ≠ 0 := by
        rwa [← LineSystem.linear_direction]
      obtain ⟨hline, hcz⟩ := LineSystem.onLine_crossing hd
      exact hn ⟨(planeConstraint_eq_zero_iff p v w col D hT hx hS c).2
        ((planeConstraint_eq_zero_iff p v w col D hT hline hb c).1 hcz), hcr⟩
    · rfl

/-- Without a configuration of the line with this block there are no jumps at it. -/
theorem exists_point_of_blockSum_ne_zero (hT : D.IsEdgeDirection T)
    {u : HalfEdge (Fin t) (Fin s) → ℝ} {S : Finset (Fin t ⊕ Fin s)}
    (h : blockSum p v w col D Φ ψ T S u ≠ 0) :
    ∃ x c, (planeSystem p v w col D T).OnLine u x ∧ IsBlock p v w col S x ∧
      planeConstraint p v w col D c x = 0 ∧ constraintRate p v w col D T u c ≠ 0 ∧
      blockSum p v w col D Φ ψ T S u = pointJump p v w col D Φ ψ T x u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hb : IsBlock p v w col S
      ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u)
  · rw [if_pos hb, endTerm] at hc
    split_ifs at hc with hr
    · exact absurd rfl hc
    have hd : ((planeSystem p v w col D T).borderedMatrix (planeConstraint p v w col D c) u).det ≠ 0 := by
      rwa [← LineSystem.linear_direction]
    obtain ⟨hline, hcz⟩ := LineSystem.onLine_crossing hd
    exact ⟨_, c, hline, hb, hcz, hr, blockSum_eq p v w col D Φ ψ hT hline hb hcz hr⟩
  · exact absurd (if_neg hb) hc

theorem measurableSet_isBlock (S : Finset (Fin t ⊕ Fin s)) :
    MeasurableSet {x : PlaneCoord t s | IsBlock p v w col S x} := by
  have e : {x : PlaneCoord t s | IsBlock p v w col S x} = ⋂ a, ⋂ b,
      {x | (∀ i, planePoint p v w col a i x = planePoint p v w col b i x) ↔
        a = b ∨ a ∈ S ∧ b ∈ S} := by
    ext x
    simp [IsBlock]
  rw [e]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  have hm : MeasurableSet {x : PlaneCoord t s |
      ∀ i, planePoint p v w col a i x = planePoint p v w col b i x} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      (SlopeSystem.continuous_affine _).measurable (SlopeSystem.continuous_affine _).measurable
  by_cases h : a = b ∨ a ∈ S ∧ b ∈ S
  · simpa [h] using hm
  · simp only [h, iff_false]
    exact hm.compl

theorem integrable_blockSum (hT : D.IsEdgeDirection T) (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ x, |ψ x| ≤ M) (S : Finset (Fin t ⊕ Fin s)) :
    Integrable fun u => slopeProduct D T u * blockSum p v w col D Φ ψ T S u := by
  refine (integrable_prod_hemisphereDensity D.pair_pair hT).mul_bdd
    (c := ∑ _c : Constraint t col, 2 * (∑ ρ, |Φ ρ|) * M)
    (Finset.measurable_sum _ fun c _ => ?_).aestronglyMeasurable
    (ae_of_all _ fun u => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_))
  · exact Measurable.ite (((planeSystem p v w col D T).measurable_crossing _)
      (measurableSet_isBlock p v w col S)) (measurable_endTerm p v w col D T Φ ψ hψ c) measurable_const
  · split_ifs
    · exact abs_endTerm_le p v w col D T Φ ψ hM c u
    · rw [abs_zero]
      exact le_trans (abs_nonneg _) (abs_endTerm_le p v w col D T Φ ψ hM c u)

/-- **The end value is the sum over the blocks.** -/
theorem endValue_eq_sum_blockValue (hT : D.IsEdgeDirection T) (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ x, |ψ x| ≤ M) (hfeet : ∀ x, ψ x ≠ 0 → FeetDistinct p v w (planeParameter x)) :
    endValue p v w col D T Φ ψ =
      ∑ S ∈ Finset.univ.filter (IsBlockShape col D), blockValue p v w col D Φ ψ T S := by
  simp only [blockValue]
  rw [endValue, ← integral_finsetSum _ fun S _ => integrable_blockSum p v w col D Φ ψ hT hψ hM S]
  refine integral_congr_ae ?_
  filter_upwards [ae_exists_block p v w col D Φ ψ hT hfeet] with u hu
  rw [endDensity, ← Finset.mul_sum]
  congr 1
  simp only [blockSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hz : endTerm p v w col D T Φ ψ c u = 0
  · simp [hz]
  obtain ⟨S, hS, hb⟩ := hu c hz
  rw [Finset.sum_eq_single S]
  · rw [if_pos hb]
  · intro S' hS' hne
    refine if_neg fun hb' => hne (Finset.ext fun a => ?_)
    have key : ∀ {A B : Finset (Fin t ⊕ Fin s)}, 2 ≤ A.card →
        IsBlock p v w col A ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u) →
        IsBlock p v w col B ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u) →
        a ∈ A → a ∈ B := fun {A B} h2 hA hB ha => by
      obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) a
      rcases (hB a b).1 ((hA a b).2 (Or.inr ⟨ha, hb⟩)) with e | e
      · exact absurd e.symm hba
      · exact e.1
    exact ⟨key (Finset.mem_filter.1 hS').2.two_le hb' hb, key hS.two_le hb hb'⟩
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩) h

/-- The choice of tails does not matter for a block. -/
theorem blockValue_tails {T' : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (hT' : D.IsEdgeDirection T') (S : Finset (Fin t ⊕ Fin s)) :
    blockValue p v w col D Φ ψ T' S = blockValue p v w col D Φ ψ T S := by
  obtain ⟨π, h1, h2, h3⟩ := exists_tails_exchange p v w col D Φ ψ hT hT'
  rw [blockValue, blockValue, ← integral_comp_perm π
    (fun u => slopeProduct D T' u * blockSum p v w col D Φ ψ T' S u)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [h1, blockSum, h2]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hz : endTerm p v w col D T Φ ψ c u = 0
  · simp [hz]
  · rw [h3 u c hz]

end Jacobi.Strands

end
