/-
Sums over the crossings of a glued diagram.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.EmbeddedDomain
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedDomain

/-!
# Sums over crossings

The corners of a region are four times the point measures of its indicator, summed over the
crossings.  The crossings of a glued diagram are those of the two pieces, so sums of point
measures over all crossings, and over the points of a generator, split between the pieces.

## Main results

* `FloerTheory.BorderedPairing.cornerCount_eq_sum`: the corners as point measures.
* `FloerTheory.BorderedPairing.sum_crossings_eq`: the crossings split.
* `FloerTheory.BorderedPairing.pointMeasure_eq`: the points of a generator split.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

section

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}

/-- The number of corners of a set is four times the sum of the point measures of its indicator. -/
theorem cornerCount_eq_sum [ChartedSpace ℂ S] (h : {p | IsCrossing a b p}.Finite) (R : Set S) :
    (FloerAnalysis.cornerCount a b R : ℚ) =
      4 * ∑ p ∈ h.toFinset, pointMeasureAt a b (R.indicator 1) p := by
  classical
  have : Fintype {p : S // IsCrossing a b p} := h.fintype
  rw [FurtherNotions.cornerCount_eq_ncard_crossings, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type,
    Nat.cast_sum,
    Finset.mul_sum, Finset.sum_subtype h.toFinset (p := IsCrossing a b)
      (fun x => by simp) fun p => (4 : ℚ) * pointMeasureAt a b (R.indicator 1) p]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pointMeasureAt, dif_pos p.2, mul_div_cancel₀ _ (by norm_num : (4 : ℚ) ≠ 0), Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : quadrantPoint (crossingChart p.2) j ∈ R <;> simp [hj]

/-- The Euler measure of a region is its Euler characteristic less a quarter of its corners. -/
theorem eulerMeasure_indicator {R : Set S} (hR : R ∈ regions a b) :
    eulerMeasure a b (R.indicator 1) =
      (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (FloerAnalysis.cornerCount a b R : ℚ) / 4 := by
  classical
  have hval : ∀ R' ∈ regions a b, regionValue (R.indicator 1) R' =
      if R' = R then 1 else 0 := by
    intro R' hR'
    obtain ⟨p, hp, rfl⟩ := id hR'
    have hne : (connectedComponentIn (offCurves a b) p).Nonempty :=
      ⟨p, mem_connectedComponentIn hp⟩
    have hmem := hne.some_mem
    rw [regionValue, dif_pos hne, indicator_apply, Pi.one_apply]
    refine if_congr ?_ rfl rfl
    rw [IND.mem_region_iff hR (connectedComponentIn_subset _ _ hmem),
      ← connectedComponentIn_eq hmem]
  rw [eulerMeasure, finsum_eq_single _ R fun R' hne => ?_]
  · rw [finsum_eq_if, if_pos hR, hval R hR, if_pos rfl, Int.cast_one, one_mul]
  · rw [finsum_eq_if]
    split_ifs with h
    · rw [hval R' h, if_neg hne, Int.cast_zero, zero_mul]
    · rfl

/-- Point measures are monotone. -/
theorem pointMeasureAt_mono {f g : S → ℤ} (h : ∀ q ∈ offCurves a b, f q ≤ g q) (p : S) :
    pointMeasureAt a b f p ≤ pointMeasureAt a b g p := by
  rw [pointMeasureAt, pointMeasureAt]
  split_ifs with hp
  · gcongr with j
    exact h _ ((Classical.choose_spec hp).cornerSet_subset j
      ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
  · rfl

end

section

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The crossings of a bordered diagram are the common points of its two sets of curves. -/
theorem isCrossing_iff_mem {p : H.Surface} :
    IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p ↔
      p ∈ H.alphaSet ∩ H.betaSet := by
  refine ⟨EmbeddedDomain.mem_of_isCrossing H, fun hp => ?_⟩
  obtain ⟨Ψ, hΨ, hax⟩ := exists_straightening H hp
  exact EmbeddedDomain.isCrossing_of_chart H
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)

/-- A point of a generator is a crossing. -/
theorem mem_curves_of_mem {x : H.Generator} {p : H.Surface} (hp : p ∈ x.1) :
    p ∈ H.alphaSet ∩ H.betaSet :=
  ⟨(generator_subset H x hp).1.1, (generator_subset H x hp).2⟩

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

/-- The two sets of circles of the glued diagram. -/
theorem circleSet_lower_eq :
    circleSet (gluedDiagram H₁ H₂ hd).lower = circleSet (lowerCircle H₁ H₂) :=
  circleSet_comp _ (lowerIndex H₁ H₂)

/-- The upper circles of the glued diagram. -/
theorem circleSet_upper_eq :
    circleSet (gluedDiagram H₁ H₂ hd).upper = circleSet (upperCircle H₁ H₂) :=
  circleSet_comp _ (upperIndex H₁ H₂)

/-- The regions of the glued diagram are the components of the complement of its circles. -/
theorem offCurves_glued_eq : offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
    (range ∘ (gluedDiagram H₁ H₂ hd).upper) =
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ := by
  rw [← circleSet_lower_eq H₁ H₂ hd, ← circleSet_upper_eq H₁ H₂ hd]
  rfl

variable {f : GluedSurface H₁ H₂ → ℤ}
  (hf : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
    ∀ p' ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p)
include hf

/-- The point measures of the glued diagram are those of the first piece there. -/
theorem pointMeasureAt_left {p : H₁.Surface} (hp : p ∈ H₁.alphaSet ∩ H₁.betaSet) :
    pointMeasureAt (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper) f (left H₁ H₂ p) =
      pointMeasureAt (fun _ : Fin 1 => H₁.alphaSet) (fun _ : Fin 1 => H₁.betaSet)
        (pieceDomain H₁ (left H₁ H₂) f) p :=
  ((isPieceOf_left H₁ H₂).pointMeasureAt_eq (circleSet_lower_eq H₁ H₂ hd)
    (circleSet_upper_eq H₁ H₂ hd) hp hf).symm

/-- They are those of the second piece there. -/
theorem pointMeasureAt_right {p : H₂.Surface} (hp : p ∈ H₂.alphaSet ∩ H₂.betaSet) :
    pointMeasureAt (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper) f (right H₁ H₂ p) =
      pointMeasureAt (fun _ : Fin 1 => H₂.alphaSet) (fun _ : Fin 1 => H₂.betaSet)
        (pieceDomain H₂ (right H₁ H₂) f) p :=
  ((isPieceOf_right H₁ H₂).pointMeasureAt_eq (circleSet_lower_eq H₁ H₂ hd)
    (circleSet_upper_eq H₁ H₂ hd) hp hf).symm

omit hf in
/-- Sums over crossings of both pieces. -/
theorem finsum_image_union (g : GluedSurface H₁ H₂ → ℚ) {A : Set H₁.Surface} {B : Set H₂.Surface}
    (hA : A ⊆ H₁.alphaSet ∩ H₁.betaSet) (hB : B ⊆ H₂.alphaSet ∩ H₂.betaSet) :
    ∑ᶠ p ∈ left H₁ H₂ '' A ∪ right H₁ H₂ '' B, g p =
      (∑ᶠ p ∈ A, g (left H₁ H₂ p)) + ∑ᶠ p ∈ B, g (right H₁ H₂ p) := by
  have s₁ : ∀ p ∈ A, p ∈ (left H₁ H₂).source := fun p hp => mem_piece H₁ H₂
    (notMem_disc H₁ (notMem_source_of_crossing (hA hp)) (ball_subset_ball (by norm_num)))
  have s₂ : ∀ p ∈ B, p ∈ (right H₁ H₂).source := fun p hp => mem_piece' H₁ H₂
    (notMem_disc H₂ (notMem_source_of_crossing (hB hp)) (ball_subset_ball (by norm_num)))
  have fA : A.Finite := (BorderedFloer.finite_crossings (H := H₁)).subset hA
  have fB : B.Finite := (BorderedFloer.finite_crossings (H := H₂)).subset hB
  rw [finsum_mem_union ?_ (fA.image _) (fB.image _),
    finsum_mem_image ((left H₁ H₂).injOn.mono s₁), finsum_mem_image ((right H₁ H₂).injOn.mono s₂)]
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  exact left_ne_right H₁ H₂ (notMem_source_of_crossing (hA hx)) (s₂ y hy) he.symm

/-- **The crossings split** between the pieces. -/
theorem sum_crossings_eq
    (h : {p | IsCrossing (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) p}.Finite) :
    ∑ p ∈ h.toFinset, pointMeasureAt (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper) f p =
      (∑ᶠ p ∈ H₁.alphaSet ∩ H₁.betaSet, pointMeasureAt (fun _ : Fin 1 => H₁.alphaSet)
        (fun _ : Fin 1 => H₁.betaSet) (pieceDomain H₁ (left H₁ H₂) f) p) +
      ∑ᶠ p ∈ H₂.alphaSet ∩ H₂.betaSet, pointMeasureAt (fun _ : Fin 1 => H₂.alphaSet)
        (fun _ : Fin 1 => H₂.betaSet) (pieceDomain H₂ (right H₁ H₂) f) p := by
  have hset : {p | IsCrossing (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) p} =
      left H₁ H₂ '' (H₁.alphaSet ∩ H₁.betaSet) ∪ right H₁ H₂ '' (H₂.alphaSet ∩ H₂.betaSet) := by
    ext p
    rw [mem_ofPred_eq, BP.isCrossing_iff, circleSet_lower_eq, circleSet_upper_eq]
    refine ⟨fun hp => (exists_of_mem_crossings H₁ H₂ hp.1 hp.2).imp
      (fun ⟨x, hx, he⟩ => ⟨x, ⟨hx.1.1, hx.2⟩, he⟩) (fun ⟨x, hx, he⟩ => ⟨x, ⟨hx.1.1, hx.2⟩, he⟩), ?_⟩
    rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    exacts [(isPieceOf_left H₁ H₂).mem_crossing hx, (isPieceOf_right H₁ H₂).mem_crossing hx]
  rw [← finsum_mem_eq_finite_toFinset_sum _ h, hset]
  refine (finsum_image_union H₁ H₂ (fun p => pointMeasureAt
    (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper) f p)
    Subset.rfl Subset.rfl).trans ?_
  exact congrArg₂ (· + ·) (finsum_mem_congr rfl fun p hp => pointMeasureAt_left H₁ H₂ hd hf hp)
    (finsum_mem_congr rfl fun p hp => pointMeasureAt_right H₁ H₂ hd hf hp)

/-- **The points of a generator split** between the pieces. -/
theorem pointMeasure_eq (z : (gluedDiagram H₁ H₂ hd).Generator) {x₁ : H₁.Generator}
    {x₂ : H₂.Generator} (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
      range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1) :
    FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper) f z.1 =
      (∑ᶠ p ∈ x₁.1, pointMeasureAt (fun _ : Fin 1 => H₁.alphaSet)
        (fun _ : Fin 1 => H₁.betaSet) (pieceDomain H₁ (left H₁ H₂) f) p) +
      ∑ᶠ p ∈ x₂.1, pointMeasureAt (fun _ : Fin 1 => H₂.alphaSet)
        (fun _ : Fin 1 => H₂.betaSet) (pieceDomain H₂ (right H₁ H₂) f) p := by
  classical
  obtain ⟨t, ht, -, hinj⟩ := Cells.CurvePair.exists_lift_of_mem_torus
    (P := Cells.cellPair (gluedDiagram H₁ H₂ hd)) false z.2.1
  unfold FloerAnalysis.pointMeasure
  rw [← ht, SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.map_map]
  change ∑ i, pointMeasureAt (range ∘ (gluedDiagram H₁ H₂ hd).lower)
    (range ∘ (gluedDiagram H₁ H₂ hd).upper) f (t i) = _
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range (f := pointMeasureAt
    (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper) f) hinj,
    hz t ht]
  refine (finsum_image_union H₁ H₂ (fun p => pointMeasureAt
    (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper) f p)
    (fun p hp => mem_curves_of_mem hp) fun p hp => mem_curves_of_mem hp).trans ?_
  exact congrArg₂ (· + ·)
    (finsum_mem_congr rfl fun p hp => pointMeasureAt_left H₁ H₂ hd hf (mem_curves_of_mem hp))
    (finsum_mem_congr rfl fun p hp => pointMeasureAt_right H₁ H₂ hd hf (mem_curves_of_mem hp))

end FloerTheory.BorderedPairing
