/-
A closed set off the trajectories of crossings that holds those off the circles.
-/
import Canon.Lemmas.Manifold.StraightChart
import Canon.Lemmas.Sutured.CountedSpinc.Setup
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Feet
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.SideLift
import Canon.Lemmas.Sutured.Slides.LowerKilled

/-!
# A zone off the trajectories of crossings

The trajectories through the crossings of the circles of a balanced diagram have their closures off
a closed set which holds a neighbourhood of the boundary, what lies below the surface on
trajectories off the lower circles and what lies above it on trajectories off the upper ones.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isDiagramFlow_sides`: a flow for both sides of a diagram.
* `FurtherNotions.SuturedTransfer.exists_zone`: the zone.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Sutured Sutured.CountedSpinc

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- What lies below the level `c`, at the boundary or on an orbit that meets the middle level off
the set `O`. -/
def outside (g : M → ℝ) (Θ : ℝ → M → M) (c : ℝ) (O : Set M) : Set M :=
  {q | g q ≤ 0 ∧ (g q ≤ c ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, g (Θ t q) = 0 ∧ Θ t q ∉ O)}

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {S : Type*}
  [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S} {a : Fin d → M}

omit [CompactSpace M] in
/-- The orbit of a point of a circle has no point outside. -/
theorem flow_notMem_outside (H : Slides.IsSideFlow ι C a v g Θ) {c : ℝ} (hca : ∀ i, c < g (a i))
    {O : Set M} {i : Fin d} {z : S} (hz : z ∈ range (C i)) (hzO : ι z ∈ O) (t : ℝ) :
    Θ t (ι z) ∉ outside g Θ c O := by
  have h := H.flow
  obtain ⟨hzi, hz0, hlim⟩ := (H.image_range i).subset (mem_image_of_mem ι hz)
  rintro ⟨-, h1 | h1 | ⟨t', h1, h2⟩⟩
  · exact (h1.trans_lt (hca i)).not_ge ((h.monotone_height (ι z)).le_of_tendsto
      ((h.contMDiff_height.continuous.tendsto _).comp hlim) t)
  · rw [← ModelWithCorners.compl_interior] at h1
    exact h1 ((h.mem_interior_iff t _).2 hzi)
  · rw [← h.map_add] at h1 h2
    have e : t' + t = 0 := (h.strictMono_height (H.field_ne_zero_of_eq_zero hz0)).injective
      (by simp only [h.map_zero, hz0, h1])
    rw [e, h.map_zero] at h2
    exact h2 hzO

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {D : BalancedDiagram γ} {s : ℝ}

/-- A diagram with circles has flow coordinates whose flow is one of both sides. -/
theorem exists_isDiagramFlow_sides (D : BalancedDiagram γ) (hd : 0 < D.size) :
    ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M) (s : ℝ), IsDiagramFlow D v Θ s ∧
      Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ ∧
      Slides.IsSideFlow D.inclusion D.upper D.upperZero (fun q => -v q) (fun q => -D.height q)
        fun t q => Θ (-t) q := by
  obtain ⟨v, Θ, s, -, -, hv, hs, H, H'⟩ := D.exists_isSideFlow
  have hz := D.isGradientLike.2.2.2.1
  refine ⟨v, Θ, s, ⟨H.flow, (abs_nonneg _).trans_lt (hs _ ((hz _).2 (Or.inl ⟨⟨0, hd⟩, rfl⟩))), hv,
    hs, fun q => ⟨fun hq => or_iff_not_imp_left.2 fun h1 => ?_, ?_⟩⟩, H, H'⟩
  · have h1 := abs_lt.1 (not_le.1 h1)
    rcases le_total (D.height q) 0 with h0 | h0
    · exact (hz q).2 (Or.inl (H.mem_range q hq h1.1 h0))
    · exact (hz q).2 (Or.inr (H'.mem_range q (neg_eq_zero.2 hq) (by linarith) (by linarith)))
  · rintro (h1 | h1)
    · exact H.flow.field_eq_zero q h1
    · rw [hv q (hs q h1).le, h1]

/-- **A zone off the trajectories of crossings**: a closed set that holds all but a compact part of
the interior, and the trajectories of the points of given closed sets off the circles of one side,
to that side. -/
theorem exists_zone (h : IsDiagramFlow D v Θ s)
    (H : Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ)
    (H' : Slides.IsSideFlow D.inclusion D.upper D.upperZero (fun q => -v q) (fun q => -D.height q)
      fun t q => Θ (-t) q) {A A' : Set D.Surface} (hA : IsClosed A)
    (hAC : ∀ w ∈ A, w ∉ Manifold3.circleSet D.lower) (hA' : IsClosed A')
    (hAC' : ∀ w ∈ A', w ∉ Manifold3.circleSet D.upper) {P : Set D.Surface} (hP : P.Finite)
    (hPl : ∀ z ∈ P, z ∈ Manifold3.circleSet D.lower)
    (hPu : ∀ z ∈ P, z ∈ Manifold3.circleSet D.upper) :
    ∃ Z L : Set M, IsClosed Z ∧ IsCompact L ∧ L ⊆ (𝓡∂ 3).interior M ∧ (∀ q ∉ L, q ∈ Z) ∧
      (∀ w ∈ A, ∀ t ≤ 0, flowMap D Θ (t, w) ∈ Z) ∧ (∀ w ∈ A', ∀ t, 0 ≤ t → flowMap D Θ (t, w) ∈ Z) ∧
      ∀ z ∈ P, Disjoint (closure (range fun t => flowMap D Θ (t, z))) Z := by
  have hg := h.flow.contMDiff_height.continuous
  obtain ⟨O, hO, hOA⟩ := D.isEmbedding.isInducing.isOpen_iff.1 hA.isOpen_compl
  obtain ⟨O', hO', hOA'⟩ := D.isEmbedding.isInducing.isOpen_iff.1 hA'.isOpen_compl
  have hCO : ∀ i, D.inclusion '' range (D.lower i) ⊆ O := fun i => by
    rw [image_subset_iff, hOA]
    exact fun w hw hwA => hAC w hwA (mem_iUnion.2 ⟨i, hw⟩)
  have hCO' : ∀ i, D.inclusion '' range (D.upper i) ⊆ O' := fun i => by
    rw [image_subset_iff, hOA']
    exact fun w hw hwA => hAC' w hwA (mem_iUnion.2 ⟨i, hw⟩)
  have hca : ∀ i, -s < D.height (D.lowerZero i) := fun i =>
    (abs_lt.1 (h.abs_height_lt _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨i, rfl⟩)))).1
  have hca' : ∀ i, -s < -D.height (D.upperZero i) := fun i => by
    linarith [(abs_lt.1 (h.abs_height_lt _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨i, rfl⟩)))).2]
  set Z₁ := outside D.height Θ (-s) O with hZ₁
  set Z₂ := outside (fun q => -D.height q) (fun t q => Θ (-t) q) (-s) O' with hZ₂
  have hcl : ∀ z ∈ P, closure (range fun t => flowMap D Θ (t, z)) ⊆
      (𝓡∂ 3).interior M ∩ (Z₁ ∪ Z₂)ᶜ := fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hPl z hz)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hPu z hz)
    refine (Manifold.closure_range_subset_insert
      (h.continuous_flowMap.comp (continuous_id.prodMk continuous_const))
      ((h.mem_lower_iff i z).1 hi) (b := D.upperZero j) ?_).trans ?_
    · simpa [comp_def] using ((h.mem_upper_iff j z).1 hj).comp tendsto_neg_atTop_atBot
    rintro q (rfl | rfl | ⟨t, rfl⟩)
    · refine ⟨H.mem_interior i, fun hq => hq.elim (fun hq => ?_) fun hq => ?_⟩
      · exact (H.notMem_range_outside hca hq (H.mem_interior i)).2 (mem_range_self i)
      · linarith [hq.1, H.height_neg i]
    · refine ⟨H'.mem_interior j, fun hq => hq.elim (fun hq => ?_) fun hq => ?_⟩
      · linarith [hq.1, H'.height_neg j]
      · exact (H'.notMem_range_outside hca' hq (H'.mem_interior j)).2 (mem_range_self j)
    · refine ⟨h.flowMap_mem_interior _, fun hq => hq.elim (fun hq => ?_) fun hq => ?_⟩
      · exact flow_notMem_outside H hca hi (hCO i (mem_image_of_mem _ hi)) t hq
      · refine flow_notMem_outside H' hca' hj (hCO' j (mem_image_of_mem _ hj)) (-t) ?_
        simpa [flowMap] using hq
  obtain ⟨L, hL, hPL, hLi⟩ := exists_compact_between (K := ⋃ z ∈ P, closure (range fun t =>
    flowMap D Θ (t, z))) (hP.isCompact_biUnion fun z _ => isClosed_closure.isCompact)
    (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)) (iUnion₂_subset fun z hz q hq => (hcl z hz hq).1)
  refine ⟨(Z₁ ∪ Z₂) ∪ (interior L)ᶜ, L, ((H.isClosed_outside hO hCO).union
    (H'.isClosed_outside hO' hCO')).union isOpen_interior.isClosed_compl, hL, hLi,
    fun q hq => Or.inr fun h1 => hq (interior_subset h1), fun w hw t ht => Or.inl (Or.inl ?_),
    fun w hw t ht => Or.inl (Or.inr ?_), fun z hz => disjoint_left.2 fun q hq hqZ =>
      hqZ.elim (hcl z hz hq).2 fun h1 => h1 (hPL (mem_biUnion hz hq))⟩
  · have h0 := (IsDiagramFlow.inclusion_mem w).2
    have e : Θ (-t) (flowMap D Θ (t, w)) = D.inclusion w := h.flow.flow_neg_flow _ _
    refine ⟨?_, Or.inr (Or.inr ⟨-t, by rw [e, h0], fun h1 => ?_⟩)⟩
    · simpa [flowMap, h.flow.map_zero, h0] using h.flow.monotone_height (D.inclusion w) ht
    · rw [e] at h1
      exact hOA.subset h1 hw
  · have h0 := (IsDiagramFlow.inclusion_mem w).2
    have e : Θ (-t) (flowMap D Θ (t, w)) = D.inclusion w := h.flow.flow_neg_flow _ _
    refine ⟨?_, Or.inr (Or.inr ⟨t, by simp only [e, h0, neg_zero], fun h1 => ?_⟩)⟩
    · simpa [flowMap, h.flow.map_zero, h0] using h.flow.monotone_height (D.inclusion w) ht
    · simp only [e] at h1
      exact hOA'.subset h1 hw

end FurtherNotions.SuturedTransfer

end
