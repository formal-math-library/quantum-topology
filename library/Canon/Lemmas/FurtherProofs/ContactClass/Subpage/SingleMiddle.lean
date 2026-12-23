/-
The only generator through the middles of the strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.BookFreePage

/-!
# The only generator through the middles

A generator of a diagram of an open book is the distinguished one if it contains the middles of all
strips but one and the two circles of the last strip cross only once.

## Main results

* `FurtherProofs.ContactClass.IsBookDiagram.middles_eq`.
-/

open Set Function FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- A generator that has all points of the generator `x` but one is `x`, if the circles through the
last point cross only there. -/
theorem eq_of_points {x y : D.Generator} {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hx : SymmetricProductSpace.mk p = x.1) (hp : ∀ i, p i ∈ range (D.lower i) ∩ range (D.upper i))
    {J : Set (Fin (D.genus + 1 - 1))} (hJ : Jᶜ.Subsingleton)
    (hone : ∀ i ∉ J, range (D.lower i) ∩ range (D.upper i) ⊆ {p i})
    (hy : ∀ i ∈ J, p i ∈ SymmetricProductSpace.points y.1) : y = x := by
  obtain ⟨hcl, hcu, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hdis : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}, CurveFamily.IsCurveFamily c →
      ∀ {i k z}, z ∈ range (c i) → z ∈ range (c k) → i = k := fun hc i k z hi hk => by
    by_contra h
    exact disjoint_left.1 (hc.disjoint h) hi hk
  obtain ⟨q, hq, hqy⟩ := y.2.1
  obtain ⟨q', hq', hqy'⟩ := y.2.2
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q q').1 (hqy.trans hqy'.symm)
  have h1 : ∀ i ∈ J, q i = p i := fun i hi => by
    have h := hy i hi
    rw [← hqy, SymmetricProductSpace.mem_points_mk] at h
    obtain ⟨k, hk⟩ := h
    obtain rfl := hdis hcl (hk ▸ hq k) (hp i).1
    exact hk
  have h2 : ∀ i ∈ J, σ i = i := fun i hi => by
    have h := hy i hi
    rw [← hqy', SymmetricProductSpace.mem_points_mk] at h
    obtain ⟨k, hk⟩ := h
    obtain rfl := hdis hcu (hk ▸ hq' k) (hp i).2
    exact hdis hcl (hk ▸ hq (σ k)) (hp k).1
  have h3 : q = p := funext fun i => by
    by_cases hi : i ∈ J
    · exact h1 i hi
    · have hσi : σ i = i := hJ (fun h => hi (by rwa [σ.injective (h2 _ h)] at h)) hi
      have h3 : q (σ i) ∈ range (D.upper i) := hq' i
      rw [hσi] at h3
      exact hone i hi ⟨hq i, h3⟩
  exact Subtype.ext (by rw [← hqy, h3, hx])

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The middle of the inner part of a contact strip is the crossing. -/
theorem innerStrip_half {c : ℝ} (hc : |c| < 1 / 4) (f : ℝ × ℝ → M) {σ : ℝ → ℝ}
    (hσ : σ (1 / 2) = 1 / 2) :
    innerStrip (contactStrip c f) σ (1 / 2) = f (crossTime c, stripHeight c) := by
  have h1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have h2 : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [innerStrip, ContactClass.changeStrip, h1, h2, add_zero, hσ, contactStrip]
  norm_num only
  rw [crossShift_half, climb_crossTime hc]

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ c : ℝ} {κ : Type*}

/-- **The only generator through the middles** of all strips, or of all but one whose circles cross
only once, is the distinguished one. -/
theorem IsBookDiagram.middles_eq {K : M → M} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
    (h : IsBookDiagram ρ T δ K c F D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint)) {x : D.Generator}
    {p : Fin (D.genus + 1 - 1) → D.Surface} (hx : SymmetricProductSpace.mk p = x.1)
    (hp : ∀ i, D.inclusion (p i) = F i (crossTime c, stripHeight c))
    {j : κ → Fin (D.genus + 1 - 1)} (hj : (range j)ᶜ.Subsingleton)
    (hone : ∀ i ∉ range j, range (D.inclusion ∘ D.lower i) ∩ range (D.inclusion ∘ D.upper i) ⊆
      {F i (crossTime c, stripHeight c)}) {σ : κ → ℝ → ℝ} (hσ : ∀ k, σ k (1 / 2) = 1 / 2) :
    middles D (fun k => innerStrip (contactStrip c (F (j k))) (σ k)) = {x} := by
  have hι : Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
  have hct : crossTime c ∈ Icc (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec h.abs_lt).2.1.le (mem_image_of_mem _ (by norm_num))
  have hpi : ∀ i, p i ∈ range (D.lower i) ∩ range (D.upper i) := fun i => by
    obtain ⟨u, hu⟩ := (h.range_lower i).ge (Or.inl ⟨crossTime c, hct, rfl⟩)
    obtain ⟨v, hv⟩ := (h.range_upper i).ge (Or.inl ⟨crossTime c, hct, rfl⟩)
    refine ⟨⟨u, hι (hu.trans ?_)⟩, ⟨v, hι (hv.trans (hp i).symm)⟩⟩
    rw [hp]
    exact congrArg (fun v => F i (crossTime c, v)) (climb_crossTime h.abs_lt)
  have hmid : ∀ k, innerStrip (contactStrip c (F (j k))) (σ k) (1 / 2) = D.inclusion (p (j k)) :=
    fun k => (innerStrip_half h.abs_lt _ (hσ k)).trans (hp _).symm
  refine Subset.antisymm (fun y hy => eq_of_points hx hpi hj (fun i hi z hz => ?_) ?_)
    (singleton_subset_iff.2 fun k => ⟨p (j k), ?_, (hmid k).symm⟩)
  · refine hι ((hone i hi ⟨?_, ?_⟩).trans (hp i).symm)
    · rw [range_comp]
      exact mem_image_of_mem _ hz.1
    · rw [range_comp]
      exact mem_image_of_mem _ hz.2
  · rintro _ ⟨k, rfl⟩
    obtain ⟨z, hz, hzk⟩ := hy k
    exact hι (hzk.trans (hmid k)) ▸ hz
  · rw [← hx, SymmetricProductSpace.mem_points_mk]
    exact ⟨_, rfl⟩

end FurtherProofs.ContactClass
