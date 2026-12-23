/-
Smooth curves do not disconnect manifolds of dimension at least three.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Span
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Complements of curves

The complement of countably many smooth curves in a connected open set of a manifold of dimension at
least three is connected: for any two points off the curves in a ball, the segments to almost every
third point avoid the curves.

## Main definition

* `FurtherProofs.PropertyP.IsCoveredByCurves I Z`: countably many smooth curves cover `Z`.

## Main results

* `FurtherProofs.PropertyP.IsCoveredByCurves.isPreconnected_sdiff`: **curves do not disconnect**.
* `FurtherProofs.PropertyP.IsCoveredByCurves.nonempty_sdiff`: they do not fill open sets.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {Ω : Set ℝ}

/-- The lines through a point and the points of a curve. -/
def cone (f : ℝ → E) (Ω : Set ℝ) (x : E) : Set E := {y | ∃ s : ℝ, ∃ t ∈ Ω, x + s • (f t - x) = y}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Cones over curves** have no volume. -/
theorem measure_cone (hE : 3 ≤ finrank ℝ E) (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω) (x : E) :
    μ (cone f Ω x) = 0 := by
  set u : Fin 3 → E := fun i => finBasis ℝ E (i.castLE hE)
  set l : Fin 3 → E →L[ℝ] ℝ := fun i => ((finBasis ℝ E).coord (i.castLE hE)).toContinuousLinearMap
  have hl : ∀ i j, l i (u j) = if j = i then 1 else 0 := fun i j => by
    simp [l, u, Finsupp.single_apply]
  refine measure_mono_null (t := (fun v => x + l 0 v • (f (l 1 v) - x)) ''
    {v | l 2 v = 0 ∧ l 1 v ∈ Ω}) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ ?_ (measure_mono_null
      (t := LinearMap.ker (l 2).toLinearMap) (fun v hv => hv.1) (Measure.addHaar_submodule μ _ ?_)))
  · rintro _ ⟨s, t, ht, rfl⟩
    refine ⟨s • u 0 + t • u 1, ⟨?_, ?_⟩, ?_⟩ <;> simp [hl, ht]
  · intro v hv
    have h1 : DifferentiableAt ℝ f (l 1 v) := hf.differentiableAt (hΩ.mem_nhds hv.2)
    exact (((l 0).differentiableAt.smul ((h1.comp v (l 1).differentiableAt).sub_const x)).const_add
      x).differentiableWithinAt
  · intro h
    have h1 : l 2 (u 2) = 0 := (h ▸ Submodule.mem_top : u 2 ∈ LinearMap.ker (l 2).toLinearMap)
    rw [hl, if_pos rfl] at h1
    exact one_ne_zero h1

end Vector

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Countable ι] {c : ι → ℝ → E} {O : ι → Set ℝ} {B Z : Set E}

/-- Almost all points are off the cones over countably many curves. -/
private theorem exists_notMem_cone (hE : 3 ≤ finrank ℝ E) (hO : ∀ i, IsOpen (O i))
    (hc : ∀ i, DifferentiableOn ℝ (c i) (O i)) (hB : IsOpen B) (hne : B.Nonempty) (x y : E) :
    ∃ z ∈ B, ∀ i, z ∉ cone (c i) (O i) x ∧ z ∉ cone (c i) (O i) y := by
  borelize E
  have h1 : (Measure.addHaar : Measure E) (⋃ i, cone (c i) (O i) x ∪ cone (c i) (O i) y) = 0 :=
    measure_iUnion_null fun i => measure_union_null (measure_cone hE (hO i) (hc i) x)
      (measure_cone hE (hO i) (hc i) y)
  by_contra! h
  refine (hB.measure_pos Measure.addHaar hne).ne' (measure_mono_null (fun z hz => ?_) h1)
  obtain ⟨i, hi⟩ := h z hz
  exact mem_iUnion.2 ⟨i, or_iff_not_imp_left.2 hi⟩

/-- Countably many curves do not fill open sets. -/
theorem nonempty_sdiff_of_subset_iUnion (hE : 3 ≤ finrank ℝ E) (hO : ∀ i, IsOpen (O i))
    (hc : ∀ i, DifferentiableOn ℝ (c i) (O i)) (hB : IsOpen B) (hne : B.Nonempty)
    (hZ : Z ⊆ ⋃ i, c i '' O i) : (B \ Z).Nonempty := by
  obtain ⟨z, hz, h⟩ := exists_notMem_cone hE hO hc hB hne 0 0
  refine ⟨z, hz, fun hzZ => ?_⟩
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hZ hzZ)
  exact (h i).1 ⟨1, t, ht, by simp⟩

/-- Countably many curves do not disconnect convex open sets. -/
theorem isPreconnected_sdiff_of_subset_iUnion (hE : 3 ≤ finrank ℝ E) (hO : ∀ i, IsOpen (O i))
    (hc : ∀ i, DifferentiableOn ℝ (c i) (O i)) (hB : IsOpen B) (hBc : Convex ℝ B)
    (hZ : Z ⊆ ⋃ i, c i '' O i) : IsPreconnected (B \ Z) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨z, hz, h⟩ := exists_notMem_cone hE hO hc hB ⟨x, hx.1⟩ x y
  have key : ∀ w ∈ B \ Z, (∀ i, z ∉ cone (c i) (O i) w) → segment ℝ w z ⊆ B \ Z :=
    fun w hw hwz v hv => ⟨hBc.segment_subset hw.1 hz hv, fun hvZ => by
      rw [segment_eq_image'] at hv
      obtain ⟨r, -, rfl⟩ := hv
      obtain ⟨i, t, ht, h⟩ := mem_iUnion.1 (hZ hvZ)
      have hr : r ≠ 0 := fun hr => hw.2 (by simpa [hr] using hvZ)
      refine hwz i ⟨r⁻¹, t, ht, ?_⟩
      rw [h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul, add_sub_cancel]⟩
  exact ⟨segment ℝ x z ∪ segment ℝ y z, union_subset (key x hx fun i => (h i).1)
    (key y hy fun i => (h i).2), .inl (left_mem_segment ℝ x z), .inr (left_mem_segment ℝ y z),
    (convex_segment x z).isPreconnected.union z (right_mem_segment ℝ x z) (right_mem_segment ℝ y z)
      (convex_segment y z).isPreconnected⟩

end Convex

/-- A set does not disconnect a connected open set if it does not disconnect small parts of it. -/
theorem isPreconnected_sdiff_of_forall_exists {X : Type*} [TopologicalSpace X] {W Z : Set X}
    (hW : IsPreconnected W) (hWo : IsOpen W) (hZ : ∀ O, IsOpen O → O.Nonempty → (O \ Z).Nonempty)
    (h : ∀ x ∈ W, ∃ N ∈ 𝓝 x, N ⊆ W ∧ IsPreconnected (N \ Z)) : IsPreconnected (W \ Z) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro P Q hP hQ hPQ hd
  have key : ∀ {x}, x ∈ W → (∃ N ∈ 𝓝 x, N \ Z ⊆ P) ∨ ∃ N ∈ 𝓝 x, N \ Z ⊆ Q := fun {x} hx => by
    obtain ⟨N, hN, hNW, hc⟩ := h x hx
    have h1 := sdiff_subset_sdiff_left (t := Z) hNW
    exact (isPreconnected_iff_subset_of_disjoint.1 hc P Q hP hQ (h1.trans hPQ)
      (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ h1))).imp (fun h => ⟨N, hN, h⟩)
        fun h => ⟨N, hN, h⟩
  have hopen : ∀ P : Set X, IsOpen {x | ∃ N ∈ 𝓝 x, N \ Z ⊆ P} := fun P =>
    isOpen_iff_mem_nhds.2 fun x ⟨N, hN, hNP⟩ => by
      filter_upwards [eventually_mem_nhds_iff.2 hN] with y hy using ⟨N, hy, hNP⟩
  refine (isPreconnected_iff_subset_of_disjoint.1 hW _ _ (hopen P) (hopen Q) (fun x hx => key hx)
    (eq_empty_of_forall_notMem ?_)).imp (fun h x hx => ?_) fun h x hx => ?_
  · rintro x ⟨hx, ⟨N, hN, hNP⟩, N', hN', hNQ⟩
    obtain ⟨y, hy, hyZ⟩ := hZ (interior (N ∩ (N' ∩ W))) isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.2 (inter_mem hN (inter_mem hN' (hWo.mem_nhds hx)))⟩
    have hy' := interior_subset hy
    exact hd.subset ⟨⟨hy'.2.2, hyZ⟩, hNP ⟨hy'.1, hyZ⟩, hNQ ⟨hy'.2.1, hyZ⟩⟩
  · obtain ⟨N, hN, hNP⟩ := h hx.1
    exact hNP ⟨mem_of_mem_nhds hN, hx.2⟩
  · obtain ⟨N, hN, hNQ⟩ := h hx.1
    exact hNQ ⟨mem_of_mem_nhds hN, hx.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Z : Set M}

variable (I) in
/-- Countably many smooth curves cover the set. -/
def IsCoveredByCurves (Z : Set M) : Prop :=
  ∃ S : Set (ℝ → M), S.Countable ∧ (∀ c ∈ S, ContMDiff 𝓘(ℝ, ℝ) I ∞ c) ∧ Z ⊆ ⋃ c ∈ S, range c

namespace IsCoveredByCurves

theorem mono {Z' : Set M} (h : IsCoveredByCurves I Z) (hZ : Z' ⊆ Z) : IsCoveredByCurves I Z' :=
  h.imp fun _ h => ⟨h.1, h.2.1, hZ.trans h.2.2⟩

theorem of_curve {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) : IsCoveredByCurves I (range c) :=
  ⟨{c}, countable_singleton c, by simpa using hc, by simp⟩

theorem iUnion {ι : Sort*} [Countable ι] {Z : ι → Set M} (h : ∀ i, IsCoveredByCurves I (Z i)) :
    IsCoveredByCurves I (⋃ i, Z i) := by
  choose S hS hc hZ using h
  refine ⟨⋃ i, S i, countable_iUnion hS, fun c hcS => ?_, iUnion_subset fun i => (hZ i).trans
    (biUnion_subset_biUnion_left (subset_iUnion S i))⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hcS
  exact hc i c hi

theorem union {Z' : Set M} (h : IsCoveredByCurves I Z) (h' : IsCoveredByCurves I Z') :
    IsCoveredByCurves I (Z ∪ Z') := by
  rw [union_eq_iUnion]
  exact iUnion (Bool.forall_bool.2 ⟨h', h⟩)

theorem image (h : IsCoveredByCurves I Z) {f : M → M} (hf : ContMDiff I I ∞ f) :
    IsCoveredByCurves I (f '' Z) := by
  obtain ⟨S, hS, hc, hZ⟩ := h
  refine ⟨(f ∘ ·) '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨c, hcS, rfl⟩
    exact hf.comp (hc c hcS)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hcS, t, rfl⟩ := mem_iUnion₂.1 (hZ hx)
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hcS, t, rfl⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Small parts of the manifold without the curves. -/
private theorem exists_mem_nhds (h : IsCoveredByCurves I Z) (hE : 3 ≤ finrank ℝ E) {O : Set M}
    (hO : IsOpen O) {x : M} (hx : x ∈ O) :
    ∃ N ∈ 𝓝 x, N ⊆ O ∧ IsPreconnected (N \ Z) ∧ (N \ Z).Nonempty := by
  obtain ⟨S, hS, hc, hZ⟩ := h
  obtain ⟨B, hB, hxB, hBO⟩ := exists_isConvexPart (I := I) hO hx
  set φ := extChartAt I x
  have := hS.to_subtype
  have h1 : ∀ c : S, IsOpen ((c : ℝ → M) ⁻¹' φ.source) := fun c =>
    (isOpen_extChartAt_source x).preimage (hc c c.2).continuous
  have h2 : ∀ c : S, DifferentiableOn ℝ (φ ∘ c) ((c : ℝ → M) ⁻¹' φ.source) := fun c =>
    ((contMDiffOn_extChartAt (n := ∞)).comp (hc c c.2).contMDiffOn fun t ht => by
      simpa [φ] using ht).contDiffOn.differentiableOn (by simp)
  have h3 : B ∩ φ.symm ⁻¹' Z ⊆ ⋃ c : S, (φ ∘ c) '' ((c : ℝ → M) ⁻¹' φ.source) := fun v hv => by
    obtain ⟨c, hcS, t, ht⟩ := mem_iUnion₂.1 (hZ hv.2)
    have h4 := hB.subset_target hv.1
    refine mem_iUnion.2 ⟨⟨c, hcS⟩, t, ?_, ?_⟩
    · show c t ∈ φ.source
      rw [ht]
      exact φ.map_target h4
    · show φ (c t) = v
      rw [ht, φ.right_inv h4]
  have h4 : chartPart I x B \ Z = φ.symm '' (B \ (B ∩ φ.symm ⁻¹' Z)) := by
    ext y
    constructor
    · rintro ⟨hy, hyZ⟩
      exact ⟨φ y, ⟨hy.2, fun h => hyZ (by simpa [φ.left_inv hy.1] using h.2)⟩, φ.left_inv hy.1⟩
    · rintro ⟨v, ⟨hv, hvZ⟩, rfl⟩
      have h5 := hB.subset_target hv
      refine ⟨⟨φ.map_target h5, ?_⟩, fun h => hvZ ⟨hv, h⟩⟩
      show φ (φ.symm v) ∈ B
      rwa [φ.right_inv h5]
  refine ⟨chartPart I x B, (isOpen_extChartAt_preimage' x hB.isOpen).mem_nhds hxB, hBO, ?_, ?_⟩
  · rw [h4]
    exact (isPreconnected_sdiff_of_subset_iUnion hE h1 h2 hB.isOpen hB.convex h3).image _
      ((continuousOn_extChartAt_symm x).mono fun v hv => hB.subset_target hv.1)
  · rw [h4]
    exact (nonempty_sdiff_of_subset_iUnion hE h1 h2 hB.isOpen ⟨_, hxB.2⟩ h3).image _

/-- **Curves do not fill open sets.** -/
theorem nonempty_sdiff (h : IsCoveredByCurves I Z) (hE : 3 ≤ finrank ℝ E) {O : Set M}
    (hO : IsOpen O) (hne : O.Nonempty) : (O \ Z).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨N, -, hN, -, hN'⟩ := h.exists_mem_nhds hE hO hx
  exact hN'.mono (sdiff_subset_sdiff_left hN)

/-- **Curves do not disconnect open sets.** -/
theorem isPreconnected_sdiff (h : IsCoveredByCurves I Z) (hE : 3 ≤ finrank ℝ E) {W : Set M}
    (hW : IsOpen W) (hWc : IsPreconnected W) : IsPreconnected (W \ Z) :=
  isPreconnected_sdiff_of_forall_exists hWc hW (fun _ hO hne => h.nonempty_sdiff hE hO hne)
    fun _ hx => (h.exists_mem_nhds hE hW hx).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end IsCoveredByCurves

end FurtherProofs.PropertyP
