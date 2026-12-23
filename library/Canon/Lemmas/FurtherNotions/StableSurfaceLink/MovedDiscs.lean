/-
Two pairs of smooth discs in a surface are moved apart.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Disc

/-!
# Moving smooth discs apart

Two disjoint smooth discs of a surface are pushed into small neighbourhoods of two of their points
by a diffeomorphism that fixes a given closed set off the discs.  So two pairs of disjoint discs
become disjoint from one another.

## Main results

* `exists_shrink_pair`: two disjoint discs are made small at the same time.
* `exists_separate`: two pairs of discs are made disjoint from one another.
-/

open Set Module
open scoped Manifold ContDiff Topology
open Virtual

noncomputable section

namespace FurtherNotions.StableSurfaceLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two disjoint smooth discs are made small at the same time. -/
theorem exists_shrink_pair [T2Space M] (hE : finrank ℝ E = 2) {D₁ D₂ K V₁ V₂ : Set M}
    (h₁ : IsSmoothDisc I D₁) (h₂ : IsSmoothDisc I D₂) (h : Disjoint D₁ D₂) (hK : IsClosed K)
    (hDK : Disjoint (D₁ ∪ D₂) K) {p₁ p₂ : M} (hp₁ : p₁ ∈ D₁) (hp₂ : p₂ ∈ D₂) (hV₁ : IsOpen V₁)
    (hV₂ : IsOpen V₂) (hpV₁ : p₁ ∈ V₁) (hpV₂ : p₂ ∈ V₂) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ o : Manifold.Orientation I M, o.Preserves o φ) ∧
      (∀ x ∈ K, φ x = x) ∧ φ '' D₁ ⊆ V₁ ∧ φ '' D₂ ⊆ V₂ := by
  have hc : ∀ {D : Set M}, IsSmoothDisc I D → IsCompact D := by
    rintro _ ⟨d, hd, -, -, rfl⟩
    exact (isCompact_closedBall _ _).image hd.continuous
  rw [disjoint_union_left] at hDK
  obtain ⟨φ, hφo, hφ, hφV⟩ := exists_diffeomorph_image_subset hE h₁ (hK.union (hc h₂).isClosed)
    (disjoint_union_right.2 ⟨hDK.1, h⟩) hV₁ hp₁ hpV₁
  have hφ₂ : ∀ x ∈ D₂, φ x = x := fun x hx => hφ x (Or.inr hx)
  have hdisj : Disjoint D₂ (φ '' D₁) := by
    rw [disjoint_left]
    rintro x hx ⟨y, hy, e⟩
    rw [← hφ₂ x hx] at e
    exact disjoint_left.1 h hy (φ.injective e ▸ hx)
  obtain ⟨ψ, hψo, hψ, hψV⟩ := exists_diffeomorph_image_subset hE h₂
    (hK.union ((hc h₁).image φ.continuous).isClosed) (disjoint_union_right.2 ⟨hDK.2, hdisj⟩)
    hV₂ hp₂ hpV₂
  refine ⟨φ.trans ψ, fun o => (hφo o).diffeomorph_trans (hψo o), fun x hx => ?_, ?_, ?_⟩
  · exact (congrArg ψ (hφ x (Or.inl hx))).trans (hψ x (Or.inl hx))
  · rintro _ ⟨x, hx, rfl⟩
    exact (hψ (φ x) (Or.inr ⟨x, hx, rfl⟩)).symm ▸ hφV ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hψV ⟨x, hx, (congrArg ψ (hφ₂ x hx)).symm⟩

/-- Two pairs of disjoint smooth discs off a closed set become disjoint from one another after
diffeomorphisms which fix the points of this set. -/
theorem exists_separate [T2Space M] (hE : finrank ℝ E = 2) {D₁ D₂ D₁' D₂' K : Set M}
    (h₁ : IsSmoothDisc I D₁) (h₂ : IsSmoothDisc I D₂) (h : Disjoint D₁ D₂)
    (h₁' : IsSmoothDisc I D₁') (h₂' : IsSmoothDisc I D₂') (h' : Disjoint D₁' D₂')
    (hK : IsClosed K) (hDK : Disjoint (D₁ ∪ D₂) K) (hDK' : Disjoint (D₁' ∪ D₂') K) :
    ∃ φ ψ : M ≃ₘ⟮I, I⟯ M, (∀ o : Manifold.Orientation I M, o.Preserves o φ) ∧
      (∀ o : Manifold.Orientation I M, o.Preserves o ψ) ∧ (∀ x ∈ K, φ x = x) ∧
      (∀ x ∈ K, ψ x = x) ∧ Disjoint (φ '' (D₁ ∪ D₂)) (ψ '' (D₁' ∪ D₂')) := by
  have hinf : ∀ {D : Set M}, IsSmoothDisc I D → D.Infinite := by
    rintro _ ⟨d, -, hd, -, rfl⟩
    exact (infinite_of_mem_nhds 0 (Metric.closedBall_mem_nhds _ one_pos)).image hd.injOn
  obtain ⟨p₁, hp₁⟩ := (hinf h₁).nonempty
  obtain ⟨p₂, hp₂⟩ := (hinf h₂).nonempty
  obtain ⟨q₁, hq₁, hq₁'⟩ := (hinf h₁').exists_notMem_finite (Set.toFinite {p₁, p₂})
  obtain ⟨q₂, hq₂, hq₂'⟩ := (hinf h₂').exists_notMem_finite (Set.toFinite {p₁, p₂})
  obtain ⟨V, V', hV, hV', hpV, hqV, hVV⟩ := SeparatedNhds.of_isCompact_isCompact
    (Set.toFinite {p₁, p₂}).isCompact (Set.toFinite {q₁, q₂}).isCompact (by
      rw [disjoint_right]
      rintro x (rfl | rfl)
      exacts [hq₁', hq₂'])
  obtain ⟨φ, hφo, hφ, hφ₁, hφ₂⟩ := exists_shrink_pair hE h₁ h₂ h hK hDK hp₁ hp₂ hV hV
    (hpV (Or.inl rfl)) (hpV (Or.inr rfl))
  obtain ⟨ψ, hψo, hψ, hψ₁, hψ₂⟩ := exists_shrink_pair hE h₁' h₂' h' hK hDK' hq₁ hq₂ hV' hV'
    (hqV (Or.inl rfl)) (hqV (Or.inr rfl))
  refine ⟨φ, ψ, hφo, hψo, hφ, hψ, hVV.mono ?_ ?_⟩
  · rw [image_union]
    exact union_subset hφ₁ hφ₂
  · rw [image_union]
    exact union_subset hψ₁ hψ₂

end FurtherNotions.StableSurfaceLink

end
