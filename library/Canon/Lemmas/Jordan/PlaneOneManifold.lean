/-
Compact one-manifolds in the plane.
-/
import Canon.Lemmas.Jordan.HalfEdges
import Canon.Lemmas.Topology.OneManifold.ShortArcs

/-!
# Compact one-manifolds in the plane

A compact set in the plane is a one-manifold with the boundary points `B` when each of its other
points is inside a short arc of the set, and each point of `B` is the end of such an arc. Then the
set consists of finitely many disjoint Jordan curves and arcs, whose ends are the points of `B`.

## Main results

* `Jordan.isOneManifold`, `Jordan.exists_components`
-/

open Set Topology

namespace Jordan

variable {Z B : Set ℂ}

/-- Short arcs in the plane make `Z` a one-manifold with the boundary points `B`. -/
theorem isOneManifold
    (h₁ : ∀ x ∈ Z \ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = x ∧
      MapsTo g (Icc (-1) 1) (Z \ B) ∧ ∃ U, IsOpen U ∧ Z ∩ U = g '' Ioo (-1) 1)
    (h₂ : ∀ x ∈ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = x ∧
      MapsTo g (Ioc 0 1) (Z \ B) ∧ ∃ U, IsOpen U ∧ Z ∩ U = g '' Ico 0 1) :
    IsOneManifold ((↑) ⁻¹' B : Set Z) := by
  have hlift {S T : Set ℝ} {g : ℝ → ℂ} (hST : S ⊆ T) (x : Z) (hc : ContinuousOn g T)
      (hi : InjOn g T) (hm : MapsTo g T Z) (hU : ∃ U, IsOpen U ∧ Z ∩ U = g '' S) :
      ∃ k : ℝ → Z, (∀ t ∈ T, (k t : ℂ) = g t) ∧ ContinuousOn k T ∧ InjOn k T ∧ IsOpen (k '' S) := by
    have : Nonempty Z := ⟨x⟩
    choose! k hk using fun t (ht : t ∈ T) => (⟨⟨g t, hm ht⟩, rfl⟩ : ∃ k : Z, (k : ℂ) = g t)
    refine ⟨k, hk, IsInducing.subtypeVal.continuousOn_iff.2 (hc.congr hk),
      fun s hs t ht e => hi hs ht (by rw [← hk s hs, ← hk t ht, e]), ?_⟩
    obtain ⟨U, hU, hg⟩ := hU
    rw [← Subtype.val_injective.preimage_image (k '' S), image_image,
      image_congr fun t ht => hk t (hST ht), ← hg, Subtype.preimage_coe_self_inter]
    exact hU.preimage continuous_subtype_val
  refine .of_arcs (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨g, hc, hi, h0, hm, hU⟩ := h₁ x ⟨x.2, hx⟩
    obtain ⟨k, hk, hkc, hki, hkU⟩ :=
      hlift Ioo_subset_Icc_self x hc hi (fun t ht => (hm ht).1) hU
    refine ⟨k, hkc, hki, Subtype.ext ((hk 0 (by norm_num)).trans h0), fun t ht h => ?_, hkU⟩
    exact (hm (Ioo_subset_Icc_self ht)).2 (hk t (Ioo_subset_Icc_self ht) ▸ h)
  · obtain ⟨g, hc, hi, h0, hm, hU⟩ := h₂ x hx
    obtain ⟨k, hk, hkc, hki, hkU⟩ := hlift Ico_subset_Icc_self x hc hi (fun t ht => by
      rcases ht.1.eq_or_lt with rfl | h
      exacts [h0 ▸ x.2, (hm ⟨h, ht.2⟩).1]) hU
    refine ⟨k, hkc, hki, Subtype.ext ((hk 0 (by norm_num)).trans h0), fun t ht h => ?_, hkU⟩
    exact (hm (Ioo_subset_Ioc_self ht)).2 (hk t (Ioo_subset_Icc_self ht) ▸ h)

/-- **Compact one-manifolds in the plane** consist of finitely many disjoint Jordan curves and arcs,
and the ends of the arcs are the boundary points. -/
theorem exists_components (hZ : IsCompact Z)
    (h₁ : ∀ x ∈ Z \ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = x ∧
      MapsTo g (Icc (-1) 1) (Z \ B) ∧ ∃ U, IsOpen U ∧ Z ∩ U = g '' Ioo (-1) 1)
    (h₂ : ∀ x ∈ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = x ∧
      MapsTo g (Ioc 0 1) (Z \ B) ∧ ∃ U, IsOpen U ∧ Z ∩ U = g '' Ico 0 1) :
    ∃ 𝒜 : Set (Set ℂ), 𝒜.Finite ∧ 𝒜.PairwiseDisjoint id ∧ ⋃₀ 𝒜 = Z ∧
      ∀ A ∈ 𝒜, IsJordanCurve A ∧ Disjoint A B ∨
        ∃ x ∈ B, ∃ y ∈ B, IsArc A x y ∧ A ∩ B ⊆ {x, y} := by
  have hM := isOneManifold h₁ h₂
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ
  refine ⟨(Subtype.val '' ·) '' range (connectedComponent : Z → Set Z),
    hM.finite_components.image _, ?_, Subset.antisymm ?_ fun z hz => ?_, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    obtain rfl := Subtype.val_injective e
    exact hne (by rw [connectedComponent_eq hz, connectedComponent_eq hw])
  · rintro _ ⟨_, ⟨_, -, rfl⟩, z, -, rfl⟩
    exact z.2
  · exact ⟨_, ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩, ⟨z, hz⟩, mem_connectedComponent, rfl⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    by_cases hx : ∃ y ∈ connectedComponent x, (y : ℂ) ∈ B
    · obtain ⟨e, hc, hi, hex, he⟩ := hM.exists_param hx
      refine Or.inr ⟨e 0, (he 0 (by simp)).2 (.inl rfl), e 1, (he 1 (by simp)).2 (.inr rfl), ?_, ?_⟩
      · have := (IsArc.of_Icc one_pos hc hi).image (f := (Subtype.val : Z → ℂ))
          continuous_subtype_val.continuousOn Subtype.val_injective.injOn
        rwa [hex] at this
      · rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
        rw [← hex] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        rcases (he t ht).1 hz' with rfl | rfl
        exacts [.inl rfl, .inr rfl]
    · push Not at hx
      obtain ⟨γ, hγ, hγi, hγr⟩ := hM.isJordanCurve hx
      refine Or.inl ⟨⟨Subtype.val ∘ γ, continuous_subtype_val.comp hγ,
        Subtype.val_injective.comp hγi, by rw [range_comp, hγr]⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨z, hz, rfl⟩ hz'
      exact hx z hz hz'

end Jordan
