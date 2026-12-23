import Canon.TopManifold.Submanifold

/-!
# The two sides of a hypersurface near a point

Near each of its points a proper submanifold of codimension one has two connected sides. So a
labelling of the complement that is locally constant and a function that vanishes on the
submanifold only, if both take two values near the point, single out the same sides.

## Main results

* `Published2.Links.Sutured.exists_sides`
* `Published2.Links.Sutured.exists_sign_eq`
-/

open Set Filter Topology TopManifold

namespace Published2.Links.Sutured

variable {m : ℕ} {M : Type*} [TopologicalSpace M] {S : Set M} {x : M}

/-- In a chart with values in a convex part of Euclidean space that carries the set to a coordinate
hyperplane, the set has two connected sides near a point. -/
theorem exists_sides_of_chart {H : Type*} [TopologicalSpace H]
    {ι : H → EuclideanSpace ℝ (Fin (m + 1))} (hι : IsInducing ι) (hc : Convex ℝ (range ι))
    (Φ : OpenPartialHomeomorph M H) (hx : x ∈ Φ.source)
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ ι ⁻¹' coordPlane (m + 1) m) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ A B : Set M, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B ⊆ U \ S ∧ A ∪ B ∪ S ∈ 𝓝 x := by
  have hV : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (Φ x) := by
    refine inter_mem (Φ.open_target.mem_nhds (Φ.map_source hx)) ?_
    exact (Φ.continuousAt_symm (Φ.map_source hx)).preimage_mem_nhds (by rwa [Φ.left_inv hx])
  rw [hι.nhds_eq_comap] at hV
  obtain ⟨r, hr, hrV⟩ := (Metric.nhds_basis_ball.comap ι).mem_iff.1 hV
  set W := ι ⁻¹' Metric.ball (ι (Φ x)) r
  have hplane : ∀ z ∈ W, (Φ.symm z ∈ S ↔ ι z (Fin.last m) = 0) := fun z hz => by
    have hzt := (hrV hz).1
    have h1 : Φ.symm z ∈ S ↔ z ∈ Φ '' (Φ.source ∩ S) := by
      refine ⟨fun h => ⟨Φ.symm z, ⟨Φ.map_target hzt, h⟩, Φ.right_inv hzt⟩, ?_⟩
      rintro ⟨y, ⟨hy, hyS⟩, rfl⟩
      rwa [Φ.left_inv hy]
    rw [h1, hΦ]
    refine ⟨fun h => h.2 _ (by simp), fun h => ⟨hzt, fun i hi => ?_⟩⟩
    rwa [show i = Fin.last m from le_antisymm (Fin.le_last i) (Fin.le_def.2 (by simpa using hi))]
  have hconn : ∀ P : Set (EuclideanSpace ℝ (Fin (m + 1))), Convex ℝ P →
      IsPreconnected (Φ.symm '' (W ∩ ι ⁻¹' P)) := fun P hP => by
    refine IsPreconnected.image ?_ _ (Φ.continuousOn_symm.mono fun z hz => (hrV hz.1).1)
    rw [← hι.isPreconnected_image, ← preimage_inter, image_preimage_eq_inter_range]
    exact (((convex_ball _ _).inter hP).inter hc).isPreconnected
  have hlin : IsLinearMap ℝ fun y : EuclideanSpace ℝ (Fin (m + 1)) => y (Fin.last m) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨_, _, hconn {y | 0 < y (Fin.last m)} (convex_halfSpace_gt hlin 0),
    hconn {y | y (Fin.last m) < 0} (convex_halfSpace_lt hlin 0), ?_, ?_⟩
  · rintro y (⟨z, ⟨hz, hz'⟩, rfl⟩ | ⟨z, ⟨hz, hz'⟩, rfl⟩)
    · exact ⟨(hrV hz).2, fun h => hz'.ne' ((hplane z hz).1 h)⟩
    · exact ⟨(hrV hz).2, fun h => hz'.ne ((hplane z hz).1 h)⟩
  · have hW : W ∈ 𝓝 (Φ x) := by
      rw [hι.nhds_eq_comap]
      exact preimage_mem_comap (Metric.ball_mem_nhds _ hr)
    filter_upwards [Φ.open_source.mem_nhds hx, (Φ.continuousAt hx).preimage_mem_nhds hW]
      with y hy hyW
    obtain h | h | h := lt_trichotomy (ι (Φ y) (Fin.last m)) 0
    · exact Or.inl (Or.inr ⟨Φ y, ⟨hyW, h⟩, Φ.left_inv hy⟩)
    · exact Or.inr (by rw [← Φ.left_inv hy]; exact (hplane _ hyW).2 h)
    · exact Or.inl (Or.inl ⟨Φ y, ⟨hyW, h⟩, Φ.left_inv hy⟩)

/-- **A hypersurface has two sides near a point**: inside any neighbourhood of the point there are
two connected sets that fill a neighbourhood up to the hypersurface. -/
theorem exists_sides (hS : IsProperSubmanifold (m + 1) m S) (hx : x ∈ S) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ A B : Set M, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B ⊆ U \ S ∧ A ∪ B ∪ S ∈ 𝓝 x := by
  obtain ⟨Φ, hxΦ, hΦ⟩ | ⟨-, Φ, hxΦ, -, hΦ⟩ := hS.2.2 x hx
  · exact exists_sides_of_chart (ι := id) IsInducing.id (by simp [convex_univ]) Φ hxΦ hΦ hU
  · refine exists_sides_of_chart (ι := Subtype.val) IsInducing.subtypeVal ?_ Φ hxΦ hΦ hU
    refine (congrArg (Convex ℝ) (range_euclideanHalfSpace (m + 1))).mpr ?_
    exact convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

/-- A function that is continuous on two connected sets, has no zero there and takes both signs has
one sign on the first set and the other on the second. -/
theorem exists_forall_pos_forall_neg {A B : Set M} (hA : IsPreconnected A) (hB : IsPreconnected B)
    {f : M → ℝ} (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) (h0 : ∀ y ∈ A ∪ B, f y ≠ 0)
    (hp : ∃ y ∈ A ∪ B, 0 < f y) (hn : ∃ y ∈ A ∪ B, f y < 0) :
    ∃ ε : ℝ, (∀ y ∈ A, 0 < ε * f y) ∧ ∀ y ∈ B, ε * f y < 0 := by
  have key : ∀ {P : Set M}, IsPreconnected P → ContinuousOn f P → P ⊆ A ∪ B →
      (∀ y ∈ P, 0 < f y) ∨ ∀ y ∈ P, f y < 0 := fun hP hf hsub => by
    by_contra! h
    obtain ⟨⟨y, hy, hfy⟩, z, hz, hfz⟩ := h
    obtain ⟨w, hw, hw0⟩ := hP.intermediate_value hy hz hf ⟨hfy, hfz⟩
    exact h0 w (hsub hw) hw0
  obtain ⟨c, hc, hc'⟩ := hp
  obtain ⟨d, hd, hd'⟩ := hn
  obtain h1 | h1 := key hA hfA subset_union_left <;> obtain h2 | h2 := key hB hfB subset_union_right
  · exact absurd hd' (hd.elim (h1 d) (h2 d)).not_gt
  · exact ⟨1, by simpa using h1, by simpa using h2⟩
  · exact ⟨-1, by simpa using h1, by simpa using h2⟩
  · exact absurd hc' (hc.elim (h1 c) (h2 c)).not_gt

/-- A labelling of the complement of a hypersurface that is locally constant and a function that
vanishes near the point on the hypersurface only have, up to one factor, the same signs near a point
where both take both signs. -/
theorem exists_sign_eq (hS : IsProperSubmanifold (m + 1) m S) (hx : x ∈ S) {σ f : M → ℝ}
    (hσ : ∀ y ∉ S, σ y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, σ z = σ y) (hf : Continuous f)
    (h0 : ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ S) (hσp : ∃ᶠ y in 𝓝[Sᶜ] x, 0 < σ y)
    (hσn : ∃ᶠ y in 𝓝[Sᶜ] x, σ y < 0) (hfp : ∃ᶠ y in 𝓝[Sᶜ] x, 0 < f y)
    (hfn : ∃ᶠ y in 𝓝[Sᶜ] x, f y < 0) :
    ∃ ε : ℝ, ∀ᶠ y in 𝓝 x, y ∉ S → 0 < σ y * (ε * f y) := by
  obtain ⟨A, B, hA, hB, hsub, hnhds⟩ := exists_sides hS hx h0
  have hcont : ContinuousOn σ (A ∪ B) := fun y hy =>
    (continuousAt_const.congr ((hσ y (hsub hy).2).2.mono fun _ h => h.symm)).continuousWithinAt
  have hex : ∀ {p : M → Prop}, (∃ᶠ y in 𝓝[Sᶜ] x, p y) → ∃ y ∈ A ∪ B, p y := fun h => by
    obtain ⟨y, hy, hyS, hyA⟩ := (h.and_eventually
      (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds hnhds))).exists
    exact ⟨y, hyA.resolve_right hyS, hy⟩
  obtain ⟨ε₁, hp₁, hn₁⟩ := exists_forall_pos_forall_neg hA hB (hcont.mono subset_union_left)
    (hcont.mono subset_union_right) (fun y hy => (hσ y (hsub hy).2).1) (hex hσp) (hex hσn)
  obtain ⟨ε₂, hp₂, hn₂⟩ := exists_forall_pos_forall_neg hA hB hf.continuousOn hf.continuousOn
    (fun y hy h => (hsub hy).2 ((hsub hy).1 h)) (hex hfp) (hex hfn)
  refine ⟨ε₁ * ε₂, ?_⟩
  filter_upwards [hnhds] with y hy hyS
  rw [mul_assoc ε₁, mul_left_comm, ← mul_assoc]
  exact (hy.resolve_right hyS).elim (fun h => mul_pos (hp₁ y h) (hp₂ y h))
    fun h => mul_pos_of_neg_of_neg (hn₁ y h) (hn₂ y h)

end Published2.Links.Sutured
