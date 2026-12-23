import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Tiling
import Canon.Lemmas.Links3.Geometry.SimplicialFan

/-!
# Tilings of an open cone by cones over triangles

The proof about the faces of polyhedra works with tilings of an open cone of Euclidean 3-space by
the cones over triples of labelled vectors. The cones of a tiling and their faces form a simplicial
fan, and conversely.

## Main results

* `Published3.Links.ConeTiling.isConeTiling_iff`: the triples `T` tile `Ω` exactly when the cones
  over them and their faces form a simplicial fan with support `Ω`.
-/

open LowDimensionalTopology.Polyhedron PointedCone Topology

namespace Published3.Links.ConeTiling

variable {α : Type*} {v : α → EuclideanSpace ℝ (Fin 3)} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
  {T : Set (Finset α)}

/-- The cone over a finite set of labels is spanned by their vectors. -/
theorem mem_hull_image_iff {t : Finset α} {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ hull ℝ (v '' (t : Set α)) ↔ u ∈ coneHull v t := by
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun a => w a, fun a _ => (w a).2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun a => ⟨max (w a) 0, le_max_right _ _⟩, Finset.sum_congr rfl fun a ha => ?_⟩
    exact congrArg (· • v a) (max_eq_left (hw a ha))

/-- In a tiling two labels whose vectors span the same ray are equal. -/
theorem eq_of_sameRay (h : IsConeTiling v Ω T) {t t' : Finset α} (ht : t ∈ T) (ht' : t' ∈ T)
    {a b : α} (ha : a ∈ t) (hb : b ∈ t') (hab : SameRay ℝ (v a) (v b)) : a = b := by
  classical
  obtain ⟨r, hr, he⟩ := hab.exists_pos_left (h.vec_ne_zero ht ha) (h.vec_ne_zero ht' hb)
  by_contra hne
  have := h.coord_eq t ht t' ht' (fun x => if x = a then r else 0) (fun x => if x = b then 1 else 0)
    (fun x _ => ite_nonneg hr.le le_rfl) (fun x _ => ite_nonneg zero_le_one le_rfl)
    (by simpa [ite_smul, ha, hb] using he) a ha (by simpa using hr)
  simp [hne, hr.ne] at this

/-- The cones over two triangles of a tiling meet in the cone over the common vectors. -/
theorem hull_inf_hull_le (h : IsConeTiling v Ω T) {t t' : Finset α} (ht : t ∈ T) (ht' : t' ∈ T) :
    hull ℝ (v '' (t : Set α)) ⊓ hull ℝ (v '' (t' : Set α)) ≤
      hull ℝ (v '' (t : Set α) ∩ v '' (t' : Set α)) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨w, hw, rfl⟩ := mem_hull_image_iff.1 hx
  obtain ⟨w', hw', he⟩ := mem_hull_image_iff.1 hx'
  refine sum_mem fun a ha => ?_
  rcases (hw a ha).eq_or_lt with h0 | h0
  · rw [← h0, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ (⟨w a, hw a ha⟩ : {c : ℝ // 0 ≤ c}) (subset_hull
      ⟨⟨a, ha, rfl⟩, a, (h.coord_eq t ht t' ht' w w' hw hw' he a ha h0).1, rfl⟩)

/-- If the ray of a nonzero vector is a face of a cone, then it is the ray of one of the vectors
which span the cone. -/
theorem exists_sameRay {t : Finset α} {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (h : (hull ℝ {u}).IsFaceOf (hull ℝ (v '' (t : Set α)))) : ∃ b ∈ t, SameRay ℝ u (v b) := by
  obtain ⟨_, ⟨b, hb, rfl⟩, hub⟩ : (v '' (t : Set α) ∩ hull ℝ {u}).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h0 => hu ?_
    have h1 : u ∈ hull ℝ (v '' (t : Set α) ∩ hull ℝ {u}) := h.eq_hull.le (subset_hull rfl)
    rw [h0] at h1
    exact (Submodule.mem_bot _).1 (Submodule.span_empty.le h1)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hub
  have hc : (c : ℝ) • u = v b := hc
  exact ⟨b, hb, hc ▸ SameRay.sameRay_nonneg_smul_right u c.2⟩

/-- **Tilings and fans.** Triples of linearly independent vectors, with one label for each ray, tile
the open set `Ω` exactly when the cones over them and the faces of these cones form a simplicial fan
with support `Ω`. -/
theorem isConeTiling_iff : IsConeTiling v Ω T ↔
    IsOpen Ω ∧ (∀ t ∈ T, t.card = 3 ∧ LinearIndepOn ℝ v (t : Set α)) ∧
      (∀ t ∈ T, ∀ t' ∈ T, ∀ a ∈ t, ∀ b ∈ t', SameRay ℝ (v a) (v b) → a = b) ∧
      IsSimplicialFan {σ | ∃ t ∈ T, ∃ s ⊆ v '' (t : Set α), σ = hull ℝ s} Ω := by
  constructor
  · intro h
    refine ⟨h.isOpen, fun t ht => ⟨h.card_eq t ht, h.linearIndepOn t ht⟩,
      fun t ht t' ht' a ha b hb => eq_of_sameRay h ht ht' ha hb, ?_⟩
    have := isSimplicialFan_of_hull_inf_hull (T := (fun t : Finset α => v '' (t : Set α)) '' T)
      (U := Ω) (by rintro _ ⟨t, -, rfl⟩; exact t.finite_toSet.image v)
      (by rintro _ ⟨t, ht, rfl⟩; exact (h.linearIndepOn t ht).id_image)
      (by rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩; exact hull_inf_hull_le h ht ht')
      (fun x => by
        simp only [Set.exists_mem_image, mem_hull_image_iff]
        exact ⟨fun hx => ⟨fun h0 => h.zero_notMem (h0 ▸ hx), h.exists_mem_coneHull x hx⟩,
          fun ⟨h0, t, ht, hx⟩ => h.mem_of_mem_coneHull ht hx h0⟩)
      (fun x hx => by
        obtain ⟨V, hV, hf⟩ := h.locally_finite x hx
        refine ⟨V, hV, (hf.image fun t : Finset α => v '' (t : Set α)).subset ?_⟩
        rintro _ ⟨⟨t, ht, rfl⟩, y, hy, hyV⟩
        exact ⟨t, ⟨ht, y, mem_hull_image_iff.1 hy, hyV⟩, rfl⟩)
    simpa only [Set.exists_mem_image] using this
  · rintro ⟨hΩ, hT, hlab, h⟩
    have hmem : ∀ t ∈ T, hull ℝ (v '' (t : Set α)) ∈
        {σ | ∃ t ∈ T, ∃ s ⊆ v '' (t : Set α), σ = hull ℝ s} :=
      fun t ht => ⟨t, ht, _, subset_rfl, rfl⟩
    have hray : ∀ t ∈ T, ∀ a ∈ t, (hull ℝ {v a}).IsFaceOf (hull ℝ (v '' (t : Set α))) :=
      fun t ht a ha => isFaceOf_hull (hT t ht).2.id_image
        (Set.singleton_subset_iff.2 ⟨a, ha, rfl⟩)
    have hface : ∀ t ∈ T, ∀ t' ∈ T, ∀ a ∈ t,
        (hull ℝ {v a}).IsFaceOf (hull ℝ (v '' (t' : Set α))) → a ∈ t' := by
      intro t ht t' ht' a ha hf
      obtain ⟨b, hb, hab⟩ := exists_sameRay ((hT t ht).2.ne_zero (by simpa using ha)) hf
      exact hlab t ht t' ht' a ha b hb hab ▸ hb
    refine ⟨hΩ, fun h0 => ((h.mem_iff 0).1 h0).1 rfl, fun t ht => (hT t ht).1,
      fun t ht => (hT t ht).2, fun t ht x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · by_cases h0 : x = 0
      · exact .inl h0
      · exact .inr ((h.mem_iff x).2 ⟨h0, _, hmem t ht, mem_hull_image_iff.2 hx⟩)
    · obtain ⟨-, _, ⟨t, ht, s, hs, rfl⟩, hxs⟩ := (h.mem_iff x).1 hx
      exact ⟨t, ht, mem_hull_image_iff.1 (Submodule.span_mono hs hxs)⟩
    · obtain ⟨V, hV, hf⟩ := h.locallyFinite x hx
      refine ⟨V, hV, Set.Finite.of_finite_image (f := fun t : Finset α => hull ℝ (v '' (t : Set α)))
        (hf.subset ?_) ?_⟩
      · rintro _ ⟨t, ⟨ht, y, hy, hyV⟩, rfl⟩
        exact ⟨hmem t ht, y, mem_hull_image_iff.2 hy, hyV⟩
      · intro t ht t' ht' he
        have he : hull ℝ (v '' (t : Set α)) = hull ℝ (v '' (t' : Set α)) := he
        exact Finset.Subset.antisymm
          (fun a ha => hface t ht.1 t' ht'.1 a ha (he ▸ hray t ht.1 a ha))
          fun a ha => hface t' ht'.1 t ht.1 a ha (he ▸ hray t' ht'.1 a ha)
    · classical
      intro t ht t' ht' w w' hw hw' he
      have hin : ∀ a ∈ t, 0 < w a → a ∈ t' := by
        intro a ha h0
        have h1 := h.isFaceOf_inf _ (hmem t ht) _ (hmem t' ht')
        have h2 := h.isFaceOf_inf _ (hmem t' ht') _ (hmem t ht)
        rw [inf_comm] at h2
        have h3 : ∑ b : t, w b • v b ∈
            hull ℝ (v '' (t : Set α)) ⊓ hull ℝ (v '' (t' : Set α)) := by
          rw [Finset.sum_coe_sort t fun b => w b • v b]
          exact ⟨mem_hull_image_iff.2 ⟨w, hw, rfl⟩, mem_hull_image_iff.2 ⟨w', hw', he⟩⟩
        have h4 := h1.mem_of_sum_smul_mem (f := fun b : t => v b) (c := fun b => w b)
          (fun b => subset_hull ⟨b, b.2, rfl⟩) (fun b => hw b b.2) h3 ⟨a, ha⟩ h0
        exact hface t ht t' ht' a ha (((IsFaceOf.isFaceOf_iff_le (hray t ht a ha) h1).2
          (Submodule.span_le.2 (Set.singleton_subset_iff.2 h4))).trans h2)
      have hsum : ∑ a ∈ t', ((if a ∈ t then w a else 0) - w' a) • v a = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_mem, ← he]
        rw [sub_eq_zero]
        refine Finset.sum_subset Finset.inter_subset_right fun a ha hat => ?_
        have : w a = 0 := by
          by_contra h0
          exact hat (Finset.mem_inter.2 ⟨hin a ha ((hw a ha).lt_of_ne' h0), ha⟩)
        rw [this, zero_smul]
      intro a ha h0
      have := linearIndepOn_finset_iff.1 (hT t' ht').2 _ hsum a (hin a ha h0)
      rw [if_pos ha, sub_eq_zero] at this
      exact ⟨hin a ha h0, this.symm⟩

end Published3.Links.ConeTiling
