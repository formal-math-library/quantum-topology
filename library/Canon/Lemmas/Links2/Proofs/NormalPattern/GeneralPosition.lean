import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Transversal
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex
import Canon.Published2.GeneralPosition

/-!
# Triangles in general position to a complex of tetrahedra

For a set of triangles and a complex of tetrahedra in space the proofs ask that no vertex of either
lies on a triangle of the other, that no two edges meet, and that the boundary of the set misses the
tetrahedra.  The first three conditions are the official general position of the two complexes.

## Main results

* `Published2.Links.NormalPattern.isGeneric_iff`.
-/

open Finset Module Canon.PLDisc Canon.TriangleSurface Canon.DiscPattern

noncomputable section

namespace Published2.Links.NormalPattern

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V} {x : V → E} [DecidableEq E]
  {T : Finset (Finset E)}

/-- The simplicial complex of the faces of a placed complex of tetrahedra. -/
def placedComplex (hK : K.IsEmbeddedAt x) : Geometry.SimplicialComplex ℝ E where
  faces := {s | ∃ f : Finset V, f.Nonempty ∧ (∃ t ∈ K.tets, f ⊆ t) ∧ f.image x = s}
  isRelLowerSet_faces := by
    rintro _ ⟨f, hf, ⟨t, ht, hft⟩, rfl⟩
    refine ⟨hf.image x, fun u hu hne => ?_⟩
    obtain ⟨g, hg, rfl⟩ := subset_image_iff.1 hu
    exact ⟨g, image_nonempty.1 hne, ⟨t, ht, hg.trans hft⟩, rfl⟩
  indep := by
    rintro _ ⟨f, hf, ⟨t, ht, hft⟩, rfl⟩
    have h := (hK.affineIndependent ht).range
    refine h.mono ?_
    rintro _ hy
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    exact ⟨⟨v, hft hv⟩, rfl⟩
  inter_subset_convexHull := by
    rintro _ _ ⟨f, hf, ⟨t, ht, hft⟩, rfl⟩ ⟨g, hg, ⟨u, hu, hgu⟩, rfl⟩
    rw [coe_image, coe_image]
    refine (hK.convexHull_inter ht hu hft hgu).trans (convexHull_mono ?_)
    rw [coe_inter]
    exact Set.image_inter_subset x _ _

omit [DecidableEq E] in
/-- The directions of a part of a simplex are directions of the simplex. -/
theorem vectorSpan_le {A : Set E} {u : Finset E} (hA : A ⊆ convexHull ℝ (u : Set E)) :
    vectorSpan ℝ A ≤ vectorSpan ℝ (u : Set E) := by
  refine (vectorSpan_mono ℝ hA).trans ?_
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- The dimension of a simplex is less than the number of its vertices. -/
theorem finrank_vectorSpan_add_one_le {u : Finset E} (hu : u.Nonempty) :
    finrank ℝ (vectorSpan ℝ (u : Set E)) + 1 ≤ u.card := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.2 hu)
  have h := finrank_vectorSpan_image_finset_le ℝ id u hn
  rw [image_id] at h
  omega

/-- The part of a simplex in a plane that does not contain it has smaller dimension. -/
theorem finrank_vectorSpan_add_two_le {A : Set E} {u : Finset E}
    (hA : A ⊆ convexHull ℝ (u : Set E)) (hne : A.Nonempty) {ℓ : E →ᴬ[ℝ] ℝ} (h0 : ∀ y ∈ A, ℓ y = 0)
    (hu : ∃ v ∈ u, ℓ v ≠ 0) : finrank ℝ (vectorSpan ℝ A) + 2 ≤ u.card := by
  obtain ⟨v, hv, hv0⟩ := hu
  obtain ⟨z, hz⟩ := hne
  have hlt : vectorSpan ℝ A < vectorSpan ℝ (u : Set E) := by
    refine (vectorSpan_le hA).lt_of_ne fun he => hv0 ?_
    have h1 : v -ᵥ z ∈ vectorSpan ℝ A := he ▸
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (subset_affineSpan ℝ _ hv)
        (convexHull_subset_affineSpan _ (hA hz))
    have h2 : vectorSpan ℝ A ≤ LinearMap.ker (ℓ : E →ᵃ[ℝ] ℝ).linear := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, hp, q, hq, rfl⟩
      refine LinearMap.mem_ker.2 (((ℓ : E →ᵃ[ℝ] ℝ).linearMap_vsub p q).trans ?_)
      exact (congrArg₂ (· - ·) (h0 p hp) (h0 q hq)).trans (sub_self 0)
    have h3 := (((ℓ : E →ᵃ[ℝ] ℝ).linearMap_vsub v z).symm.trans (LinearMap.mem_ker.1 (h2 h1)))
    exact (sub_eq_zero.1 h3).trans (h0 z hz)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := finrank_vectorSpan_add_one_le ⟨v, hv⟩
  omega

/-- **General position.**  Embedded triangles are generic to an embedded complex of tetrahedra, in
the sense of the proofs, exactly when the two complexes are officially in general position and the
boundary edges of the triangles miss the tetrahedra. -/
theorem isGeneric_iff (hK : K.IsEmbeddedAt x) (hT : IsEmbedded T id) : IsGeneric K x T ↔
    GeneralPosition.OfComplexes (placedComplex hK) hT.complex ∧
      ∀ s ∈ K.tets, ∀ d ∈ boundary T,
        Disjoint (convexHull ℝ (x '' (s : Set V))) (convexHull ℝ (d : Set E)) := by
  have h3 : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  constructor
  · refine fun h => ⟨?_, h.rim_disjoint⟩
    rintro _ ⟨f, hf, ⟨t, ht, hft⟩, rfl⟩ u ⟨hu, r, hr, hur⟩ hne
    have hcf : (f.image x).card = f.card := card_image_of_injOn fun v hv w hw e =>
      congrArg Subtype.val ((hK.affineIndependent ht).injective (a₁ := ⟨v, hft hv⟩)
        (a₂ := ⟨w, hft hw⟩) e)
    rw [coe_image] at hne ⊢
    rw [hcf, h3]
    have hf4 : f.card ≤ 4 := (card_le_card hft).trans (K.card_of_mem t ht).le
    have hu3 : u.card ≤ 3 := (card_le_card hur).trans (hT.card_eq r hr).le
    have hf0 := card_pos.2 hf
    have hu0 := card_pos.2 hu
    obtain ⟨z, hzf, hzu⟩ := id hne
    have hu1 : u.card = 1 → f.card = 4 := fun hu1 => by
      by_contra hf
      obtain ⟨v, rfl⟩ := card_eq_one.1 hu1
      obtain ⟨F, hfF, hFt, hF⟩ := exists_subsuperset_card_eq hft (show f.card ≤ 3 by omega)
        (by rw [K.card_of_mem t ht]; norm_num)
      obtain rfl : z = v := by simpa using hzu
      exact h.notMem_triangle F (K.mem_triangles.2 ⟨t, ht, hFt, hF⟩) z
        (mem_vertices.2 ⟨r, hr, by simpa using hur⟩)
        (convexHull_mono (Set.image_mono (coe_subset.2 hfF)) hzf)
    obtain hf1 | hf2 | hf3 | hf4 : f.card = 1 ∨ f.card = 2 ∨ f.card = 3 ∨ f.card = 4 := by omega
    · obtain ⟨a, rfl⟩ := card_eq_one.1 hf1
      obtain rfl : z = x a := by simpa using hzf
      exact absurd (mem_support.2 ⟨r, hr, convexHull_mono (coe_subset.2 hur) hzu⟩)
        (h.vertex_notMem t ht a (by simpa using hft))
    · have he := K.mem_edges.2 ⟨t, ht, hft, hf2⟩
      obtain hu2 | hu2 : u.card = 2 ∨ u.card = 3 := by omega
      · exact absurd hzu (Set.disjoint_left.1 (h.edge_disjoint f he u
          (mem_edges.2 ⟨hu2, r, hr, hur⟩)) hzf)
      · obtain rfl := eq_of_subset_of_card_le hur (by rw [hT.card_eq r hr, hu2])
        rw [vectorSpan_of_subsingleton ℝ fun p hp q hq =>
          h.eq_of_mem_edge hT he hr hp.2 hq.2 hp.1 hq.1, finrank_bot]
        omega
    · obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.2 ⟨hft, by rw [hf3, K.card_of_mem t ht]⟩
      have hat := mem_insert_self a f
      have hzF : z ∈ convexHull ℝ (x '' (((insert a f).erase a : Finset V) : Set V)) := by
        rwa [erase_insert ha]
      have hv : ∃ v ∈ u, hK.coord ht a v ≠ 0 := by
        obtain hu2 | hu2 : u.card = 2 ∨ u.card = 3 := by omega
        · obtain ⟨p, q, -, rfl⟩ := card_eq_two.1 hu2
          rw [coe_pair, convexHull_pair] at hzu
          exact ⟨p, by simp, left_ne_zero_of_mul (h.mul_neg_of_edge_meets hK ht hat
            (mem_edges.2 ⟨hu2, r, hr, hur⟩) hzu hzF).ne⟩
        · obtain rfl := eq_of_subset_of_card_le hur (by rw [hT.card_eq r hr, hu2])
          exact h.exists_coord_ne_zero hK hT ht hat hr hzu hzF
      have := finrank_vectorSpan_add_two_le Set.inter_subset_right hne
        (fun y hy => ((hK.mem_convexHull_iff ht hft).1 hy.1).2 a hat ha) hv
      omega
    · have h1 := Submodule.finrank_mono (vectorSpan_le (u := u)
        (Set.inter_subset_right (s := convexHull ℝ (x '' (f : Set V)))))
      have h2 := finrank_vectorSpan_add_one_le hu
      omega
  · rintro ⟨h, hrim⟩
    have key : ∀ {f : Finset V} {u : Finset E}, (∃ s ∈ K.tets, f ⊆ s) → (∃ t ∈ T, u ⊆ t) →
        f.card + u.card ≤ 4 → f.Nonempty → u.Nonempty →
          Disjoint (convexHull ℝ (x '' (f : Set V))) (convexHull ℝ (u : Set E)) := by
      intro f u hfs hut hc hf hu
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne
      have := h (f.image x) ⟨f, hf, hfs, rfl⟩ u ⟨hu, hut⟩ (by rwa [coe_image])
      have := card_image_le (s := f) (f := x)
      omega
    refine ⟨fun s hs a ha hx => ?_, fun F hF v hv hx => ?_, fun e he d hd => ?_, hrim⟩
    · obtain ⟨t, ht, hx⟩ := mem_support.1 hx
      refine Set.disjoint_left.1 (key (f := {a}) ⟨s, hs, by simpa using ha⟩ ⟨t, ht, subset_rfl⟩
        (by simp [hT.card_eq t ht]) (singleton_nonempty a)
        (card_pos.1 (by rw [hT.card_eq t ht]; norm_num))) (by simp) hx
    · obtain ⟨s, hs, hFs, hF⟩ := K.mem_triangles.1 hF
      obtain ⟨t, ht, hv⟩ := mem_vertices.1 hv
      exact Set.disjoint_left.1 (key (u := {v}) ⟨s, hs, hFs⟩ ⟨t, ht, by simpa using hv⟩
        (by simp [hF]) (card_pos.1 (by rw [hF]; norm_num)) (singleton_nonempty v)) hx (by simp)
    · obtain ⟨s, hs, hes, he⟩ := K.mem_edges.1 he
      obtain ⟨hd, hdt⟩ := mem_edges.1 hd
      exact key ⟨s, hs, hes⟩ hdt (by omega) (card_pos.1 (by omega)) (card_pos.1 (by omega))

end Published2.Links.NormalPattern
