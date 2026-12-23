/-
Spheres in a mesh: their crossings with the edges, discs in the tetrahedra and normal position.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Position
import Canon.Lemmas.Links2.NormalPosition.Characteristic
import Canon.Lemmas.Links2.Proofs.KneserMilnor.NormalTrace
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Published2.NormalPosition

/-!
# Normal position

The proof of Kneser's theorem describes surfaces in a simplicial complex `K` as the zeros of a
function.  Here they are compared with the official notions for surfaces in a triangulated space,
where the space is the polyhedron of `K`.  The conditions of the proofs leave room for closed pieces
inside a tetrahedron or a triangle, which are the only difference.

## Main results

* `Published2.Links.KneserMilnor.crossingNumber_eq_toNat_weight`: the number of crossings with the
  edges is the weight.
* `Published2.Links.KneserMilnor.meetsInDiscs_iff`: surfaces that meet the tetrahedra in discs.
* `Published2.Links.KneserMilnor.isInNormalPosition_iff`: spheres in normal position.
-/

open Geometry Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.KneserMilnor

open NormalPosition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)
  (f : E → ℝ)

/-- The polyhedron of a complex, triangulated by the complex itself. -/
def triangulation : SpaceTriangulation K.Polyhedron E :=
  ⟨K, .refl _⟩

/-- The zeros of a function in the polyhedron of a complex. -/
def zeros : Set K.Polyhedron :=
  {p | f p.1 = 0}

variable {K f}

/-- **The number of crossings is the weight.**  The number of zeros on the edges of a complex is the
official weight of the set of zeros, if each vertex that is a zero lies on an edge. -/
theorem crossingNumber_eq_toNat_weight
    (h : ∀ v, {v} ∈ K.faces → f v = 0 → ∃ s ∈ K.faces, s.card = 2 ∧ v ∈ s) :
    KneserMilnor.crossingNumber K f = (weight (triangulation K) (zeros K f)).toNat := by
  rw [weight, ← Function.Injective.encard_image (f := fun p : K.Polyhedron => (p.1 : E))
    Subtype.val_injective]
  refine congrArg ncard (Set.ext fun x => ?_)
  constructor
  · rintro ⟨hx, s, hs, h2, hxs⟩
    exact ⟨⟨x, K.convexHull_subset_space hs hxs⟩, ⟨hx, s, hs, h2.le, hxs⟩, rfl⟩
  · rintro ⟨⟨x, hxK⟩, ⟨hx, s, hs, h2, hxs⟩, rfl⟩
    change x ∈ convexHull ℝ (s : Set E) at hxs
    refine ⟨hx, ?_⟩
    rcases h2.lt_or_eq with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
        (le_antisymm (Nat.lt_succ_iff.1 h1) (K.nonempty_of_mem_faces hs).card_pos)
      obtain rfl : x = v := by simpa using hxs
      obtain ⟨t, ht, ht2, hxt⟩ := h x hs hx
      exact ⟨t, ht, ht2, subset_convexHull ℝ _ hxt⟩
    · exact ⟨s, hs, h2, hxs⟩

variable {n : ℕ} {v : Fin (n + 1) ↪ E}

/-- The barycentric coordinates of a simplex of a complex embed it in the ambient space. -/
theorem isEmbedding_sum_smul (hv : Finset.univ.map v ∈ K.faces) :
    IsEmbedding fun x : stdSimplex ℝ (Fin (n + 1)) => ∑ i, x i • v i := by
  have : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  exact (((continuous_coe K).comp (continuous_simplexMap (T := triangulation K)
    hv)).isClosedEmbedding (Subtype.val_injective.comp (injective_simplexMap (T := triangulation K)
      hv))).isEmbedding

/-- A coordinate of a point of a simplex vanishes exactly when the point lies in the opposite
face. -/
theorem sum_smul_mem_iff (hv : Finset.univ.map v ∈ K.faces) (x : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    ∑ j, x j • v j ∈ convexHull ℝ (((Finset.univ.map v : Finset E) : Set E) \ {v i}) ↔ x i = 0 := by
  classical
  rw [← Finset.coe_erase]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_pos.2 (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h⟩))).ne'
    obtain ⟨w, hw⟩ := exists_map_eq_of_card hm
    rw [← hw] at h
    obtain ⟨y, hy⟩ := exists_sum_smul_eq h
    have hwK : Finset.univ.map w ∈ K.faces := K.down_closed hv
      (hw.trans_subset (Finset.erase_subset _ _)) Finset.univ_nonempty.map
    rw [← weights_apply v, ← weights_eq hwK hv hy]
    refine weights_of_notMem w y fun ⟨j, hj⟩ => ?_
    exact Finset.notMem_erase (v i) _ (hw ▸ hj ▸ Finset.mem_map_of_mem w (Finset.mem_univ j))
  · intro h
    rw [← Finset.sum_erase (f := fun j => x j • v j) (a := i) Finset.univ (by rw [h, zero_smul])]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => stdSimplex.zero_le x j) ?_ fun j hj =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2
        ⟨v.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_map_of_mem v (Finset.mem_univ j)⟩))
    rw [Finset.sum_erase _ h]
    exact stdSimplex.sum_eq_one x

/-- A point of a simplex lies in a face opposite a vertex exactly when some coordinate vanishes. -/
theorem exists_sum_smul_mem_iff (hv : Finset.univ.map v ∈ K.faces)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    (∃ u ∈ Finset.univ.map v, ∑ i, x i • v i ∈
      convexHull ℝ (((Finset.univ.map v : Finset E) : Set E) \ {u})) ↔ ∃ i, x i = 0 := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hu
    exact ⟨i, (sum_smul_mem_iff hv x i).1 h⟩
  · rintro ⟨i, hi⟩
    exact ⟨v i, Finset.mem_map_of_mem v (Finset.mem_univ i), (sum_smul_mem_iff hv x i).2 hi⟩

/-- The components of a set in a simplex, in the ambient space and in barycentric coordinates. -/
theorem image_connectedComponentIn (hv : Finset.univ.map v ∈ K.faces)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    (fun x : stdSimplex ℝ (Fin (n + 1)) => ∑ i, x i • v i) ''
        connectedComponentIn (simplexMap (triangulation K) hv ⁻¹' zeros K f) x =
      connectedComponentIn ({y | f y = 0} ∩ convexHull ℝ ((Finset.univ.map v : Finset E) : Set E))
        (∑ i, x i • v i) := by
  rw [(isEmbedding_sum_smul hv).image_connectedComponentIn_eq]
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, sum_smul_mem_convexHull v z⟩
  · rintro ⟨hy, hys⟩
    obtain ⟨z, rfl⟩ := exists_sum_smul_eq hys
    exact ⟨z, hy, rfl⟩

/-- A subset of a tetrahedron is a properly embedded disc exactly when it is a disc in the ambient
space with its rim on the faces. -/
theorem isProperDisc_iff {v : Fin 4 ↪ E} (hv : Finset.univ.map v ∈ K.faces)
    (D : Set (stdSimplex ℝ (Fin 4))) :
    Manifold3.IsProperDisc D ↔
      ∃ e : closedBall (0 : ℂ) 1 ≃ₜ (fun x : stdSimplex ℝ (Fin 4) => ∑ i, x i • v i) '' D,
        ∀ z, (∃ u ∈ Finset.univ.map v, (e z).1 ∈
          convexHull ℝ (((Finset.univ.map v : Finset E) : Set E) \ {u})) ↔ ‖z.1‖ = 1 := by
  have hj := isEmbedding_sum_smul hv
  have hb (y : stdSimplex ℝ (Fin 4)) := (exists_sum_smul_mem_iff hv y).trans
    (Set.ext_iff.1 (TopManifold.boundary_stdSimplex 3) y).symm
  constructor
  · rintro ⟨g, hg, rfl, hgb⟩
    refine ⟨(hj.comp hg).toHomeomorph.trans (Homeomorph.setCongr (range_comp _ _)), fun z => ?_⟩
    exact (hb (g z)).trans (Set.ext_iff.1 hgb z)
  · rintro ⟨e, he⟩
    let k := (hj.homeomorphImage D).symm
    have hk (z) : ∑ i, (k (e z)).1 i • v i = (e z).1 :=
      congrArg Subtype.val ((hj.homeomorphImage D).apply_symm_apply (e z))
    refine ⟨fun z => k (e z), IsEmbedding.subtypeVal.comp (k.isEmbedding.comp e.isEmbedding),
      ?_, ?_⟩
    · exact ((e.trans k).surjective.range_comp _).trans Subtype.range_coe
    · ext z
      exact (hb _).symm.trans (by rw [hk]; exact he z)

/-- **Discs with rims.**  In each tetrahedron the zeros have disc rims in the sense of the proofs
exactly when every component that reaches the boundary is a properly embedded disc. -/
theorem hasDiscRims_iff : KneserMilnor.HasDiscRims K f ↔
    ∀ τ : stdSimplex ℝ (Fin 4) → K.Polyhedron, IsCharacteristicMap (triangulation K) τ →
      ∀ x ∈ τ ⁻¹' zeros K f, (∃ i, x i = 0) →
        Manifold3.IsProperDisc (connectedComponentIn (τ ⁻¹' zeros K f) x) := by
  constructor
  · rintro h τ ⟨v, hv, hτ⟩ x hx hi
    change Finset.univ.map v ∈ K.faces at hv
    obtain rfl := eq_simplexMap (T := triangulation K) hv hτ
    rw [isProperDisc_iff hv, image_connectedComponentIn hv x]
    exact h _ hv (by simp) _ ⟨hx, sum_smul_mem_convexHull v x⟩ ((exists_sum_smul_mem_iff hv x).2 hi)
  · rintro h s hs h4 x ⟨hx, hxs⟩ hi
    obtain ⟨v, rfl⟩ := exists_map_eq_of_card h4
    obtain ⟨y, rfl⟩ := exists_sum_smul_eq hxs
    have := h _ ⟨v, hs, symm_simplexMap (T := triangulation K) hs⟩ y hx
      ((exists_sum_smul_mem_iff hs y).1 hi)
    rwa [isProperDisc_iff hs, image_connectedComponentIn hs y] at this

/-- **Discs in tetrahedra.**  The zeros meet every tetrahedron in discs in the official sense
exactly when they have disc rims in the sense of the proofs and have only finitely many components
in each tetrahedron, all of which reach its boundary. -/
theorem meetsInDiscs_iff :
    (∀ τ : stdSimplex ℝ (Fin 4) → K.Polyhedron, IsCharacteristicMap (triangulation K) τ →
      MeetsInDiscs τ (zeros K f)) ↔
    KneserMilnor.HasDiscRims K f ∧
      ∀ τ : stdSimplex ℝ (Fin 4) → K.Polyhedron, IsCharacteristicMap (triangulation K) τ →
        {D | ∃ x ∈ τ ⁻¹' zeros K f, D = connectedComponentIn (τ ⁻¹' zeros K f) x}.Finite ∧
          ∀ x ∈ τ ⁻¹' zeros K f, ∃ y ∈ connectedComponentIn (τ ⁻¹' zeros K f) x, ∃ i, y i = 0 := by
  rw [hasDiscRims_iff]
  constructor
  · refine fun h => ⟨fun τ hτ x hx _ => (h τ hτ).2 x hx, fun τ hτ => ⟨(h τ hτ).1, fun x hx => ?_⟩⟩
    obtain ⟨g, -, hr, hb⟩ := (h τ hτ).2 x hx
    have h1 : (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈ g ⁻¹' TopManifold.boundary 3 _ := by
      rw [hb]
      exact norm_one
    rw [TopManifold.boundary_stdSimplex 3] at h1
    exact ⟨_, hr ▸ mem_range_self _, h1⟩
  · rintro ⟨h, h'⟩ τ hτ
    refine ⟨(h' τ hτ).1, fun x hx => ?_⟩
    obtain ⟨y, hy, hi⟩ := (h' τ hτ).2 x hx
    rw [connectedComponentIn_eq hy]
    exact h τ hτ y (connectedComponentIn_subset _ _ hy) hi

section Position

open SimplicialSkeleton (simplexBoundary)

/-- A point lies in the boundary of a simplex exactly when it lies in a face opposite a vertex. -/
theorem mem_simplexBoundary_iff {s : Finset E} {x : E} :
    x ∈ simplexBoundary ℝ s ↔ ∃ u ∈ s, x ∈ convexHull ℝ ((s : Set E) \ {u}) := by
  classical
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨u, hu, hut⟩ := Finset.exists_of_ssubset ht
    exact ⟨u, hu, convexHull_mono (subset_sdiff_singleton ht.1 hut) hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨s.erase u, Finset.erase_ssubset hu, by rwa [Finset.coe_erase]⟩

/-- A point lies in the boundary of a triangle exactly when it lies on one of the sides. -/
theorem mem_simplexBoundary_iff_segment {s : Finset E} (h3 : s.card = 3) {x : E} :
    x ∈ simplexBoundary ℝ s ↔ ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ x ∈ segment ℝ p q := by
  classical
  constructor
  · rintro ⟨t, ht, hx⟩
    have := Finset.card_lt_card ht
    obtain ⟨r, htr, hrs, hr⟩ := Finset.exists_subsuperset_card_eq (n := 2) ht.1
      (by omega) (by omega)
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hr
    refine ⟨p, hrs (by simp), q, hrs (by simp), hpq, ?_⟩
    have := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 htr) hx
    rwa [Finset.coe_pair, convexHull_pair] at this
  · rintro ⟨p, hp, q, hq, hpq, hx⟩
    refine ⟨{p, q}, Finset.ssubset_iff_subset_ne.2
      ⟨Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq), fun h => ?_⟩,
      by rwa [Finset.coe_pair, convexHull_pair]⟩
    rw [← h, Finset.card_pair hpq] at h3
    omega

variable [FiniteDimensional ℝ E] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {φ : E → N} {h : N → ℝ}

/-- **Normal position.**  Let a system of spheres lie inside a mesh, in general position to it.  The
spheres are in normal position in the official sense exactly when they are in position in the sense
of the proofs and each of their pieces in a triangle or a tetrahedron reaches its boundary. -/
theorem isInNormalPosition_iff (hK : Canon.IsMesh K φ) (hh : KneserMilnor.IsSphereSystem h)
    (hz : {x | h x = 0} ⊆ interior (φ '' K.space))
    (ht : Canon.Chartwise.IsTransverseTo K (h ∘ φ)) :
    IsInNormalPosition (triangulation K) (zeros K (h ∘ φ)) ↔
      KneserMilnor.IsPosition K φ h ∧ ∀ s ∈ K.faces, 3 ≤ s.card →
        ∀ x ∈ {y | (h ∘ φ) y = 0} ∩ convexHull ℝ (s : Set E),
          (connectedComponentIn ({y | (h ∘ φ) y = 0} ∩ convexHull ℝ (s : Set E)) x ∩
            simplexBoundary ℝ s).Nonempty := by
  classical
  have hsm := hK.isSmoothNear hh.contMDiff
  constructor
  · rintro ⟨H4, H3⟩
    obtain ⟨hd, hr⟩ := meetsInDiscs_iff.1 H4
    obtain ⟨hn, hs⟩ := (meetsInNormalArcs_iff ht hsm).1 fun v hv hvK => by
      have hvK' : Finset.univ.map ⟨v, hv⟩ ∈ K.faces := by rwa [Finset.map_eq_image]
      exact H3 _ ⟨⟨v, hv⟩, hvK', symm_simplexMap (T := triangulation K) hvK'⟩
    refine ⟨⟨hK, hh, hz, ht, hd, hn⟩, fun s hsK h3 x hx => ?_⟩
    rcases h3.lt_or_eq with h4 | h3
    · obtain ⟨v, rfl⟩ := exists_map_eq_of_card
        (le_antisymm (hK.isSmoothComplex.card_le_four hsK) h4)
      obtain ⟨y, rfl⟩ := exists_sum_smul_eq hx.2
      obtain ⟨z, hzy, hi⟩ :=
        (hr _ ⟨v, hsK, symm_simplexMap (T := triangulation K) hsK⟩).2 y hx.1
      rw [← image_connectedComponentIn hsK]
      exact ⟨_, mem_image_of_mem _ hzy,
        mem_simplexBoundary_iff.2 ((exists_sum_smul_mem_iff hsK z).2 hi)⟩
    · obtain ⟨a, ha, h⟩ := hs s hsK h3.symm x hx
      exact ⟨a, ha, (mem_simplexBoundary_iff_segment h3.symm).2 h⟩
  · rintro ⟨hp, hb⟩
    refine ⟨meetsInDiscs_iff.2 ⟨hp.hasDiscRims, ?_⟩, ?_⟩ <;> rintro τ ⟨v, hv, hτ⟩ <;>
      change Finset.univ.map v ∈ K.faces at hv <;>
      obtain rfl := eq_simplexMap (T := triangulation K) hv hτ
    · -- each piece in the tetrahedron has a crossing, and there are finitely many crossings
      have hcr : ∀ x ∈ simplexMap (triangulation K) hv ⁻¹' zeros K (h ∘ φ),
          ∃ y ∈ connectedComponentIn (simplexMap (triangulation K) hv ⁻¹' zeros K (h ∘ φ)) x,
            KneserMilnor.IsCrossing K (h ∘ φ) (∑ i, y i • v i) := by
        intro x hx
        obtain ⟨a, ha, hab⟩ :=
          hb _ hv (by simp) (∑ i, x i • v i) ⟨hx, sum_smul_mem_convexHull v x⟩
        obtain ⟨u, hu, hau⟩ := mem_simplexBoundary_iff.1 hab
        have h3 : ((Finset.univ.map v).erase u).card = 3 := by
          rw [Finset.card_erase_of_mem hu, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have htK := K.down_closed hv (Finset.erase_subset u _) (Finset.card_pos.1 (by omega))
        obtain ⟨b, hba, hbt⟩ := hb _ htK h3.ge a
          ⟨(connectedComponentIn_subset _ _ ha).1, by rwa [Finset.coe_erase]⟩
        obtain ⟨p, hp, q, hq, hpq, hbs⟩ := (mem_simplexBoundary_iff_segment h3).1 hbt
        have hb0 := (connectedComponentIn_subset _ _ hba).1
        have hbx := connectedComponentIn_mono a (inter_subset_inter_right _ (convexHull_mono
          (Finset.coe_subset.2 (Finset.erase_subset u _)))) hba
        rw [← connectedComponentIn_eq ha, ← image_connectedComponentIn hv] at hbx
        obtain ⟨y, hy, rfl⟩ := hbx
        exact ⟨y, hy, hb0, {p, q}, K.down_closed htK
          (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)) (Finset.insert_nonempty _ _),
          Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩
      refine ⟨?_, fun x hx => ?_⟩
      · refine ((hp.finite_crossings.preimage (isEmbedding_sum_smul hv).injective.injOn).image
          (connectedComponentIn (simplexMap (triangulation K) hv ⁻¹' zeros K (h ∘ φ)))).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyc⟩ := hcr x hx
        exact ⟨y, hyc, (connectedComponentIn_eq hy).symm⟩
      · obtain ⟨a, ha, hab⟩ :=
          hb _ hv (by simp) (∑ i, x i • v i) ⟨hx, sum_smul_mem_convexHull v x⟩
        rw [← image_connectedComponentIn hv] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        exact ⟨y, hy, (exists_sum_smul_mem_iff hv y).1 (mem_simplexBoundary_iff.1 hab)⟩
    · refine (meetsInNormalArcs_iff ht hsm).2 ⟨hp.hasNormalTrace, fun s hs h3 x hx => ?_⟩ v
        v.injective (by rwa [← Finset.map_eq_image])
      obtain ⟨a, ha, hab⟩ := hb s hs h3.ge x hx
      exact ⟨a, ha, (mem_simplexBoundary_iff_segment h3).1 hab⟩

end Position

end Published2.Links.KneserMilnor
