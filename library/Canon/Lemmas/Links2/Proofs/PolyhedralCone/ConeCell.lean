/-
The cones of the proofs and the official cones.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.CellFamily
import Canon.Published2.PolyhedralCone
import Canon.Topology.PiecewiseLinear.Spine
import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.Rays

/-!
# Cones over polyhedra

The cones `Canon.GluingSpines.IsConeCell` of the proofs are the official cones
`Published2.PolyhedralCone.IsCone` whose base lies in finitely many hyperplanes that miss the
vertex.  For a compact polyhedron as base there are always such hyperplanes, so the two notions
agree.

## Main results

* `Published2.Links.PolyhedralCone.isConeCell_iff_isCone_and`: any base.
* `Published2.Links.PolyhedralCone.isConeCell_iff`: a compact polyhedron as base.
-/

open Set Topology
open Canon Canon.GluingSpines Geometry Geometry.SimplicialComplex
open Published2.PolyhedralCone

namespace Published2.Links.PolyhedralCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E} {B X : Set E}

/-- A point of a segment that starts at `c`. -/
theorem mem_segment_iff {x b : E} :
    x ∈ segment ℝ c b ↔ ∃ t ∈ Icc (0 : ℝ) 1, x = c + t • (b - c) := by
  rw [segment_eq_image']
  exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩⟩

/-- The union of the segments from a point to those of a set. -/
theorem coneOver_eq : coneOver c B = convexJoin ℝ {c} B := by
  ext x
  simp only [coneOver, mem_image, mem_prod, Prod.exists, mem_convexJoin, mem_singleton_iff,
    exists_eq_left, mem_segment_iff]
  exact ⟨fun ⟨b, t, ⟨hb, ht⟩, h⟩ => ⟨b, hb, t, ht, h.symm⟩,
    fun ⟨b, hb, t, ht, h⟩ => ⟨b, t, ⟨hb, ht⟩, h.symm⟩⟩

/-- The cones of the proofs are the official cones with a base in finitely many hyperplanes that
miss the vertex. -/
theorem isConeCell_iff_isCone_and : IsConeCell c B X ↔ IsCone c B X ∧
    ∃ Λ : Set (E →ᴬ[ℝ] ℝ), Λ.Finite ∧ ∀ y ∈ B, ∃ ℓ ∈ Λ, ℓ c = 0 ∧ ℓ y = 1 := by
  constructor
  · rintro ⟨hX, hΛ, huniq⟩
    have hc : c ∉ B := fun hc => by
      obtain ⟨Λ, -, hℓ⟩ := hΛ
      obtain ⟨ℓ, -, h0, h1⟩ := hℓ c hc
      exact zero_ne_one (h0.symm.trans h1)
    refine ⟨⟨hc, coneOver_eq (c := c) (B := B) ▸ hX, fun x hx b hb b' hb' h h' => ?_⟩, hΛ⟩
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff.1 h
    obtain ⟨t', ht', he⟩ := mem_segment_iff.1 h'
    refine (huniq b hb b' hb' t ⟨ht.1.lt_of_ne fun h0 => hx ?_, ht.2⟩ t'
      ⟨ht'.1.lt_of_ne fun h0 => hx ?_, ht'.2⟩ he).1
    · rw [← h0, zero_smul, add_zero]
    · rw [he, ← h0, zero_smul, add_zero]
  · rintro ⟨⟨hc, hX, huniq⟩, hΛ⟩
    refine ⟨hX.trans (by rw [coneOver_eq]), hΛ, fun y hy z hz s hs t ht he => ?_⟩
    have hyc : y - c ≠ 0 := sub_ne_zero.2 fun h => hc (h ▸ hy)
    obtain rfl := huniq (c + s • (y - c)) (by simpa [hyc] using hs.1.ne') y hy z hz
      (mem_segment_iff.2 ⟨s, Ioc_subset_Icc_self hs, rfl⟩)
      (mem_segment_iff.2 ⟨t, Ioc_subset_Icc_self ht, he⟩)
    exact ⟨rfl, smul_left_injective ℝ hyc (add_left_cancel he)⟩

/-- The vertex of a cone does not lie in the affine span of a simplex of the base: from the centre
of the simplex one could go on within it, away from the vertex. -/
theorem notMem_affineSpan (h : IsCone c B X) {s : Finset E} (hs : convexHull ℝ (s : Set E) ⊆ B) :
    c ∉ affineSpan ℝ (s : Set E) := by
  intro hc
  have hne : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← affineSpan_nonempty ℝ]
    exact ⟨c, hc⟩
  obtain ⟨x, hx⟩ := openFace_nonempty hne
  have hxs := openFace_subset_convexHull s hx
  have hxc : x - c ≠ 0 := sub_ne_zero.2 fun hxc => h.notMem (hxc ▸ hs hxs)
  have hd : x - c ∈ vectorSpan ℝ (s : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hxs) hc
  obtain ⟨r, hr, hr0 : 0 < r⟩ := ((eventually_add_smul_mem_openFace hx hd).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have := h.eq_of_mem_segment x (sub_ne_zero.1 hxc) x (hs hxs) _
    (hs (openFace_subset_convexHull s hr)) (right_mem_segment ℝ c x)
    (mem_segment_iff.2
      ⟨(1 + r)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩)
  · rw [left_eq_add, smul_eq_zero] at this
    exact this.elim hr0.ne' hxc
  · rw [show x + r • (x - c) - c = (1 + r) • (x - c) by module, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul, add_sub_cancel]

/-- A point outside the affine span of a simplex is separated from it by a hyperplane. -/
theorem exists_continuousAffineMap {s : Finset E} (h : c ∉ affineSpan ℝ (s : Set E)) :
    ∃ ℓ : E →ᴬ[ℝ] ℝ, ℓ c = 0 ∧ ∀ b ∈ convexHull ℝ (s : Set E), ℓ b = 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨0, rfl, by simp⟩
  have hv' : v ∈ affineSpan ℝ (s : Set E) := subset_affineSpan ℝ _ hv
  have : FiniteDimensional ℝ (affineSpan ℝ (s : Set E)).direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ s.finite_toSet
  obtain ⟨f, u, hfc, hfu⟩ := geometric_hahn_banach_point_closed
    (affineSpan ℝ (s : Set E)).convex (AffineSubspace.closed_of_finiteDimensional _) h
  have hf : ∀ b ∈ affineSpan ℝ (s : Set E), f b = f v := fun b hb => by
    by_contra hne
    have := hfu _ (AffineMap.lineMap_mem ((u - f v) / (f b - f v)) hv' hb)
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul,
      div_mul_cancel₀ _ (sub_ne_zero.2 hne), sub_add_cancel] at this
    exact this.false
  refine ⟨(f v - f c)⁻¹ • (f.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (f c)), by simp,
    fun b hb => ?_⟩
  have hvc : f v - f c ≠ 0 := (sub_pos.2 (hfc.trans (hfu v hv'))).ne'
  simp [hf b (convexHull_subset_affineSpan _ hb), hvc]

/-- **The cones over compact polyhedra**: for every compact polyhedron as base, the cones of the
proofs are the official cones. -/
theorem isConeCell_iff (hB : IsCompactPolyhedron B) : IsConeCell c B X ↔ IsCone c B X := by
  rw [isConeCell_iff_isCone_and]
  refine and_iff_left_of_imp fun h => ?_
  obtain ⟨K, hK, rfl⟩ := hB
  choose! ℓ hc hℓ using fun s (hs : s ∈ K.faces) =>
    exists_continuousAffineMap (notMem_affineSpan h (K.convexHull_subset_space hs))
  refine ⟨ℓ '' K.faces, hK.image ℓ, fun y hy => ?_⟩
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  exact ⟨_, mem_image_of_mem ℓ hs, hc s hs, hℓ s hs y hys⟩

end Published2.Links.PolyhedralCone
