/-
Elementary discs of a triangulated space, read in the standard tetrahedron.
-/
import Canon.Lemmas.NormalSurface.DiscCut
import Canon.Lemmas.Triangulation.Realization
import Canon.NormalSurface.Basic
import Canon.NormalSurface.Gluing

/-!
# Elementary discs in the standard tetrahedron

A tetrahedron of a triangulated space is the affine image of the standard tetrahedron.  Its
elementary discs are the images of the normal discs of the standard tetrahedron.

## Main definitions

* `FurtherNotions.ElementaryDiscs.tetrahedronMap`: the parametrisation of a tetrahedron.

## Main results

* `FurtherNotions.ElementaryDiscs.isElementaryDisc_iff`: the elementary discs of a type are the images
  of the normal discs that separate the same corners.
-/

open AbstractSimplicialComplex NormalSurface Set Function

noncomputable section

namespace FurtherNotions.ElementaryDiscs

variable {n : ℕ} {v : Fin 4 → Fin n} {s : Finset (Fin n)} {X : Type*} [TopologicalSpace X]

/-- The coordinates of a point of the tetrahedron spanned by the vertices `v`. -/
theorem map_apply (hv : Injective v) (z : stdSimplex ℝ (Fin 4)) (b : Fin 4) :
    (stdSimplex.map v z : Fin n → ℝ) (v b) = (z : Fin 4 → ℝ) b := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single b]
  · intro a ha hab
    exact absurd (hv (Finset.mem_filter.1 ha).2) hab
  · intro h
    simp at h

/-- The points of the tetrahedron spanned by `v` vanish at the other vertices. -/
theorem map_apply_of_notMem {i : Fin n} (hi : i ∉ range v) (z : stdSimplex ℝ (Fin 4)) :
    (stdSimplex.map v z : Fin n → ℝ) i = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun b hb => absurd ⟨b, (Finset.mem_filter.1 hb).2⟩ hi

/-- The tetrahedron spanned by `v` is the closed face of these vertices. -/
theorem range_map (hv : Injective v) (hs : range v = s) :
    range (fun z => (stdSimplex.map v z : Fin n → ℝ)) = closedFace s := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(stdSimplex.map v z).2, fun i hi => map_apply_of_notMem (by simpa [hs] using hi) z⟩
  · rintro ⟨hx, hx0⟩
    refine ⟨⟨x ∘ v, fun b => hx.1 _, ?_⟩, funext fun i => ?_⟩
    · refine (Finset.sum_image (f := x) (g := v) fun a _ b _ h => hv h).symm.trans ?_
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hx0 i fun h => hi ?_).trans
        hx.2
      obtain ⟨b, rfl⟩ : i ∈ range v := hs.symm ▸ Finset.mem_coe.2 h
      exact Finset.mem_image_of_mem v (Finset.mem_univ b)
    · by_cases hi : i ∈ range v
      · obtain ⟨b, rfl⟩ := hi
        exact map_apply hv _ b
      · exact (map_apply_of_notMem hi _).trans (hx0 i (by simpa [hs] using hi)).symm

/-- The points of the tetrahedron spanned by `v` that lie in the face of `t`. -/
theorem map_mem_closedFace (hv : Injective v) {t : Finset (Fin n)} {z : stdSimplex ℝ (Fin 4)} :
    (stdSimplex.map v z : Fin n → ℝ) ∈ closedFace t ↔ ∀ b, v b ∉ t → (z : Fin 4 → ℝ) b = 0 := by
  refine ⟨fun h b hb => (map_apply hv z b).symm.trans (h.2 _ hb),
    fun h => ⟨(stdSimplex.map v z).2, fun i hi => ?_⟩⟩
  by_cases hi' : i ∈ range v
  · obtain ⟨b, rfl⟩ := hi'
    exact (map_apply hv z b).trans (h b hi)
  · exact map_apply_of_notMem hi' z

/-- A linear form on the tetrahedron spanned by `v`. -/
theorem sum_mul_map (hv : Injective v) (c : Fin n → ℝ) (z : stdSimplex ℝ (Fin 4)) :
    ∑ i, c i * (stdSimplex.map v z : Fin n → ℝ) i = affineValue (c ∘ v) z := by
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image v)) fun i _ hi => ?_).symm.trans
    ((Finset.sum_image fun a _ b _ h => hv h).trans (Finset.sum_congr rfl fun b _ => ?_))
  · rw [map_apply_of_notMem (fun h => hi (by simpa using h)), mul_zero]
  · rw [map_apply hv, comp_apply]

/-- The tetrahedron `s` of the triangulation `T`, parametrised by the standard tetrahedron: the
affine map that sends the corners of the latter to the vertices of `s`, in increasing order. -/
def tetrahedronMap (T : TriangulationB X)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})
    (z : stdSimplex ℝ (Fin 4)) : X :=
  T.toHomeomorph ⟨stdSimplex.map (s.1.orderEmbOfFin s.2.2) z, mem_iUnion₂.2 ⟨s.1, s.2.1,
    range_map (s.1.orderEmbOfFin s.2.2).injective (Finset.range_orderEmbOfFin _ _) ▸
      mem_range_self z⟩⟩

/-- The elementary discs of a tetrahedron of type `k` are the images of the normal discs of the
standard tetrahedron that separate the corners on the marked side from the others. -/
theorem isElementaryDisc_iff {T : TriangulationB X}
    {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7} {δ : Set X} :
    T.IsElementaryDisc s k δ ↔
      ∃ D, IsDiscSeparating (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) D ∧
        tetrahedronMap T s '' D = δ := by
  let v := s.1.orderEmbOfFin s.2.2
  have hv : Injective v := v.injective
  let e : stdSimplex ℝ (Fin 4) → Fin T.numVertices → ℝ := fun z => stdSimplex.map v z
  have hrange : range e = closedFace s.1 := range_map hv (Finset.range_orderEmbOfFin _ _)
  have he : Injective e := fun z w h => Subtype.ext (funext fun b =>
    (map_apply hv z b).symm.trans ((congrFun h (v b)).trans (map_apply hv w b)))
  have hec : Continuous e := continuous_subtype_val.comp (stdSimplex.continuous_map _)
  have hcut : ∀ r : Fin 4, v r ∈ discCut s.1 k ↔ (r : ℕ) ∈ cutRanks k := fun r =>
    orderEmbOfFin_mem_discCut s.1 s.2.2 k r
  have himage : ∀ D : Set (stdSimplex ℝ (Fin 4)), tetrahedronMap T s '' D =
      T.toHomeomorph '' (Subtype.val ⁻¹' (e '' D)) := fun D => by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, hzy⟩, rfl⟩
      exact ⟨z, hz, congrArg T.toHomeomorph (Subtype.ext hzy)⟩
  have hsection : ∀ c : Fin T.numVertices → ℝ, e '' {z | affineValue (c ∘ v) z = 0} =
      {x | x ∈ closedFace s.1 ∧ ∑ i, c i * x i = 0} := fun c => by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hrange ▸ mem_range_self z, (sum_mul_map hv c z).trans hz⟩
    · rintro ⟨hx, hx0⟩
      obtain ⟨z, rfl⟩ := hrange.symm ▸ hx
      exact ⟨z, (sum_mul_map hv c z).symm.trans hx0, rfl⟩
  constructor
  · rintro ⟨φ, c, hφ, hφ', hφs, hc, hc', rfl⟩
    have h1 : ∀ z, φ (e z) ∈ range e := fun z => by
      rw [hrange, ← hφs s.1 subset_rfl, ← hrange]
      exact mem_image_of_mem φ (mem_range_self z)
    choose ψ hψ using h1
    have hψc : Continuous ψ := continuous_induced_rng.2 <| continuous_pi fun b =>
      ((continuous_apply (v b)).comp (hφ.comp_continuous hec fun z =>
        hrange ▸ mem_range_self z)).congr fun z =>
          (congrFun (hψ z) (v b)).symm.trans (map_apply hv _ b)
    have hψb : Bijective ψ := by
      refine ⟨fun z w h => he (hφ' (hrange ▸ mem_range_self z) (hrange ▸ mem_range_self w) ?_),
        fun w => ?_⟩
      · rw [← hψ, ← hψ, h]
      · have h : e w ∈ φ '' range e := by
          rw [hrange, hφs s.1 subset_rfl, ← hrange]
          exact mem_range_self w
        obtain ⟨_, ⟨z, rfl⟩, hz⟩ := h
        exact ⟨z, he ((hψ z).trans hz)⟩
    let Ψ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb) hψc
    refine ⟨_, ⟨Ψ, c ∘ v, fun z a => ?_, fun r hr => ?_, fun r hr => ?_, rfl⟩, ?_⟩
    · have hface : ∀ z, e z ∈ closedFace (s.1.erase (v a)) ↔ (z : Fin 4 → ℝ) a = 0 := fun z =>
        (map_mem_closedFace hv).trans ⟨fun h => h a (by simp), fun h b hb => by
          have hb' : b = a := by simpa [v, hv.eq_iff] using hb
          rwa [hb']⟩
      rw [← hface, ← hface]
      have h := hφ'.mem_image_iff (closedFace_mono (Finset.erase_subset (v a) s.1))
        (hrange ▸ mem_range_self z)
      rwa [hφs _ (Finset.erase_subset _ _), ← hψ] at h
    · exact hc _ ((hcut r).2 (by simpa using hr))
    · exact hc' _ (Finset.mem_sdiff.2 ⟨Finset.orderEmbOfFin_mem _ _ _, fun h =>
        hr (by simpa using (hcut r).1 h)⟩)
    · rw [himage, ← hsection, image_image, image_image]
      exact congrArg _ (congrArg _ (image_congr fun z _ => hψ z))
  · rintro ⟨D, ⟨ψ, d, hψ, hd, hd', rfl⟩, rfl⟩
    have hφ : ∀ z, extend e (e ∘ ψ) id (e z) = e (ψ z) := he.extend_apply _ _
    have hc : ∀ r, extend v d 0 (v r) = d r := hv.extend_apply _ _
    refine ⟨extend e (e ∘ ψ) id, extend v d 0, ?_, ?_, fun t ht => ?_, fun i hi => ?_,
      fun i hi => ?_, ?_⟩
    · rw [← hrange, ← image_univ, (hec.isClosedEmbedding he).isInducing.continuousOn_image_iff]
      exact (hec.comp ψ.continuous).continuousOn.congr fun z _ => hφ z
    · rw [← hrange]
      rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
      rw [hφ, hφ] at h
      rw [ψ.injective (he h)]
    · have hA : closedFace t = e '' (e ⁻¹' closedFace t) :=
        (image_preimage_eq_of_subset (hrange ▸ closedFace_mono ht)).symm
      have hψA : ψ '' (e ⁻¹' closedFace t) = e ⁻¹' closedFace t := by
        ext z
        obtain ⟨w, rfl⟩ := ψ.surjective z
        rw [ψ.injective.mem_set_image]
        exact (map_mem_closedFace hv).trans ((forall₂_congr fun b _ => (hψ w b).symm).trans
          (map_mem_closedFace hv).symm)
      rw [hA, image_image, image_congr fun z _ => hφ z, ← image_image e ψ, hψA]
    · obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq s.2.2 (discCut_subset _ _ hi)
      rw [hc]
      exact hd r (by simpa using (hcut r).1 hi)
    · obtain ⟨r, rfl⟩ := exists_orderEmbOfFin_eq s.2.2 (Finset.mem_sdiff.1 hi).1
      rw [hc]
      exact hd' r fun h => (Finset.mem_sdiff.1 hi).2 ((hcut r).2 (by simpa using h))
    · rw [himage, ← hsection, image_image, image_image]
      have h : extend v d 0 ∘ v = d := funext hc
      rw [h]
      exact congrArg _ (congrArg _ (image_congr fun z _ => (hφ z).symm))

end FurtherNotions.ElementaryDiscs
