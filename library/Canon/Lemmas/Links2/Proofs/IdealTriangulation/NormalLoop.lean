/-
Loops in normal position with respect to an ideal triangulation of a marked surface.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.LoopCrossings
import Canon.Export.Surface.NormalColouring
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured

/-!
# Normal loops

`Canon.IdealTriangulation.IsNormalLoop γ` says that `γ` is a simple loop of period one in the
surface without the marked points which lies in each face along disjoint arcs between different
sides.  The condition on the faces is the official normal position with respect to the triangles,
`Export.IsTriangleNormal`, of the loop in the punctured surface.

## Main results

* `Published2.Links.IdealTriangulation.isNormalLoop_iff`: for every triangulation and every loop.
-/

open Set Function

noncomputable section

namespace Published2.Links.IdealTriangulation

open Surface (idealTriangle planeToTriangle)

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- A point of the ideal triangle is in the open plane triangle exactly when its coordinates are
positive. -/
theorem planePoint_mem_interior_iff (x : idealTriangle) :
    planePoint x ∈ Canon.stdTriangleInterior ↔ ∀ i, 0 < (x : Fin 3 → ℝ) i := by
  rw [Surface.mem_stdTriangleInterior_iff, planeToTriangle_planePoint x.2.1]

/-- A point of the ideal triangle is on a side exactly when it is on that side of the plane
triangle. -/
theorem planePoint_mem_side_iff (x : idealTriangle) (k : Fin 3) :
    planePoint x ∈ Canon.stdTriangleSide k ↔ (x : Fin 3 → ℝ) (k + 2) = 0 := by
  rw [← Canon.sidePath_image]
  constructor
  · rintro ⟨s, -, h⟩
    rw [← planeToTriangle_planePoint x.2.1, ← h, planeToTriangle_sidePath, Surface.sideAt_add_two]
  · intro h
    refine ⟨_, ⟨(Surface.idealTriangle_pos_of_side x.2 h).2,
      Surface.idealTriangle_lt_one x.2 _⟩, ?_⟩
    rw [← planePoint_sideAt, ← Surface.eq_sideAt x.2 h]

/-- The plane coordinates are an embedding of the ideal triangle. -/
theorem isEmbedding_planePoint :
    Topology.IsEmbedding fun x : idealTriangle => planePoint (x : Fin 3 → ℝ) := by
  refine Topology.IsEmbedding.of_comp (continuous_planePoint.comp continuous_subtype_val)
    (g := planeToTriangle) Surface.continuous_planeToTriangle ?_
  convert Topology.IsEmbedding.subtypeVal (p := (· ∈ idealTriangle)) using 1
  exact funext fun x => planeToTriangle_planePoint x.2.1

/-- The characteristic map of a face of the triangulation by glued triangles is that of the face of
`T` after an embedding of the ideal triangle in the plane triangle, onto the open triangle and the
open sides. -/
theorem exists_faceEmbedding (f : Fin T.numFaces) :
    ∃ E : idealTriangle → EuclideanSpace ℝ (Fin 2), Topology.IsEmbedding E ∧
      (∀ x, E x ∈ Canon.stdTriangle) ∧
      (∀ x, E x ∈ Canon.stdTriangleInterior ↔ ∀ i, 0 < (x : Fin 3 → ℝ) i) ∧
      (∀ x k, E x ∈ Canon.stdTriangleSide k ↔ (x : Fin 3 → ℝ) (k + 2) = 0) ∧
      (∀ p ∈ Canon.stdTriangle, T.face f p ∉ M.marked → ∃ x, E x = p) ∧
      ∀ x, ((toOfficial T).faceMap f x : M.carrier) = T.face f (E x) := by
  obtain ⟨h, hc, hb, hi, hk, hface⟩ := exists_faceMap_toOfficial T f
  have : CompactSpace Canon.stdTriangle := isCompact_iff_compactSpace.1 Canon.isCompact_stdTriangle
  have hE : Topology.IsEmbedding fun x : idealTriangle => h (planePoint x) :=
    ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
      (injOn_iff_injective.1 hb.injOn)).isEmbedding.comp
        (isEmbedding_planePoint.codRestrict Canon.stdTriangle fun x => planePoint_mem x.2.1)
  have hiff : ∀ {A : Set (EuclideanSpace ℝ (Fin 2))}, A ⊆ Canon.stdTriangle → BijOn h A A →
      ∀ x : idealTriangle, h (planePoint x) ∈ A ↔ planePoint x ∈ A := fun hA hA' x =>
    ⟨fun hx => by
      obtain ⟨q, hq, e⟩ := hA'.surjOn hx
      exact hb.injOn (hA hq) (planePoint_mem x.2.1) e ▸ hq, fun hx => hA'.mapsTo hx⟩
  refine ⟨_, hE, fun x => hb.mapsTo (planePoint_mem x.2.1),
    fun x => (hiff Canon.stdTriangleInterior_subset hi x).trans (planePoint_mem_interior_iff x),
    fun x k => (hiff (Canon.stdTriangleSide_subset k) (hk k) x).trans (planePoint_mem_side_iff x k),
    fun p hp hp' => ?_, hface⟩
  have key : ∀ q, planeToTriangle q ∈ idealTriangle → ∃ x : idealTriangle, h (planePoint x) = h q :=
    fun q hq => ⟨⟨_, hq⟩, by rw [planePoint_planeToTriangle]⟩
  rcases Canon.mem_stdTriangle_cases hp with hp | ⟨k, hp⟩ | ⟨k, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hi.surjOn hp
    exact key q (Surface.planeToTriangle_mem_of_pos (Surface.mem_stdTriangleInterior_iff.1 hq))
  · obtain ⟨q, hq, rfl⟩ := (hk k).surjOn hp
    rw [← Canon.sidePath_image] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    exact key _ (planeToTriangle_sidePath k s ▸ Surface.sideAt_mem k hs.1 hs.2)
  · exact absurd (T.face_vertex_mem_marked f k) hp'

/-- **Normal loops are the simple loops in normal position with respect to the triangles.**  For
every ideal triangulation `T` of a marked surface, a curve `γ` is a normal loop of `T` if and only
if it is a simple loop of period one off the marked points that is officially in normal position
with respect to the triangles of the same triangulation of the punctured surface. -/
theorem isNormalLoop_iff (γ : ℝ → M.carrier) :
    T.IsNormalLoop γ ↔ (Continuous γ ∧ Periodic γ 1 ∧
        (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧ ∀ t, γ t ∉ M.marked) ∧
      Export.IsTriangleNormal (toOfficial T) (Subtype.val ⁻¹' range γ) := by
  have hm : (∀ t, γ t ∉ M.marked) → ∀ f p, T.face f p ∈ range γ → T.face f p ∉ M.marked := by
    rintro h f p ⟨t, ht⟩
    exact ht ▸ h t
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h1, h2, h3, h4⟩, fun f => ?_⟩
    obtain ⟨E, hE, hEt, hEi, hEs, hEx, hEf⟩ := exists_faceEmbedding T f
    obtain ⟨N, u, hu, hd, hcov⟩ := h5 f
    have hlift : ∀ i (t : unitInterval), ∃ x, E x = u i t := fun i t => by
      have ht : u i t ∈ Canon.stdTriangle ∩ T.face f ⁻¹' range γ :=
        hcov ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ t.2⟩
      exact hEx _ ht.1 (hm h4 f _ ht.2)
    choose v hv using hlift
    have hx : ∀ x, (toOfficial T).faceMap f x ∈ Subtype.val ⁻¹' range γ ↔
        ∃ i t, v i t = x := fun x => by
      rw [mem_preimage, hEf]
      have h : E x ∈ Canon.stdTriangle ∩ T.face f ⁻¹' range γ ↔ ∃ i t, v i t = x := by
        rw [hcov, mem_iUnion]
        refine exists_congr fun i => ⟨?_, ?_⟩
        · rintro ⟨t, ht, e⟩
          exact ⟨⟨t, ht⟩, hE.injective ((hv i ⟨t, ht⟩).trans e)⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t, t.2, (hv i t).symm⟩
      exact (and_iff_right (hEt x)).symm.trans h
    refine ⟨N, v, fun i => ⟨?_, fun s t e => ?_, fun t h0 h1 => (hEi _).1 ?_, ?_⟩,
      fun i j hij => ?_, ?_⟩
    · refine hE.continuous_iff.2 ?_
      rw [show E ∘ v i = fun t : unitInterval => u i t from funext (hv i)]
      exact continuousOn_iff_continuous_domRestrict.1 (hu i).continuousOn
    · exact Subtype.ext ((hu i).injOn s.2 t.2 (by rw [← hv, ← hv, e]))
    · rw [hv]
      exact (hu i).mapsTo ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    · obtain ⟨k, l, hkl, h0, h1⟩ := (hu i).exists_sides
      exact ⟨k, l, hkl, (hEs _ k).1 ((hv i 0).symm ▸ h0), (hEs _ l).1 ((hv i 1).symm ▸ h1)⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      exact disjoint_left.1 (hd hij) (mem_image_of_mem _ s.2) ⟨t, t.2, by rw [← hv, ← hv, e]⟩
    · ext x
      exact (hx x).trans (by simp)
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨h1, h2, h3, h4, fun f => ?_⟩
    obtain ⟨E, hE, hEt, hEi, hEs, hEx, hEf⟩ := exists_faceEmbedding T f
    obtain ⟨N, v, hv, hd, hcov⟩ := h5 f
    have himg : ∀ i,
        (fun t => E (v i (projIcc 0 1 zero_le_one t))) '' Icc 0 1 = E '' range (v i) := by
      intro i
      ext p
      constructor
      · rintro ⟨t, -, rfl⟩
        exact ⟨_, mem_range_self _, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, t.2, by simp only [projIcc_val]⟩
    refine ⟨N, fun i t => E (v i (projIcc 0 1 zero_le_one t)), fun i => ?_, fun i j hij => ?_, ?_⟩
    · obtain ⟨hc, hi, hp, k, l, hkl, h0, h1⟩ := hv i
      refine ⟨(hE.continuous.comp (hc.comp continuous_projIcc)).continuousOn, fun s hs t ht e => ?_,
        fun t ht => (hEi _).2 (hp _ ?_ ?_), k, l, hkl, (hEs _ k).2 ?_, (hEs _ l).2 ?_⟩
      · have := hi (hE.injective e)
        rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
        exact congrArg Subtype.val this
      · rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
        exact fun e => ht.1.ne' (congrArg Subtype.val e)
      · rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
        exact fun e => ht.2.ne (congrArg Subtype.val e)
      · rw [projIcc_left]
        exact h0
      · rw [projIcc_right]
        exact h1
    · show Disjoint ((fun t => E (v i (projIcc 0 1 zero_le_one t))) '' Icc 0 1)
        ((fun t => E (v j (projIcc 0 1 zero_le_one t))) '' Icc 0 1)
      rw [himg, himg]
      exact (disjoint_image_iff hE.injective).2 (hd hij)
    · rw [iUnion_congr himg, ← image_iUnion, ← hcov]
      ext p
      constructor
      · rintro ⟨hp, hp'⟩
        obtain ⟨x, rfl⟩ := hEx p hp (hm h4 f p hp')
        exact ⟨x, by rw [mem_preimage, mem_preimage, hEf]; exact hp', rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage, mem_preimage, hEf] at hx
        exact ⟨hEt x, hx⟩

end Published2.Links.IdealTriangulation

end
