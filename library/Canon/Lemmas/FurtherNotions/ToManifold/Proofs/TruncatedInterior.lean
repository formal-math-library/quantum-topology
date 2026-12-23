/-
The manifold glued from truncated tetrahedra and its interior.
-/
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.GluingLevel
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.InteriorExtend
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.Stretching
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.Topology.CompactQuotient

/-!
# The manifold glued from truncated tetrahedra

If the space of a gluing without its vertices is the interior of a compact 3-manifold, the truncated
tetrahedra are glued to this manifold, and the boundary consists of the truncation triangles.

## Main results

* `FurtherNotions.ToManifold.exists_homeomorph_truncatedSpace`
-/

noncomputable section

open Set Function Topology FurtherTheory TetrahedralGluing TopManifold
open scoped unitInterval

namespace FurtherNotions.ToManifold

universe u

variable {τ : Type} [Finite τ] (K : TetrahedralGluing τ)

/-- The truncation triangles are stretched onto the level. -/
theorem rootHeight_stretch_eq {p : K.truncatedSpace} (hp : K.collapseTriangles p ∈ K.idealVertices)
    (r : I) : K.rootHeight univ (stretch K r p) = (r + 2) / 3 := by
  have hG : ∀ a k, (allTruncated K).truncated a k := fun _ _ => trivial
  have h0 := r.2.1
  obtain ⟨p, rfl⟩ := Quot.exists_rep p
  obtain ⟨k, -, hk⟩ := (slideGlued_one_mem_iff (allTruncated K) hG p).1 hp
  have hc : slide r p.2.1 k = (r + 2) / 3 := by
    rw [slide_corner p.2.2.1 (by rw [hk]; norm_num) (piece_ne_one _ hG p k), hk]
    ring
  refine (K.pieceHeight_eq univ _ (a := k) trivial ?_).trans hc
  refine le_trans ?_ hc.ge
  linarith

/-- A point moves continuously while it is stretched. -/
theorem continuous_stretch_apply (p : K.truncatedSpace) : Continuous fun r => stretch K r p := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep p
  refine continuous_quot_mk.comp (g := Quot.mk _) (f := fun r : I => slidePiece (allTruncated K)
    (fun _ _ => trivial) (by linarith [r.2.1]) r.2.2 p) ?_
  refine (@continuous_sigmaMk τ (fun _ => ↥(stdSimplex ℝ (Fin 4))) _ p.1).comp
    (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  exact continuous_slide (x := fun _ : I => p.2.1) continuous_subtype_val
    (fun _ => continuous_const) (fun _ => piece_ne_one (allTruncated K) (fun _ _ => trivial) p) i

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]

/-- Off the vertices the collapse of the truncation triangles is a homeomorphism. -/
theorem exists_homeomorph_collapse :
    ∃ f : ↥(K.collapseTriangles ⁻¹' K.idealVerticesᶜ) ≃ₜ ↥(K.idealVerticesᶜ),
      ∀ p, (f p : K.space) = K.collapseTriangles p := by
  have := K.t2Space_space
  have hq : IsQuotientMap K.collapseTriangles := .of_compact_t2 (continuous_stretch K 1)
    (slideGlued_surjective (allTruncated K) fun _ _ => trivial)
  have hr := hq.restrictPreimage_isOpen (s := K.idealVerticesᶜ)
    (isClosed_of_subset_idealVertices subset_rfl).isOpen_compl
  let F := hr.homeomorphOfKerEq IsQuotientMap.id fun p q => ⟨fun h =>
    Subtype.ext (eq_of_stretch_eq K (r := 1) p.2 (congrArg Subtype.val h)), congrArg _⟩
  exact ⟨F.symm, fun p => congrArg Subtype.val
    (F.symm_apply_eq.2 (hr.homeomorphOfKerEq_apply IsQuotientMap.id _ p).symm)⟩

/-- The truncated tetrahedra contain no vertices. -/
theorem stretch_zero_notMem (p : K.truncatedSpace) : stretch K 0 p ∉ K.idealVertices := by
  rintro ⟨c, hc⟩
  refine (K.rootHeight_lt_one_iff univ _).1 ((rootHeight_stretch_le K 0 p).trans_lt ?_) c trivial
    hc.symm
  norm_num

omit [CompactSpace M] in
/-- The boundary of the manifold glued from truncated tetrahedra is made of the truncation
triangles. -/
theorem mem_boundary_truncatedSpace (hT : IsTopologicalManifold 3 K.truncatedSpace)
    (hM : IsTopologicalManifold 3 M)
    (e : ↥(K.idealVerticesᶜ) ≃ₜ ↥(boundary 3 M)ᶜ) (p : K.truncatedSpace) :
    p ∈ boundary 3 K.truncatedSpace ↔ K.collapseTriangles p ∈ K.idealVertices := by
  have hV : IsOpen (K.idealVerticesᶜ : Set K.space) :=
    (isClosed_of_subset_idealVertices subset_rfl).isOpen_compl
  by_cases hp : K.collapseTriangles p ∈ K.idealVertices
  · refine iff_of_true ((hT.mem_boundary_iff p).2 fun ⟨c, hc⟩ => ?_) hp
    let i : K.truncatedSpace → M := fun q => e ⟨stretch K 0 q, stretch_zero_notMem K q⟩
    have hi : Continuous i := continuous_subtype_val.comp
      (e.continuous.comp ((continuous_stretch K 0).subtype_mk _))
    have hinj : Injective i := fun q q' h => eq_of_stretch_eq K (stretch_zero_notMem K q)
      (congrArg Subtype.val (e.injective (Subtype.ext h)))
    have ho := (isOpen_image_and_exists_chart_of_injOn hM c.open_target (f := i ∘ c.symm)
      (hi.comp_continuousOn c.continuousOn_symm) (hinj.injOn.comp c.symm.injOn (mapsTo_univ _ _))).1
    have hW := hV.isOpenEmbedding_subtypeVal.isOpenMap _
      (ho.preimage (continuous_subtype_val.comp e.continuous))
    have h0 : (0 : I) ∈ closure (Ioi 0) :=
      (closure_Ioi' (a := (0 : I)) ⟨1, show (0 : I) < 1 from zero_lt_one⟩).ge (mem_Ici.2 le_rfl)
    obtain ⟨r, ⟨z, ⟨x, hx, hxz⟩, hz⟩, hr⟩ := mem_closure_iff.1 h0 _
      (hW.preimage (continuous_stretch_apply K p))
      ⟨⟨_, stretch_zero_notMem K p⟩, ⟨c p, c.map_source hc, congrArg i (c.left_inv hc)⟩, rfl⟩
    have h := rootHeight_stretch_le K 0 (c.symm x)
    have hzx : z = ⟨stretch K 0 (c.symm x), stretch_zero_notMem K _⟩ :=
      e.injective (Subtype.ext hxz.symm)
    have hz' : stretch K 0 (c.symm x) = stretch K r p := (congrArg Subtype.val hzx).symm.trans hz
    rw [hz', rootHeight_stretch_eq K hp] at h
    have : (0 : ℝ) < r := hr
    have : ((0 : I) : ℝ) = 0 := rfl
    linarith
  · refine iff_of_false ?_ hp
    obtain ⟨f, -⟩ := exists_homeomorph_collapse K
    have hf : IsOpenEmbedding fun q => (e (f q) : M) :=
      hM.isClosed_boundary.isOpen_compl.isOpenEmbedding_subtypeVal.comp
        (e.isOpenEmbedding.comp f.isOpenEmbedding)
    rw [mem_boundary_iff_of_piece (hV.preimage (continuous_stretch K 1)) hf ⟨p, hp⟩]
    exact (e (f ⟨p, hp⟩)).2

/-- **The manifold glued from truncated tetrahedra.**  If the glued space without its vertices is
the interior of a compact manifold, there is a homeomorphism of the glued truncated tetrahedra with
this manifold that, on a given closed set off the truncation triangles, is given by the collapse of
these triangles. -/
theorem exists_homeomorph_truncatedSpace (hM : IsTopologicalManifold 3 M)
    (e : ↥(K.idealVerticesᶜ) ≃ₜ ↥(boundary 3 M)ᶜ) {C : Set K.truncatedSpace}
    (hC : IsClosed C) (hCV : ∀ p ∈ C, K.collapseTriangles p ∉ K.idealVertices) :
    ∃ φ : K.truncatedSpace ≃ₜ M, ∀ p hp, φ p = e ⟨K.collapseTriangles p, hCV p hp⟩ := by
  obtain ⟨t₀, ht₀, ht⟩ := exists_homeomorph_rootHeight K hM e
  obtain ⟨ψ⟩ := ht (max ((t₀ + 1) / 2) (2 / 3)) (lt_max_of_lt_left (by linarith))
    (max_lt (by linarith) (by norm_num))
  obtain ⟨χ⟩ := nonempty_homeomorph_level K (le_max_right ((t₀ + 1) / 2) (2 / 3))
    (max_lt (by linarith) (by norm_num))
  have hT := hM.of_homeomorph (χ.trans ψ).symm
  have hb := mem_boundary_truncatedSpace K hT hM e
  obtain ⟨f, hf⟩ := exists_homeomorph_collapse K
  have hc : (boundary 3 K.truncatedSpace)ᶜ = K.collapseTriangles ⁻¹' K.idealVerticesᶜ :=
    Set.ext fun p => not_congr (hb p)
  obtain ⟨φ, hφ⟩ := exists_homeomorph_eqOn hT hM ((Homeomorph.setCongr hc).trans (f.trans e)) hC
    (Set.disjoint_left.2 fun p hp h => hCV p hp ((hb p).1 h))
  refine ⟨φ, fun p hp => (hφ ⟨p, fun h => hCV p hp ((hb p).1 h)⟩ hp).trans ?_⟩
  exact congrArg (fun z => (e z : M)) (Subtype.ext (hf _))

end FurtherNotions.ToManifold
