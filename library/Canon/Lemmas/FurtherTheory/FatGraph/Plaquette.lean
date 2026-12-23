import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.DefectTQFT.AGS.StandardModelEmbedding
import Canon.Lemmas.Surface.TypeCompact

/-!
# The plaquettes of a fat graph on a closed surface

On a closed surface a plaquette has no puncture.  The thickened graph of the standard pattern has
one end, so on a connected closed surface it leaves out one closed disc.

## Main results

* `FurtherTheory.FatGraph.isEmpty_homeomorph_puncturedDisc`: a punctured disc is not
  compact.
* `FurtherTheory.FatGraph.isFatGraphEmbedding_of_compl`: on a closed surface a thickened graph
  that leaves out one closed disc is a fat graph.
* `FurtherTheory.FatGraph.nonempty_compl_homeomorph`: a fat graph of the standard pattern on a
  closed surface of positive genus leaves out one closed disc.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph

open DefectTQFT.AGS

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed disc without its centre is not compact. -/
theorem isEmpty_homeomorph_puncturedDisc {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsEmpty (X ≃ₜ ↥(closedBall (0 : Plane) 1 \ {0})) := ⟨fun h => by
  have := h.compactSpace
  have hc : IsClosed (closedBall (0 : Plane) 1 \ {0}) :=
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have h0 : (0 : Plane) ∈ closure (ball (0 : Plane) 1 ∩ {0}ᶜ) :=
    (dense_compl_singleton (0 : Plane)).open_subset_closure_inter isOpen_ball
      (mem_ball_self one_pos)
  have hsub : ball (0 : Plane) 1 ∩ {0}ᶜ ⊆ closedBall 0 1 \ {0} := fun x hx =>
    ⟨ball_subset_closedBall hx.1, hx.2⟩
  exact (closure_minimal hsub hc h0).2 rfl⟩

/-- A set that is a plaquette and compact is a closed disc. -/
theorem nonempty_homeomorph_of_isPlaquette {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : IsPlaquette X) : Nonempty (X ≃ₜ closedBall (0 : Plane) 1) :=
  h.resolve_right fun ⟨f⟩ => isEmpty_homeomorph_puncturedDisc.false f

variable {n : ℕ} {P : Surface.GluingPattern n} {S : Type*} [TopologicalSpace S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) 1 S]

/-- On a closed surface an embedded thickened graph that leaves out one closed disc is a fat
graph. -/
theorem isFatGraphEmbedding_of_compl [CompactSpace S] {o : Manifold.Orientation (𝓡 2) S}
    {e : C(GluingPattern.Carrier.{0} P, S)} (he : IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph (FactorizationHomology.orthantCorners ∅) (𝓡 2) ∞ e)
    (hr : (Manifold.orientationOfAtlasEq (I := FactorizationHomology.orthantCorners ∅)
      (GluingPattern.atlas_eq_proj.{0} P)
      ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses o e)
    (h : Nonempty (↥(range e)ᶜ ≃ₜ closedBall (0 : Plane) 1)) : IsFatGraphEmbedding o e := by
  refine ⟨he, hd, hr, isClosed_closure.isCompact, fun x hx => Or.inl ?_⟩
  obtain ⟨φ⟩ := h
  have : PreconnectedSpace ↥(closedBall (0 : Plane) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have hc : IsPreconnected (range e)ᶜ := by
    have := φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  rw [hc.connectedComponentIn hx]
  exact ⟨φ⟩

/-- The points of the plane with norm in an interval of positive numbers form a connected set. -/
theorem isPreconnected_norm_mem {t : Set ℝ} (ht : IsPreconnected t) (hpos : t ⊆ Ioi 0) :
    IsPreconnected {x : Plane | ‖x‖ ∈ t} := by
  have hs : IsPreconnected (sphere (0 : Plane) 1) := isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1
  have h : {x : Plane | ‖x‖ ∈ t} =
      (fun q : ℝ × Plane => q.1 • q.2) '' (t ×ˢ sphere (0 : Plane) 1) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_sphere_zero_iff_norm, Prod.exists]
    refine ⟨fun hx => ⟨‖x‖, ‖x‖⁻¹ • x, ⟨hx, ?_⟩, ?_⟩, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (mem_Ioi.1 (hpos hx)).ne']
    · rw [smul_smul, mul_inv_cancel₀ (mem_Ioi.1 (hpos hx)).ne', one_smul]
    · rintro ⟨r, u, ⟨hr, hu⟩, rfl⟩
      rwa [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (mem_Ioi.1 (hpos hr))]
  rw [h]
  exact (ht.prod hs).image _ continuous_smul.continuousOn

/-- The plane annulus `1 < ‖x‖ < r` is connected. -/
theorem isPreconnected_annulus (r : ℝ) : IsPreconnected (ball (0 : Plane) r \ closedBall 0 1) := by
  convert isPreconnected_norm_mem (isPreconnected_Ioo (a := (1 : ℝ)) (b := r))
    fun x hx => zero_lt_one.trans hx.1 using 1
  ext x
  simp [and_comm]

/-- A space that is a closed surface less a closed disc has one end: embedded openly in a connected
compact space, it has a connected complement. -/
theorem isPreconnected_compl_range {U Y X : Type*} [TopologicalSpace U] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] {D : Plane → Y} (hD : IsOpenEmbedding D) {J : U → Y}
    (hJ : IsOpenEmbedding J) (hJr : range J = (D '' closedBall 0 1)ᶜ) {e : U → X}
    (he : IsOpenEmbedding e) : IsPreconnected (range e)ᶜ := by
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed he.isOpen_range.isClosed_compl).2
    fun u v hu hv hK huv => ?_
  obtain ⟨V₁, V₂, hV₁, hV₂, huV, hvV, hV⟩ := normal_separation hu hv huv
  have hKV : (range e)ᶜ ⊆ V₁ ∪ V₂ := hK.trans (union_subset_union huV hvV)
  have hL : IsCompact (e ⁻¹' (V₁ ∪ V₂)ᶜ) :=
    he.isInducing.isCompact_preimage' (hV₁.union hV₂).isClosed_compl.isCompact
      (compl_subset_comm.1 hKV)
  have hT : closedBall (0 : Plane) 1 ⊆ D ⁻¹' (J '' (e ⁻¹' (V₁ ∪ V₂)ᶜ))ᶜ := fun z hz h => by
    obtain ⟨m, -, hm⟩ := h
    exact (hJr ▸ mem_range_self m : J m ∈ (D '' closedBall 0 1)ᶜ) (hm ▸ mem_image_of_mem D hz)
  obtain ⟨δ, hδ, hδT⟩ := (isCompact_closedBall (0 : Plane) 1).exists_thickening_subset_open
    ((hL.image hJ.continuous).isClosed.isOpen_compl.preimage hD.continuous) hT
  rw [thickening_closedBall hδ zero_le_one] at hδT
  have hsub : closedBall (0 : Plane) 1 ⊆ ball 0 (δ + 1) :=
    closedBall_subset_ball (by linarith)
  have hAJ : D '' (ball 0 (δ + 1) \ closedBall 0 1) ⊆ range J := by
    rw [hJr]
    rintro _ ⟨z, hz, rfl⟩ h
    exact hz.2 (hD.injective.mem_set_image.1 h)
  have hN : IsPreconnected (J ⁻¹' (D '' (ball 0 (δ + 1) \ closedBall 0 1))) := by
    rw [← hJ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hAJ]
    exact (isPreconnected_annulus _).image _ hD.continuous.continuousOn
  have hNV : e '' (J ⁻¹' (D '' (ball 0 (δ + 1) \ closedBall 0 1))) ⊆ V₁ ∪ V₂ := by
    rintro _ ⟨m, ⟨z, hz, hzm⟩, rfl⟩
    by_contra hm
    exact hδT hz.1 (hzm ▸ mem_image_of_mem J hm)
  have hC : IsCompact (J ⁻¹' (D '' ball 0 (δ + 1))ᶜ) :=
    hJ.isInducing.isCompact_preimage'
      (hD.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
      (hJr ▸ compl_subset_compl.2 (image_mono hsub))
  have key : ∀ W W' : Set X, IsOpen W → IsOpen W' → Disjoint W W' → (range e)ᶜ ⊆ W' ∪ W →
      e '' (J ⁻¹' (D '' (ball 0 (δ + 1) \ closedBall 0 1))) ⊆ W' →
      (range e)ᶜ ⊆ W' ∨ (range e)ᶜ ⊆ W := fun W W' hW hW' hd hK' hN' => by
    have h1 : W \ e '' (J ⁻¹' (D '' ball 0 (δ + 1))ᶜ) = (range e)ᶜ \ W' := by
      refine Subset.antisymm (fun x hx => ⟨?_, fun h => hd.ne_of_mem hx.1 h rfl⟩) fun x hx =>
        ⟨(hK' hx.1).resolve_left hx.2, fun h => hx.1 (image_subset_range _ _ h)⟩
      rintro ⟨m, rfl⟩
      have hm : J m ∈ D '' ball 0 (δ + 1) := by_contra fun h => hx.2 ⟨m, h, rfl⟩
      obtain ⟨z, hz, hzm⟩ := hm
      refine hd.ne_of_mem hx.1 (hN' ⟨m, ⟨z, ⟨hz, fun h => ?_⟩, hzm⟩, rfl⟩) rfl
      exact (hJr ▸ mem_range_self m : J m ∈ (D '' closedBall 0 1)ᶜ) (hzm ▸ mem_image_of_mem D h)
    have h2 : IsClopen ((range e)ᶜ \ W') :=
      ⟨he.isOpen_range.isClosed_compl.sdiff hW',
        h1 ▸ hW.sdiff (hC.image he.continuous).isClosed⟩
    rcases isClopen_iff.1 h2 with h | h
    · exact Or.inl (sdiff_eq_empty.1 h)
    · exact Or.inr fun x hx => (hK' hx).resolve_left (h.symm.subset (mem_univ x)).2
  have hends : (range e)ᶜ ⊆ V₁ ∨ (range e)ᶜ ⊆ V₂ := by
    rcases (hN.image _ he.continuous.continuousOn).subset_or_subset hV₁ hV₂ hV hNV with h | h
    · exact key V₂ V₁ hV₂ hV₁ hV.symm hKV h
    · exact (key V₁ V₂ hV₁ hV₂ hV (union_comm V₁ V₂ ▸ hKV) h).symm
  refine hends.imp (fun h x hx => (hK hx).resolve_right fun hxv => ?_)
    fun h x hx => (hK hx).resolve_left fun hxu => ?_
  · exact hV.ne_of_mem (h hx) (hvV hxv) rfl
  · exact hV.ne_of_mem (huV hxu) (h hx) rfl

/-- **One plaquette.** A fat graph of the standard pattern on a closed surface of positive genus
leaves out one closed disc. -/
theorem nonempty_compl_homeomorph {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [PreconnectedSpace S]
    {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} (hg : 0 < g)
    {e : C(GluingPattern.Carrier.{0} (standardPattern g), S)} (he : IsFatGraphEmbedding o e) :
    Nonempty (↥(range e)ᶜ ≃ₜ closedBall (0 : Plane) 1) := by
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  obtain ⟨D, -, J, hD, -, -, -, hJ, hJr, -, -⟩ :=
    exists_standardModel hg (isCompact_empty (X := GluingPattern.Carrier.{0} (standardPattern g)))
  have hc := isPreconnected_compl_range hD hJ hJr he.1
  obtain ⟨x, hx⟩ : (range e)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro h
    have : CompactSpace (GluingPattern.Carrier.{0} (standardPattern g)) :=
      ⟨he.1.isInducing.isCompact_iff.2 (by rw [image_univ, h]; exact isCompact_univ)⟩
    have hop : IsOpen (closedBall (0 : Plane) 1) := by
      rw [← preimage_image_eq (closedBall (0 : Plane) 1) hD.injective,
        ← compl_compl (D '' closedBall 0 1), ← hJr]
      exact (isCompact_range hJ.continuous).isClosed.isOpen_compl.preimage hD.continuous
    rcases isClopen_iff.1 (⟨isClosed_closedBall, hop⟩ : IsClopen (closedBall (0 : Plane) 1)) with
      h' | h'
    · exact (h' ▸ mem_closedBall_self zero_le_one : (0 : Plane) ∈ (∅ : Set Plane))
    · have h2 : EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∈ closedBall (0 : Plane) 1 :=
        h'.symm ▸ mem_univ _
      norm_num [mem_closedBall_zero_iff] at h2
  have := he.2.2.2.2 x hx
  rw [hc.connectedComponentIn hx] at this
  have : CompactSpace ↥(range e)ᶜ :=
    isCompact_iff_compactSpace.1 he.1.isOpen_range.isClosed_compl.isCompact
  exact nonempty_homeomorph_of_isPlaquette ‹_›

end FurtherTheory.FatGraph
