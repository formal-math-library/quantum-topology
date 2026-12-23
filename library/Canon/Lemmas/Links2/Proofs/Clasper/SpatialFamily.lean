import Canon.DGGPR.Proofs.Spanning.Finger.Squash
import Canon.Lemmas.Links2.Proofs.Clasper.YGraphFamily
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.SpatialFamily

/-!
# Y-graphs in space, off a link

In `Canon.YGraphModel.IsSpatialFamily` an open part `W` of the standard handlebody of genus three is
embedded in space several times, off a link.  This means that every handlebody in `W` gives a Y-link
in the complement of the link.  If `W` is the whole handlebody, the embeddings are a Y-link
themselves.

## Main results

* `Published2.Links.Clasper.isSpatialFamily_iff`: embeddings of an open part of the handlebody.
* `Published2.Links.Clasper.isSpatialFamily_yGraphDomain_iff`: embeddings of the whole handlebody.
-/

open Set Function Clasper
open scoped Manifold ContDiff

namespace Published2.Links.Clasper

/-- Disjoint embedded handlebodies off a set `γ` are exactly the embedded handlebodies that have a
surgery link in common with a Y-link off `γ`. -/
theorem isYGraphFamily_iff_of_disjoint {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {γ : Set M} {ι : Type*} [Finite ι] {e : ι → EuclideanSpace ℝ (Fin 3) → M}
    (hγ : ∀ i, Disjoint (e i '' Canon.yGraphDomain) γ) :
    Canon.IsYGraphFamily o.toOther e ↔ ∃ G : ι → GraphClasper o γ, IsSameYGraphs G e := by
  refine ⟨fun he => ?_, fun ⟨_, _, _, _, h, _⟩ => h.1⟩
  obtain ⟨G₀, κ₀, τ, -, h, -⟩ := isYGraphFamily_iff.1 he
  obtain ⟨G, κ, hκ, hs, -⟩ := exists_isSurgeryLink h hγ
  exact ⟨G, κ, τ, hκ, h, hs⟩

variable {K : Canon.Link} {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin 3))}
  {E : Fin d → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Every embedded handlebody in `W` gives a family of disjoint embedded handlebodies. -/
theorem isYGraphFamily_comp (h : Canon.YGraphModel.IsSpatialFamily K W E)
    {S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : Canon.IsYGraph (Canon.standardOrientation 3) S) (hSW : S '' Canon.yGraphDomain ⊆ W) :
    Canon.IsYGraphFamily (Canon.standardOrientation 3) fun i => E i ∘ S := by
  refine ⟨fun i => hS.comp_of_subset hSW (h.injOn i) (h.isLocalDiffeomorphAt i) (h.orientation i),
    fun i j hij => ?_⟩
  simp only [image_comp]
  exact (h.disjoint hij).mono (image_mono hSW) (image_mono hSW)

/-- The images of a handlebody in `W` are off the link. -/
theorem disjoint_comp (h : Canon.YGraphModel.IsSpatialFamily K W E)
    {S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hSW : S '' Canon.yGraphDomain ⊆ W) (i : Fin d) :
    Disjoint ((E i ∘ S) '' Canon.yGraphDomain) K.image := by
  rw [image_comp]
  exact (disjoint_left.2 (forall_mem_image.2 (h.notMem i))).mono_left (image_mono hSW)

/-- **A handlebody in the embedded part.**  Every embedded handlebody in `W` gives a Y-link in the
complement of the link. -/
theorem exists_isSameYGraphs_comp (h : Canon.YGraphModel.IsSpatialFamily K W E)
    {S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : Canon.IsYGraph (Canon.standardOrientation 3) S) (hSW : S '' Canon.yGraphDomain ⊆ W) :
    ∃ G : Fin d → GraphClasper (Manifold.Orientation.euclidean 3) K.image, IsSameYGraphs G fun i => E i ∘ S := by
  refine (isYGraphFamily_iff_of_disjoint (disjoint_comp h hSW)).1 ?_
  rw [Manifold.Orientation.toOther_euclidean]
  exact isYGraphFamily_comp h hS hSW

/-- Through every point of an open set there is an embedded handlebody in the set. -/
theorem exists_isYGraph_apply_zero (hW : IsOpen W) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ W) :
    ∃ S, Canon.IsYGraph (Canon.standardOrientation 3) S ∧ S '' Canon.yGraphDomain ⊆ W ∧ S 0 = x := by
  obtain ⟨ε, hε, hW⟩ := Metric.isOpen_iff.1 hW x hx
  set b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) ε
  have hb : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  refine ⟨fun p => b p + x, ?_, ?_, ?_⟩
  · rw [← Manifold.Orientation.toOther_euclidean]
    refine isYGraph_of_preservesAt (fun p _ q _ h => b.injOn (hb ▸ mem_univ p) (hb ▸ mem_univ q)
      (add_right_cancel h)) (OpenPartialHomeomorph.contDiff_univBall.add contDiff_const).contMDiff.contMDiffOn
      fun p _ => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [fderiv_add_const]
    exact DGGPR.Finger.det_fderiv_univBall_pos hε p
  · rintro _ ⟨p, -, rfl⟩
    refine hW ?_
    have h := b.map_source (hb ▸ mem_univ p)
    rw [OpenPartialHomeomorph.univBall_target _ hε] at h
    simpa using h
  · show b 0 + x = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, zero_add]

/-- **Embeddings of a part of the handlebody.**  The maps `E i` embed the open part `W` of the
handlebody in space with disjoint images off the link if they are injective on `W`, with disjoint
images, and every embedded handlebody in `W` gives a Y-link in the complement of the link. -/
theorem isSpatialFamily_iff : Canon.YGraphModel.IsSpatialFamily K W E ↔
    IsOpen W ∧ W ⊆ Canon.yGraphDomain ∧ (∀ i, InjOn (E i) W) ∧
      (Pairwise fun i j => Disjoint (E i '' W) (E j '' W)) ∧
      ∀ S, Canon.IsYGraph (Canon.standardOrientation 3) S → S '' Canon.yGraphDomain ⊆ W →
        (∀ i, Disjoint ((E i ∘ S) '' Canon.yGraphDomain) K.image) ∧
          ∃ G : Fin d → GraphClasper (Manifold.Orientation.euclidean 3) K.image,
            IsSameYGraphs G fun i => E i ∘ S := by
  refine ⟨fun h => ⟨h.isOpen, h.subset_domain, h.injOn, h.disjoint, fun S hS hSW =>
    ⟨disjoint_comp h hSW, exists_isSameYGraphs_comp h hS hSW⟩⟩, fun ⟨hW, hWD, hE, hEd, h⟩ => ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Canon.yGraphDomain := fun j hj => by
    have := hj.1
    norm_num at this
  have key : ∀ i, ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (E i) x ∧
      Canon.PreservesOrientationAt (Canon.standardOrientation 3) (Canon.standardOrientation 3) (E i) x ∧
        E i x ∉ K.image := by
    intro i x hx
    obtain ⟨S, hS, hSW, rfl⟩ := exists_isYGraph_apply_zero hW hx
    obtain ⟨hK, hG⟩ := h S hS hSW
    have hES := (isYGraphFamily_iff_of_disjoint hK).2 hG
    rw [Manifold.Orientation.toOther_euclidean] at hES
    have h1 := (hES.yGraph i).isLocalDiffeomorphAt 0 h0
    have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hS.isLocalDiffeomorphAt 0 h0) h1
    refine ⟨h2, ?_, disjoint_left.1 (hK i) (mem_image_of_mem _ h0)⟩
    have ho : ∀ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)),
        (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f p ↔
          Canon.PreservesOrientationAt (Canon.standardOrientation 3) (Canon.standardOrientation 3) f p := by
      intro f p
      rw [← Manifold.Orientation.toOther_euclidean]
      exact Manifold.Orientation.preservesAt_iff_other _ _ f p
    exact (ho _ _).1 (((ho S 0).2 (hS.orientation 0 h0)).of_comp_right
      ((ho (E i ∘ S) 0).2 ((hES.yGraph i).orientation 0 h0)) (h2.mdifferentiableAt (by simp))
      ((hS.isLocalDiffeomorphAt 0 h0).mdifferentiableAt (by simp)))
  exact ⟨hW, hWD, hE, hEd, fun i x hx => (key i x hx).1, fun i x hx => (key i x hx).2.1,
    fun i x hx => (key i x hx).2.2⟩

/-- **The whole handlebody.**  Embeddings of the whole handlebody in space, with disjoint images off
a link, are the embedded handlebodies off the link that have a surgery link in common with a Y-link
in its complement. -/
theorem isSpatialFamily_yGraphDomain_iff :
    Canon.YGraphModel.IsSpatialFamily K Canon.yGraphDomain E ↔
      (∀ i, Disjoint (E i '' Canon.yGraphDomain) K.image) ∧
        ∃ G : Fin d → GraphClasper (Manifold.Orientation.euclidean 3) K.image, IsSameYGraphs G E := by
  refine ⟨fun h => ⟨disjoint_comp (S := id) h (by rw [image_id]),
    exists_isSameYGraphs_comp h (S := id) ?_ (by rw [image_id])⟩, fun ⟨hK, hG⟩ => ?_⟩
  · exact ⟨Canon.isOpen_yGraphDomain.isOpenEmbedding_subtypeVal, fun p _ =>
      (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph p, fun p _ => Canon.preservesOrientationAt_id p⟩
  · have h := (isYGraphFamily_iff_of_disjoint hK).2 hG
    rw [Manifold.Orientation.toOther_euclidean] at h
    exact ⟨Canon.isOpen_yGraphDomain, subset_rfl, fun i p hp q hq hpq =>
      congrArg Subtype.val ((h.yGraph i).isOpenEmbedding.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq),
      h.disjoint, fun i => (h.yGraph i).isLocalDiffeomorphAt, fun i => (h.yGraph i).orientation,
      fun i p hp => disjoint_left.1 (hK i) (mem_image_of_mem _ hp)⟩

end Published2.Links.Clasper
