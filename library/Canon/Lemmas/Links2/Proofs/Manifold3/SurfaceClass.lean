/-
Homology classes represented by embedded surfaces: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold3.SurfaceClass
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Checks.Manifold3.Proofs.ThurstonNorm
import Canon.Lemmas.Links2.Proofs.Surface.ThurstonComplexity
import Canon.Lemmas.NormalSurfaces.Orientation.AffineClass
import Canon.Lemmas.SingularHomology.StandardSurfaceClass
import Canon.Lemmas.SingularHomology.SurfaceClassEverywhere

/-!
# Homology classes represented by embedded surfaces

`Canon.IsRepresentedBySurface S a` says that `S` is a closed orientable two-sided surface in a
3-manifold and that `a` is a sum of fundamental classes of its components.  The official
`AlgebraicTopology.IsSurfaceClass S α` says that `S` is a closed surface with a triangulation whose
signed triangles add up to `α`.

## Main results

* `Published2.Links.SurfaceClass.exists_pieces`: a surface that carries a class is a finite union of
  closed orientable surfaces.
* `Published2.Links.SurfaceClass.isFundamentalClass_iff`: the fundamental classes of a closed
  connected orientable surface are the classes that it carries.
* `Published2.Links.SurfaceClass.isRepresentedBySurface_iff`: the two notions agree for the
  two-sided subsets of a 3-manifold.
-/

open Set Topology AlgebraicTopology CategoryTheory

noncomputable section

namespace Published2.Links.SurfaceClass

/-- A connected surface that carries a class is orientable: the class orients it at every point. -/
theorem nonempty_orientation {T : Type} [TopologicalSpace T] [ConnectedSpace T]
    {α : singularHomology ℤ 2 T} (h : IsSurfaceClass (univ : Set T) α) :
    Nonempty (TopManifold.Orientation 2 T) := by
  have : T2Space T :=
    have := h.1
    (Homeomorph.Set.univ T).t2Space
  have : CompactSpace T := isCompact_univ_iff.1 h.isCompact
  refine (NormalSurfaces.nonempty_orientation_iff (TopManifold.isClosedManifold_of_compactSpace
    (exists_planeChart_of_homeomorph (Homeomorph.Set.univ T) h.2.1))).2
      ⟨_, h.span_toRelative, fun x => ⟨univ, isOpen_univ, mem_univ x,
        (ZeroSetChart.toRelative ℤ (univᶜ : Set T) 2).hom α, fun y hy => ?_⟩⟩
  have e : ZeroSetChart.toRelative ℤ (univᶜ : Set T) 2 ≫
      homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 2 =
        ZeroSetChart.toRelative ℤ ({y}ᶜ : Set T) 2 := by
    refine (ZeroSetChart.toRelative_naturality ℤ (ContinuousMap.id T) univᶜ {y}ᶜ
      (fun _ hz => compl_subset_compl.2 (singleton_subset_iff.2 hy) hz) 2).trans ?_
    rw [singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp]
  exact congrArg (fun f => f.hom α) e

/-- A connected surface that carries a class is a closed orientable surface of some genus. -/
theorem exists_isOfType {T : Type} [TopologicalSpace T] [ConnectedSpace T]
    {α : singularHomology ℤ 2 T} (h : IsSurfaceClass (univ : Set T) α) :
    ∃ g, Surface.IsOfType T g 0 0 := by
  have : T2Space T :=
    have := h.1
    (Homeomorph.Set.univ T).t2Space
  have : CompactSpace T := isCompact_univ_iff.1 h.isCompact
  have hchart := exists_planeChart_of_homeomorph (Homeomorph.Set.univ T) h.2.1
  have := TopManifold.secondCountableTopology_of_compactSpace_of_forall_exists_chart hchart
  obtain ⟨g, n, hg⟩ := Surface.exists_isOfType
    ((Export.isOrientableManifold_iff_orientation le_rfl).2
      ⟨TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart hchart,
        nonempty_orientation h⟩)
  exact ⟨g, hg.eq_zero_of_forall_isPlanarAt hchart ▸ hg⟩

/-- A surface that carries a class is a finite union of closed orientable surfaces. -/
theorem exists_pieces {X : Type} [TopologicalSpace X] {S : Set X} {α : singularHomology ℤ 2 X}
    (h : IsSurfaceClass S α) :
    ∃ (k : ℕ) (C : Fin k → Set S) (g : Fin k → ℕ), (∀ j, IsOpen (C j)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = univ ∧
        ∀ j, Surface.IsOfType (C j) (g j) 0 0 := by
  have : T2Space S := h.1
  have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
  let _ := (TopManifold.isClosedManifold_of_compactSpace h.2.1).chartedSpace
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  let e := (Finite.equivFin (ConnectedComponents S)).symm
  let C : Fin _ → Set S := fun j => ConnectedComponents.mk ⁻¹' {e j}
  have hopen : ∀ j, IsOpen (C j) := fun j =>
    (isOpen_discrete {e j}).preimage ConnectedComponents.continuous_coe
  have hdisj : Pairwise fun i j => Disjoint (C i) (C j) := fun i j hij =>
    (disjoint_singleton.2 (e.injective.ne hij)).preimage _
  have hcover : ⋃ j, C j = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨e.symm x, (e.apply_symm_apply _).symm⟩
  obtain ⟨γ, hγ, -⟩ := h.exists_sum_of_partition C hopen hdisj hcover
  have hconn : ∀ j, ConnectedSpace (C j) := fun j => by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e j)
    have hC : C j = connectedComponent x := by
      rw [← connectedComponents_preimage_singleton, hx]
    exact isConnected_iff_connectedSpace.1 (hC ▸ isConnected_connectedComponent)
  choose g hg using fun j => exists_isOfType (hγ j)
  exact ⟨_, C, g, hopen, hdisj, hcover, hg⟩

/-- The fundamental classes of a closed connected orientable surface are the classes that it
carries. -/
theorem isFundamentalClass_iff {T : Type} [TopologicalSpace T] {g : ℕ}
    (hT : Surface.IsOfType T g 0 0) {α : singularHomology ℤ 2 T} :
    Canon.IsFundamentalClass 2 T (otherHomologyEquiv 2 T α) ↔ IsSurfaceClass (univ : Set T) α := by
  refine ⟨fun ha => ?_, fun h => h.isFundamentalClass_other hT⟩
  obtain ⟨β, hβ⟩ :=
    exists_isSurfaceClass_of_isOfType (hT.of_homeomorph (Homeomorph.Set.univ T).symm)
  have hb := hβ.isFundamentalClass_other hT
  have : ConnectedSpace T := hT.connectedSpace
  obtain ⟨n, hn⟩ := hb.bijective.2 (otherHomologyEquiv 2 T α)
  obtain ⟨m, hm⟩ := ha.bijective.2 (otherHomologyEquiv 2 T β)
  have hmn : m * n = 1 := hb.bijective.1 (show (m * n) • otherHomologyEquiv 2 T β =
      (1 : ℤ) • otherHomologyEquiv 2 T β by
    rw [mul_zsmul, one_zsmul]; exact (congrArg (m • ·) hn).trans hm)
  have key : α = β ∨ α = -β := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmn with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl ((otherHomologyEquiv 2 T).injective (by rw [← hn]; simp))
    · exact Or.inr ((otherHomologyEquiv 2 T).injective
        (hn.symm.trans ((neg_one_zsmul _).trans ((otherHomologyEquiv 2 T).map_neg β).symm)))
  rcases key with rfl | rfl
  · exact hβ
  · exact hβ.neg

variable {W : Type} [TopologicalSpace W] {S : Set W} {α : singularHomology ℤ 2 W}

/-- **The represented classes agree.**  A subset `S` of a space represents a class in the sense of
the proofs if and only if the space is a 3-manifold, `S` is two-sided and `S` carries the class in
the official sense. -/
theorem isRepresentedBySurface_iff :
    Canon.IsRepresentedBySurface S (otherHomologyEquiv 2 W α) ↔
      TopManifold.IsTopologicalManifold 3 W ∧ Manifold3.IsTwoSided S ∧ IsSurfaceClass S α := by
  constructor
  · rintro ⟨hW, ⟨hScl, hor, h2⟩, k, C, γ, hfam, hγ, hsum⟩
    have : T2Space W := hW.t2Space
    have : CompactSpace S := hScl.1
    have hW' := TopManifold.IsTopologicalManifold.ofOther hW
    have hS' := TopManifold.IsTopologicalManifold.ofOther hor.1
    refine ⟨hW', (Manifold3.isTwoSided_iff_other hW' hS').2 h2, ?_⟩
    obtain ⟨D, hopen, hdisj, hcover, hD⟩ := ThurstonComplexity.exists_pieces hfam
    have htype : ∀ j, ∃ g, Surface.IsOfType (C j) g 0 0 := fun j => by
      obtain ⟨x, hx, hxj⟩ := hfam.2.subset (mem_range_self j)
      have hDx : D j = connectedComponent ⟨x, hx⟩ := Subtype.val_injective.image_injective
        ((hD j).trans (hxj.symm.trans (connectedComponentIn_eq_image hx)))
      have : ConnectedSpace (D j) :=
        isConnected_iff_connectedSpace.1 (hDx ▸ isConnected_connectedComponent)
      have : CompactSpace (D j) :=
        isCompact_iff_compactSpace.1 (hDx ▸ isClosed_connectedComponent.isCompact)
      have hemb := (hopen j).isOpenEmbedding_subtypeVal
      obtain ⟨g, n, hg⟩ := Surface.exists_isOfType (hor.of_isOpenEmbedding hemb)
      have hn : n = 0 := hg.eq_zero_of_forall_isPlanarAt fun y => by
        obtain ⟨c, hc⟩ := hScl.interior_eq_univ.symm.subset (mem_univ (y : S))
        exact ⟨(hemb.toOpenPartialHomeomorph Subtype.val).trans c, by simpa⟩
      exact ⟨g, (hn ▸ hg).of_homeomorph
        ((IsEmbedding.subtypeVal.homeomorphImage (D j)).trans (Homeomorph.setCongr (hD j)))⟩
    choose g hg using htype
    let δ : ∀ j, singularHomology ℤ 2 (C j) := fun j => (otherHomologyEquiv 2 (C j)).symm (γ j)
    have hδ : ∀ j, IsSurfaceClass (univ : Set (C j)) (δ j) := fun j =>
      (isFundamentalClass_iff (hg j)).1 (by
        rw [(otherHomologyEquiv 2 (C j)).apply_symm_apply]
        exact hγ j)
    let ι : ∀ j, C(C j, W) := fun j => ⟨Subtype.val, continuous_subtype_val⟩
    have hmap : ∀ j, IsSurfaceClass (C j) ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ι j))).hom (δ j)) := fun j => by
      have h := (hδ j).map (ι j) IsEmbedding.subtypeVal
      rwa [show ι j '' univ = C j from image_univ.trans Subtype.range_coe] at h
    have hCS : ⋃ j, C j = S := by
      rw [← iUnion_congr hD, ← image_iUnion, hcover, image_univ, Subtype.range_coe]
    have hα : α = ∑ j, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ι j))).hom (δ j) := by
      refine (otherHomologyEquiv 2 W).injective (hsum.trans (Eq.symm ?_))
      refine (map_sum (otherHomologyEquiv 2 W).toAddMonoidHom _ _).trans
        (Finset.sum_congr rfl fun j _ => ?_)
      refine (otherHomologyEquiv_naturality (ι j) 2 (δ j)).trans ?_
      rw [(otherHomologyEquiv 2 (C j)).apply_symm_apply]
    rw [hα, ← hCS]
    refine Checks.SurfaceDuality.isSurfaceClass_iUnion hmap fun i j hij => ?_
    change Disjoint (C i) (C j)
    rw [← hD i, ← hD j]
    exact (disjoint_image_iff Subtype.val_injective).2 (hdisj hij)
  · rintro ⟨hW, h2, h⟩
    obtain ⟨k, C, g, hopen, hdisj, hcover, hg⟩ := exists_pieces h
    have : T2Space S := h.1
    have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
    have := TopManifold.secondCountableTopology_of_compactSpace_of_forall_exists_chart h.2.1
    exact (h.representedBySurface hW.toOther ⟨k, C, g, 0, hopen, hdisj, hcover, hg, rfl⟩
      ((Manifold3.isTwoSided_iff_other hW
        (TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart h.2.1)).1 h2)).1

end Published2.Links.SurfaceClass
