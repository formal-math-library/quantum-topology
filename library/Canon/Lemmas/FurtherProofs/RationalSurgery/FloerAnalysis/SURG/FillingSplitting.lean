/-
The Heegaard splitting of a filling along the surface of a tube with tunnels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TunnelSurface
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Filling
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.TunnelFilling.Neighbourhood
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.TunnelFilling.Splitting
import Canon.Manifold3.HeegaardSplitting

/-!
# The splitting of a filling

The exterior of a tube with tunnels and the new solid torus with the same tunnels split every
filling of the knot, with the surface of the tube with tunnels as their common surface.

## Main definitions and results

* `FloerAnalysis.Surgery.Filling.lowerBody`, `FloerAnalysis.Surgery.Filling.upperBody`: the two
  pieces.
* `FloerAnalysis.Surgery.Filling.isSmoothHeegaardSplitting`: they split the filling.
* `FloerAnalysis.Surgery.Filling.extend_mem_upperBody_iff`: where the points of the complement go.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold3 Manifold3.TunnelFilling
  FurtherProofs.RationalSurgery.Manifold3.TunnelFilling Manifold3.SurgeryData

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Filling

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {p q r s : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} (F : Filling oY T p q r s M oM) {t : ℕ}
  {φ : Fin t → E3 → Y}

/-- The extension of the embedding is a local diffeomorphism on the complement. -/
theorem isLocalDiffeomorphAt_extend {y : Y} (hy : y ∈ K.complement) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F.extend y := by
  obtain ⟨oU, -, ho⟩ := F.orientation
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Subtype.val) (w := ⟨y, hy⟩)
    (Manifold.isLocalDiffeomorph_subtype_val K.complement _) ?_
  rw [show F.extend ∘ Subtype.val = F.e from funext F.extend_apply]
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => F.contMDiff_e z)
    (bijective_mfderiv_of_preservesAt (ho _))

/-- The extension of the embedding is injective on the complement. -/
theorem extend_injOn : InjOn F.extend K.complement := fun x hx y hy h => by
  rw [F.extend_apply ⟨x, hx⟩, F.extend_apply ⟨y, hy⟩] at h
  exact congrArg Subtype.val (F.isOpenEmbedding.injective h)

/-- The extension of the embedding preserves orientation on the complement. -/
theorem preservesAt_extend {y : Y} (hy : y ∈ K.complement) :
    oY.PreservesAt oM F.extend y := by
  obtain ⟨oU, hU, ho⟩ := F.orientation
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
    (w := (⟨y, hy⟩ : K.complement))
    (hU _) ?_ ((F.isLocalDiffeomorphAt_extend hy).mdifferentiableAt (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) K.complement _).mdifferentiableAt
      (by simp))
  rw [show F.extend ∘ Subtype.val = F.e from funext F.extend_apply]
  exact ho _

/-- The lower piece: the image of the exterior of the tube with its tunnels. -/
def lowerBody (φ : Fin t → E3 → Y) : Set M :=
  F.extend '' tunnelExterior T φ

/-- The upper piece: the new solid torus with the same tunnels. -/
def upperBody (φ : Fin t → E3 → Y) : Set M :=
  F.solidTorus ∪ ⋃ i, F.extend '' (φ i '' tunnelPiece)

/-- A point of the complement goes into the new solid torus exactly from the old closed tube. -/
theorem extend_mem_solidTorus_iff {y : Y} (hy : y ∈ K.complement) :
    F.extend y ∈ F.solidTorus ↔ y ∈ T.closedTube := by
  rw [F.extend_apply ⟨y, hy⟩]
  simp only [solidTorus, Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hx0 : x.2 ≠ 0 := fun h0 => core_notMem_range F.isOpenEmbedding.isEmbedding.isInducing
      (fun _ => F.contMDiff_h.continuous) F.glue' (0 : Fin 1) x.1
      ⟨_, hxy.symm.trans (congrArg F.h (Prod.ext rfl h0 : x = (x.1, 0)))⟩
    obtain ⟨y', t₁, w₁, h1, h2, h3⟩ := exists_tube_eq F.glue' (0 : Fin 1) hx0
    obtain rfl := F.isOpenEmbedding.injective (hxy.symm.trans h1)
    exact ⟨0, (t₁, w₁), h3.trans_le hx, h2.symm⟩
  · rintro ⟨i, ⟨t₁, w₁⟩, hx, hxy⟩
    obtain ⟨x, h1, h2⟩ :=
      exists_apply_eq (fun _ : Fin 1 => F.det) F.glue' i ⟨y, hy⟩ hxy.symm
    exact ⟨x, h2.trans_le hx, h1.symm⟩

variable (hφ : IsTunnelCharts T.closedTube φ)

include hφ

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The pieces of the tunnels lie in the complement of the knot. -/
theorem image_tunnelPiece_subset_complement (i : Fin t) :
    φ i '' tunnelPiece ⊆ K.complement := by
  rintro _ ⟨x, hx, rfl⟩
  exact apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i) hx.2.le

/-- **A point of the complement goes into the upper piece exactly from the tube with tunnels.** -/
theorem extend_mem_upperBody_iff {y : Y} (hy : y ∈ K.complement) :
    F.extend y ∈ F.upperBody φ ↔ y ∈ tunnelBody T φ := by
  rw [upperBody, tunnelBody_eq hφ, mem_union, mem_union, F.extend_mem_solidTorus_iff hy]
  refine or_congr_right ?_
  simp only [mem_iUnion]
  exact exists_congr fun i =>
    F.extend_injOn.mem_image_iff (image_tunnelPiece_subset_complement hφ i) hy

omit hφ in
/-- A point of the complement goes into the lower piece exactly from the exterior. -/
theorem extend_mem_lowerBody_iff {y : Y} (hy : y ∈ K.complement) :
    F.extend y ∈ F.lowerBody φ ↔ y ∈ tunnelExterior T φ :=
  F.extend_injOn.mem_image_iff tunnelExterior_subset_complement hy

/-- The two pieces meet in the image of the surface. -/
theorem lowerBody_inter_upperBody :
    F.lowerBody φ ∩ F.upperBody φ = F.extend '' frontier (tunnelBody T φ) := by
  rw [← tunnelExterior_inter_tunnelBody hφ]
  ext m
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hm⟩
    exact ⟨y, ⟨hy, (F.extend_mem_upperBody_iff hφ (tunnelExterior_subset_complement hy)).1 hm⟩,
      rfl⟩
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hy,
      (F.extend_mem_upperBody_iff hφ (tunnelExterior_subset_complement hy)).2 hy'⟩

/-- Outside the upper piece is the image of the complement of the tube with tunnels. -/
theorem compl_upperBody : (F.upperBody φ)ᶜ = F.extend '' (tunnelBody T φ)ᶜ := by
  refine subset_antisymm (fun m hm => ?_) ?_
  · obtain ⟨y, rfl⟩ : m ∈ range F.e := by
      refine (F.cover.symm ▸ mem_univ m : m ∈ range F.e ∪ range F.h).elim id fun hmh => ?_
      obtain ⟨⟨a, w⟩, rfl⟩ := hmh
      refine apply_mem_range F.glue' (0 : Fin 1) a fun hw => hm (Or.inl ?_)
      exact ⟨(a, w), ⟨mem_univ _, by simp [hw]⟩, rfl⟩
    refine ⟨y, fun hy => hm ?_, F.extend_apply y⟩
    exact F.extend_apply y ▸ (F.extend_mem_upperBody_iff hφ y.2).2 hy
  · rintro _ ⟨y, hy, rfl⟩ hm
    exact hy ((F.extend_mem_upperBody_iff hφ
      (tunnelExterior_subset_complement (subset_closure hy))).1 hm)

variable [T2Space M]

/-- The upper piece is a smooth handlebody. -/
theorem isSmoothHandlebody_upperBody : IsSmoothHandlebody (t + 1) (F.upperBody φ) := by
  obtain ⟨K', T', hT'⟩ := exists_tube (T := T) F.isOpenEmbedding.isEmbedding
    (fun _ : Fin 1 => F.contMDiff_h) (fun _ => F.bijective_mfderiv_h) (fun _ => F.det) F.glue'
  have htorus : T'.closedTube = F.solidTorus := by
    ext m
    simp only [solidTorus, Knot.Tube.closedTube, mem_iUnion, mem_image, hT']
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  choose β hβd hβi hβU hβid hβ2 using fun i => exists_compression
    (K.complement.isOpen.preimage (continuous_chart hφ i))
    fun x hx => apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i) (hx 2)
  have hφ' : IsTunnelCharts T'.closedTube fun i => F.extend ∘ φ i ∘ β i := by
    refine ⟨fun i => ⟨fun x => (((hβd i) x).comp _ _ ((hφ.1 i).1 _)).comp _ _
      (F.isLocalDiffeomorphAt_extend (hβU i x)), fun x y hxy => hβi i ((hφ.1 i).2
        (F.extend_injOn (hβU i x) (hβU i y) hxy))⟩, fun i j hij => ?_, fun i => ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Set.disjoint_left.1 (hφ.2.1 hij) (mem_range_self (β i x))
        ⟨_, F.extend_injOn (hβU j y) (hβU i x) hy⟩
    · ext x
      rw [htorus]
      exact (F.extend_mem_solidTorus_iff (hβU i x)).trans
        ((Set.ext_iff.1 (hφ.2.2 i) _).trans (hβ2 i x))
  have h := isSmoothHandlebody_union_tunnels oM T' hφ'
  rw [union_tunnelModel_eq hφ'.2.2, htorus] at h
  convert h using 2
  refine congrArg _ (iUnion_congr fun i => ?_)
  rw [image_image]
  exact image_congr fun x hx => by simp [hβid i hx]

/-- **The splitting of a filling.**  If the exterior of a tube with tunnels is a handlebody of
genus `t + 1`, it and the new solid torus with the tunnels split the filling. -/
theorem isSmoothHeegaardSplitting (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) :
    IsSmoothHeegaardSplitting (t + 1) (F.lowerBody φ) (F.upperBody φ) := by
  obtain ⟨f, hf, hfi, hfC⟩ := hH
  have hfm : MapsTo f (smoothHandlebody (t + 1)) K.complement := fun x hx =>
    tunnelExterior_subset_complement (hfC ▸ mem_image_of_mem f hx)
  have h1 : IsSmoothHandlebody (t + 1) (F.lowerBody φ) :=
    ⟨F.extend ∘ f, fun x => (hf x).comp _ _ (F.isLocalDiffeomorphAt_extend (hfm x.2)),
      F.extend_injOn.comp hfi hfm, by rw [lowerBody, image_comp, hfC]⟩
  have h2 := F.isSmoothHandlebody_upperBody hφ
  have hlow : F.lowerBody φ = closure (F.upperBody φ)ᶜ := by
    rw [F.compl_upperBody hφ]
    exact subset_antisymm (ContinuousOn.image_closure fun y hy =>
        (F.isLocalDiffeomorphAt_extend
          (tunnelExterior_subset_complement hy)).contMDiffAt.continuousAt.continuousWithinAt)
      (closure_minimal (image_mono subset_closure) h1.isCompact.isClosed)
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hlow, union_comm]
    exact eq_univ_of_univ_subset ((union_compl_self _).ge.trans
      (union_subset_union_right _ subset_closure))
  · rw [hlow, frontier_eq_closure_inter_closure, closure_closure, ← interior_compl, compl_compl,
      closure_interior_of_isSmoothHandlebody h2]
  · rw [hlow, frontier_eq_closure_inter_closure, h2.isCompact.isClosed.closure_eq, inter_comm]

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Filling
