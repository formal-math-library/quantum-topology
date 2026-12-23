import Canon.Bridge.Proofs.Heegaard.CappedPants
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.CarriedTurns
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Proofs.TunnelCylinder
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.TorusRetraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.LevelEmbedding
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleCoordinates

/-!
# Two fillings of one knot

Two fillings of a knot share the complement of the knot, and the map of one to the other over it
preserves orientation and carries the lower piece and the surface to those of the other.  The
closed cylinders of the tunnels lie in the common part, the lines of the bands about the tunnels
bound discs in them in both upper pieces, a function without zeros of the lower piece in a
cylinder that does not turn along such a line has a logarithm, and the lower pieces with the
cylinders hold the complement of the open new solid tori.  These are the data from which fields
of two surgery diagrams of one frame are joined (Ozsváth and Szabó, Holomorphic triangles and
invariants for smooth four-manifolds, §2.2).

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.fillingChange`: the map.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.det_frameChange_fillingChange`: its sign in
  positive frames.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_disc_line`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_log_line`: the discs and the
  logarithms.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.compl_openTorus_subset`: the complement of
  the open solid torus. -/

open scoped Manifold ContDiff Topology Real

open Set Metric Filter Function Manifold3 Manifold3.TunnelFilling PoleDegree FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.SpinClass
  FloerAnalysis.Diag

open Bridge (tunnelCylinder isCompact_tunnelCylinder)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {p q r s p' q' r' s' : ℤ} {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}

section Change

variable (FN : Filling oY T p q r s N oN) (FM : Filling oY T p' q' r' s' M oM)

/-- The map of one filling to another over the complement of the knot. -/
def fillingChange : N → M :=
  Function.extend FN.e FM.e fun _ => FM.h (0, 0)

omit [T2Space M] [T2Space N] in
/-- It is the identity on the complement. -/
theorem fillingChange_extend {y : Y} (hy : y ∈ K.complement) :
    fillingChange FN FM (FN.extend y) = FM.extend y :=
  by rw [FN.extend_apply ⟨y, hy⟩, FM.extend_apply ⟨y, hy⟩]; exact
    FN.isOpenEmbedding.injective.extend_apply _ _ _

omit [T2Space N] in
/-- The image of the complement. -/
theorem image_extend_complement : FN.extend '' K.complement = range FN.e := by
  rw [image_eq_range]
  exact congrArg range (funext FN.extend_apply)

omit [T2Space M] [T2Space N] in
/-- It carries a map into the complement, seen in one filling, to the map seen in the other. -/
theorem fillingChange_comp {A : Type*} {f : A → Y} (hf : ∀ a, f a ∈ K.complement) :
    fillingChange FN FM ∘ FN.extend ∘ f = FM.extend ∘ f :=
  funext fun a => fillingChange_extend FN FM (hf a)

omit [T2Space M] [T2Space N] in
/-- It carries the image of a part of the complement to the image of that part. -/
theorem image_fillingChange {A : Set Y} (hA : A ⊆ K.complement) :
    fillingChange FN FM '' (FN.extend '' A) = FM.extend '' A := by
  rw [image_image]
  exact image_congr fun y hy => fillingChange_extend FN FM (hA hy)

omit [T2Space M] [T2Space N] in
/-- It is injective there. -/
theorem injOn_fillingChange : InjOn (fillingChange FN FM) (range FN.e) := by
  rw [← image_extend_complement]
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
  rw [fillingChange_extend FN FM hy, fillingChange_extend FN FM hy'] at e
  rw [FM.extend_injOn hy hy' e]

omit [T2Space M] [T2Space N] in
/-- Near a point of the complement it undoes the embedding. -/
theorem eventually_fillingChange {y : Y} (hy : y ∈ K.complement) :
    fillingChange FN FM ∘ FN.extend =ᶠ[𝓝 y] FM.extend :=
  mem_of_superset (K.complement.isOpen.mem_nhds hy) fun _ => fillingChange_extend FN FM

omit [T2Space M] [T2Space N] in
/-- It is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_fillingChange {y : Y} (hy : y ∈ K.complement) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fillingChange FN FM) (FN.extend y) :=
  Manifold.isLocalDiffeomorphAt_of_comp_right (FN.isLocalDiffeomorphAt_extend hy)
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (FM.isLocalDiffeomorphAt_extend hy)
      (eventually_fillingChange FN FM hy).symm)

omit [T2Space M] [T2Space N] in
/-- It is smooth there. -/
theorem contMDiffOn_fillingChange :
    ContMDiffOn (𝓡 3) (𝓡 3) 1 (fillingChange FN FM) (range FN.e) := by
  rw [← image_extend_complement]
  rintro _ ⟨y, hy, rfl⟩
  exact ((isLocalDiffeomorphAt_fillingChange FN FM hy).contMDiffAt.of_le
    (by simp)).contMDiffWithinAt

omit [T2Space M] [T2Space N] in
/-- It preserves orientation there. -/
theorem preservesAt_fillingChange {y : Y} (hy : y ∈ K.complement) :
    oN.PreservesAt oM (fillingChange FN FM) (FN.extend y) :=
  Manifold.Orientation.PreservesAt.of_comp_right (FN.preservesAt_extend hy)
    ((FM.preservesAt_extend hy).congr_of_eventuallyEq (eventually_fillingChange FN FM hy).symm)
    ((isLocalDiffeomorphAt_fillingChange FN FM hy).mdifferentiableAt (by simp))
    ((FN.isLocalDiffeomorphAt_extend hy).mdifferentiableAt (by simp))

omit [T2Space M] [T2Space N] in
/-- **Its differential is positive in positive frames.** -/
theorem det_frameChange_fillingChange {eN : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (heN : IsLocalFrameOn (𝓡 3) E3 ∞ eN univ)
    {eM : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (heM : IsLocalFrameOn (𝓡 3) E3 ∞ eM univ)
    (hpos : ∀ x, ((heN.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oN.toFun x)
    (hpos' : ∀ x, ((heM.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oM.toFun x) :
    ∀ x ∈ range FN.e,
      0 < LinearMap.det (frameChange heM eN (fillingChange FN FM) x).toLinearMap := by
  rw [← image_extend_complement]
  rintro _ ⟨y, hy, rfl⟩
  exact det_frameChange_pos heM heN (hpos _) (hpos' _) (preservesAt_fillingChange FN FM hy)

end Change

variable {t : ℕ} {φ : Fin t → E3 → Y} (F : Filling oY T p q r s M oM)

omit [T2Space M] in
/-- The lower piece lies in the image of the complement. -/
theorem lowerBody_subset_range : F.lowerBody φ ⊆ range F.e :=
  (image_mono tunnelExterior_subset_complement).trans (image_extend_complement F).le

variable (hφ : IsTunnelCharts T.closedTube φ)

include hφ

omit [T2Space M] in
/-- The two pieces of a filling cover it. -/
theorem lowerBody_union_upperBody : F.lowerBody φ ∪ F.upperBody φ = univ :=
  eq_univ_of_univ_subset fun m _ => (em (m ∈ F.upperBody φ)).symm.imp_left fun h => by
    obtain ⟨y, hy, e⟩ := (F.compl_upperBody hφ).le h
    exact ⟨y, subset_closure hy, e⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The cylinder of a tunnel lies in the complement. -/
theorem mapsTo_tunnelCylinder (i : Fin t) : MapsTo (φ i) tunnelCylinder K.complement :=
  fun _ hx => apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i) hx.2

omit [T2Space M] in
/-- The cylinder in a filling. -/
theorem continuousOn_extend_chart (i : Fin t) :
    ContinuousOn (F.extend ∘ φ i) tunnelCylinder := fun _ hx =>
  ((F.isLocalDiffeomorphAt_extend (mapsTo_tunnelCylinder hφ i hx)).contMDiffAt.continuousAt.comp
    (continuous_chart hφ i).continuousAt).continuousWithinAt

omit [T2Space M] in
/-- It is embedded. -/
theorem injOn_extend_chart (i : Fin t) : InjOn (F.extend ∘ φ i) tunnelCylinder :=
  fun _ hx _ hx' e => (hφ.1 i).2
    (F.extend_injOn (mapsTo_tunnelCylinder hφ i hx) (mapsTo_tunnelCylinder hφ i hx') e)

omit [T2Space M] in
/-- It lies in the image of the complement. -/
theorem image_extend_chart_subset (i : Fin t) :
    (F.extend ∘ φ i) '' tunnelCylinder ⊆ range F.e := by
  rw [image_comp, ← image_extend_complement]
  exact image_mono (mapsTo_tunnelCylinder hφ i).image_subset

omit [T2Space M] in
/-- The cylinders of two tunnels are disjoint. -/
theorem pairwise_disjoint_extend_chart :
    Pairwise fun i j => Disjoint ((F.extend ∘ φ i) '' tunnelCylinder)
      ((F.extend ∘ φ j) '' tunnelCylinder) := fun i j hij => by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
  exact disjoint_left.1 (hφ.2.1 hij) (mem_range_self x)
    ⟨x', F.extend_injOn (mapsTo_tunnelCylinder hφ j hx') (mapsTo_tunnelCylinder hφ i hx) e⟩

omit [T2Space M] in
/-- **The lower piece with the cylinders holds the complement of the open solid torus.** -/
theorem compl_openTorus_subset :
    F.openTorusᶜ ⊆ F.lowerBody φ ∪ ⋃ i, (F.extend ∘ φ i) '' tunnelCylinder := by
  intro m hm
  by_cases hup : m ∈ F.upperBody φ
  swap
  · obtain ⟨y, hy, rfl⟩ := (F.compl_upperBody hφ).le hup
    exact Or.inl ⟨y, subset_closure hy, rfl⟩
  rcases hup with ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩ | hup
  · have hw1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw)
      (not_lt.1 fun h => hm ⟨(a, w), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩)
    obtain ⟨y, hy⟩ := SurgeryData.apply_mem_range F.glue' (0 : Fin 1) a
      (w := w) (fun h => by simp [h] at hw1)
    have hsolid : F.extend y ∈ F.solidTorus := by
      rw [F.extend_apply, hy]
      exact ⟨(a, w), ⟨mem_univ _, hw⟩, rfl⟩
    have htube := (F.extend_mem_solidTorus_iff y.2).1 hsolid
    rw [T.closedTube_eq] at htube
    rcases htube with htube | htube
    · exfalso
      obtain ⟨i, ⟨a₁, w₁⟩, ⟨-, hw₁⟩, e⟩ := mem_iUnion.1 htube
      obtain ⟨x, hx, hxn⟩ := SurgeryData.exists_apply_eq (fun _ : Fin 1 => F.det) F.glue' i y e.symm
      exact hm ⟨x, ⟨mem_univ _, mem_ball_zero_iff.2 (hxn.trans_lt (mem_ball_zero_iff.1 hw₁))⟩,
        hx.symm.trans hy⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 htube
      obtain rfl := Subsingleton.elim i 0
      rw [← hy, ← F.extend_apply]
      by_cases hfeet : (y : Y) ∈ ⋃ j, φ j '' tunnelFeet
      · obtain ⟨j, x, hx, e⟩ := mem_iUnion.1 hfeet
        exact Or.inr (mem_iUnion.2 ⟨j, x, ⟨hx.2.le, hx.1.le⟩, congrArg F.extend e⟩)
      · refine Or.inl ⟨y, ?_, rfl⟩
        have hfr : (y : Y) ∈ frontier (tunnelBody T φ) :=
          (frontier_tunnelBody hφ).symm ▸ Or.inl ⟨hi, hfeet⟩
        rw [← tunnelExterior_inter_tunnelBody hφ] at hfr
        exact hfr.1
  · obtain ⟨j, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.1 hup
    exact Or.inr (mem_iUnion.2
      ⟨j, x, ⟨(sq_add_sq_lt_one_of_mem_tunnelPiece hx).le, le_of_lt hx.2⟩, rfl⟩)

omit [T2Space M] [T2Space N] in
/-- The map carries the lower piece with the cylinders to those of the other filling. -/
theorem image_fillingChange_lower (FM : Filling oY T p' q' r' s' N oN) :
    fillingChange F FM '' (F.lowerBody φ ∪ ⋃ i, (F.extend ∘ φ i) '' tunnelCylinder) =
      FM.lowerBody φ ∪ ⋃ i, (FM.extend ∘ φ i) '' tunnelCylinder := by
  simp only [image_union, image_iUnion, image_comp, Filling.lowerBody]
  rw [image_fillingChange F FM tunnelExterior_subset_complement]
  exact congrArg _ (iUnion_congr fun i =>
    image_fillingChange F FM (mapsTo_tunnelCylinder hφ i).image_subset)

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A point of a chart is in the exterior where the defining function of the model is not
negative. -/
theorem apply_mem_exterior_iff {i : Fin t} {x : E3} :
    φ i x ∈ tunnelExterior T φ ↔ 0 ≤ modelDefect x := by
  rw [tunnelExterior, ← mem_preimage,
    (isOpenEmbedding_chart hφ i).isOpenMap.preimage_closure_eq_closure_preimage
      (continuous_chart hφ i), preimage_compl, preimage_tunnelBody hφ, closure_compl,
    interior_tunnelModel, mem_compl_iff, mem_ofPred_eq, not_lt]

section Bands

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  (h : SurfaceCollar oY T φ oX C) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a₀ θ₀ R : ℝ}
  {G : Fin t → ℝ × ℝ → S} {A : ℝ × ℝ → S}
  (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)

include h H

omit [RiemannSurface S] in
/-- **The strip of a band lies on the side of its tunnel.** -/
theorem mem_image_tunnelSide (i : Fin t) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    level C (Φ (G i p)) ∈ φ i '' tunnelSide := by
  set f : ℝ × ℝ → Y := fun q => level C (Φ (G i q)) with hf
  have hside : ∀ q : ℝ × ℝ, |q.2| < 1 → f q ∈ ⋃ j, φ j '' tunnelSide := fun q hq => by
    have hfr : f q ∈ frontier (tunnelBody T φ) := h.range_level ▸ mem_range_self _
    rw [frontier_tunnelBody hφ] at hfr
    exact hfr.resolve_left fun e => H.band_notMem i q hq e.1
  have hfc : Continuous f :=
    (contMDiff_level h.isLocalDiffeomorph).continuous.comp
      (Φ.continuous.comp (H.isBand i).contMDiff.continuous)
  have hstrip : IsPreconnected ((univ : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1) :=
    isPreconnected_univ.prod isPreconnected_Ioo
  have hmem : f p ∈ range (φ i) := by
    refine IsPreconnected.subset_left_of_subset_union (u := range (φ i))
      (v := ⋃ j ∈ {j | j ≠ i}, range (φ j)) (isOpenEmbedding_chart hφ i).isOpen_range
      (isOpen_biUnion fun j _ => (isOpenEmbedding_chart hφ j).isOpen_range) ?_ ?_ ?_
      (hstrip.image f hfc.continuousOn) (mem_image_of_mem f ⟨mem_univ _, abs_lt.1 hp⟩)
    · refine disjoint_iUnion₂_right.2 fun j hj => hφ.2.1 (Ne.symm hj)
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hside q (abs_lt.2 hq))
      rcases eq_or_ne j i with rfl | hne
      · exact Or.inl (image_subset_range _ _ hj)
      · exact Or.inr (mem_biUnion hne (image_subset_range _ _ hj))
    · have h0 : f ((0 : ℝ), (0 : ℝ)) ∈ range fun u => φ i (sidePoint 0 u) :=
        H.range_core i ▸ ⟨G i (0, 0), ⟨0, rfl⟩, rfl⟩
      obtain ⟨u, hu⟩ := h0
      exact ⟨f (0, 0), ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩, _, hu⟩
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, (mem_iUnion_image_iff hφ).1 (hx.symm ▸ hside p hp), hx⟩

omit [RiemannSurface S] in
/-- A line of a band read in the chart of its tunnel. -/
theorem exists_lift_line (i : Fin t) {u : ℝ} (hu : |u| < 1) :
    ∃ γ : ℝ → E3, Continuous γ ∧ Periodic γ (2 * π) ∧
      ∀ θ, γ θ ∈ tunnelSide ∧ φ i (γ θ) = level C (Φ (G i (θ, u))) := by
  choose γ hγ using fun θ : ℝ => mem_image_tunnelSide hφ h Φ H i (p := (θ, u)) hu
  refine ⟨γ, (isOpenEmbedding_chart hφ i).isInducing.continuous_iff.2 ?_, fun θ => ?_, hγ⟩
  · exact ((contMDiff_level h.isLocalDiffeomorph).continuous.comp
      (Φ.continuous.comp ((H.isBand i).contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)))).congr fun θ => ((hγ θ).2).symm
  · refine (hφ.1 i).2 ?_
    rw [(hγ _).2, (hγ _).2, (H.isBand i).periodic]

omit H in
/-- The surface in a filling. -/
theorem fillingSurface_spec [CompactSpace S] :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (F.extend ∘ level C ∘ Φ) ∧
      Topology.IsEmbedding (F.extend ∘ level C ∘ Φ) ∧
      (∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F.extend ∘ level C ∘ Φ) p)) ∧
      range (F.extend ∘ level C ∘ Φ) = F.lowerBody φ ∩ F.upperBody φ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have he := isSmoothEmbedding_level_comp (h.isLocalDiffeomorph_comp F) (h.injective_comp F) Φ
  refine ⟨he.contMDiff, he.isEmbedding, he.isImmersion.injective_mfderiv (by simp), ?_⟩
  rw [← h.range_level_comp F hφ]
  exact Φ.surjective.range_comp (F.extend ∘ level C)

omit hφ H [T2Space M] [RiemannSurface S] in
/-- The surface has no interior in a filling. -/
theorem interior_fillingSurface :
    interior (range (F.extend ∘ level C ∘ Φ)) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun m hm => ?_
  obtain ⟨a, rfl⟩ := interior_subset hm
  have hc : Continuous fun v : ℝ => F.extend (C (Φ a, v)) :=
    (h.isLocalDiffeomorph_comp F).contMDiff.continuous.comp (by fun_prop)
  obtain ⟨v, hv, hv0⟩ := ((((hc.tendsto 0).eventually (isOpen_interior.mem_nhds hm)).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨b, hb⟩ := interior_subset hv
  exact (mem_Ioi.1 hv0).ne (congrArg Prod.snd (h.injective_comp F (a₁ := (Φ b, 0)) hb))

omit [T2Space M] [T2Space N] [RiemannSurface S] in
/-- **A line of a band bounds a disc in the cylinder, in both upper pieces.** -/
theorem exists_disc_line (FM : Filling oY T p' q' r' s' N oN) (i : Fin t) {u : ℝ}
    (hu : |u| < 1) :
    ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) ((F.extend ∘ φ i) '' tunnelCylinder) ∧
      (∀ v ∈ closedBall (0 : ℂ) 1,
        D v ∈ F.upperBody φ ∧ fillingChange F FM (D v) ∈ FM.upperBody φ) ∧
      ∀ θ, D (rim θ) = (F.extend ∘ level C ∘ Φ) (G i (θ, u)) := by
  obtain ⟨γ, hγc, hγp, hγ⟩ := exists_lift_line hφ h Φ H i hu
  have hγm : ∀ θ, γ θ ∈ tunnelCylinder ∩ tunnelModel := fun θ => by
    have hm : γ θ ∈ tunnelPiece :=
      ⟨mem_tunnelModel_iff.2 (hγ θ).1.2.le, (hγ θ).1.1⟩
    exact ⟨⟨(sq_add_sq_lt_one_of_mem_tunnelPiece hm).le, le_of_lt hm.2⟩, hm.1⟩
  obtain ⟨D, hD, hDm, hDb⟩ := exists_disc_tunnel (γ := Manifold.circleDescent γ)
    ((isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective).continuous_iff.2
      (hγc.congr fun θ => (Manifold.circleDescent_exp hγp θ).symm)) fun v => hγm _
  refine ⟨(F.extend ∘ φ i) ∘ D, (continuousOn_extend_chart F hφ i).comp hD.continuousOn
    fun v hv => (hDm hv).1, fun v hv => mem_image_of_mem _ (hDm hv).1, fun v hv => ?_,
    fun θ => ?_⟩
  · have hy := mapsTo_tunnelCylinder hφ i (hDm hv).1
    have hbody : φ i (D v) ∈ tunnelBody T φ :=
      Or.inr (mem_iUnion.2 ⟨i, D v, (hDm hv).2, rfl⟩)
    show F.extend (φ i (D v)) ∈ _ ∧ fillingChange F FM (F.extend (φ i (D v))) ∈ _
    rw [fillingChange_extend F FM hy]
    exact ⟨(F.extend_mem_upperBody_iff hφ hy).2 hbody,
      (FM.extend_mem_upperBody_iff hφ hy).2 hbody⟩
  · show F.extend (φ i (D (rim θ))) = _
    rw [show rim θ = (Circle.exp θ : ℂ) from (Circle.coe_exp θ).symm, hDb,
      Manifold.circleDescent_exp hγp, (hγ θ).2]
    rfl

omit [RiemannSurface S] in
/-- **A function without zeros of the lower piece in a cylinder which does not turn along a line
of the band has a logarithm.** -/
theorem exists_log_line (i : Fin t) {u : ℝ} (hu : |u| < 1) {ρ : M → ℂ}
    (hρ : ContinuousOn ρ (F.lowerBody φ ∩ (F.extend ∘ φ i) '' tunnelCylinder))
    (hρ0 : ∀ m ∈ F.lowerBody φ ∩ (F.extend ∘ φ i) '' tunnelCylinder, ρ m ≠ 0)
    (hw : Winds (fun θ => ρ ((F.extend ∘ level C ∘ Φ) (G i (θ, u)))) 0) :
    ∃ l : M → ℂ, ContinuousOn l (F.lowerBody φ ∩ (F.extend ∘ φ i) '' tunnelCylinder) ∧
      ∀ m ∈ F.lowerBody φ ∩ (F.extend ∘ φ i) '' tunnelCylinder, Complex.exp (l m) = ρ m := by
  set B : Set E3 := tunnelCylinder ∩ {x | 0 ≤ modelDefect x}
  have hset : F.lowerBody φ ∩ (F.extend ∘ φ i) '' tunnelCylinder = (F.extend ∘ φ i) '' B := by
    ext m
    constructor
    · rintro ⟨hm, x, hx, rfl⟩
      exact ⟨x, ⟨hx, (apply_mem_exterior_iff hφ).1
        ((F.extend_mem_lowerBody_iff (mapsTo_tunnelCylinder hφ i hx)).1 hm)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨⟨_, (apply_mem_exterior_iff hφ).2 hx0, rfl⟩, mem_image_of_mem _ hx⟩
  rw [hset] at hρ hρ0 ⊢
  have hside : ∀ {x : E3}, x ∈ tunnelSide → x ∈ B := fun {x} hx => by
    have hm : x ∈ tunnelPiece := ⟨mem_tunnelModel_iff.2 hx.2.le, hx.1⟩
    exact ⟨⟨(sq_add_sq_lt_one_of_mem_tunnelPiece hm).le, hx.1.le⟩, hx.2.ge⟩
  have hstrip : ∀ q : ℝ × ℝ, |q.2| < 1 →
      (F.extend ∘ level C ∘ Φ) (G i q) ∈ (F.extend ∘ φ i) '' B := fun q hq => by
    obtain ⟨x, hx, e⟩ := mem_image_tunnelSide hφ h Φ H i hq
    exact ⟨x, hside hx, congrArg F.extend e⟩
  have hι : Continuous (F.extend ∘ level C ∘ Φ) :=
    (contMDiff_level (h.isLocalDiffeomorph_comp F)).continuous.comp Φ.continuous
  have hG : Continuous fun q : ℝ × ℝ => (F.extend ∘ level C ∘ Φ) (G i q) :=
    hι.comp (H.isBand i).contMDiff.continuous
  have hscale : ∀ τ ∈ Icc (0 : ℝ) 1, |(1 - τ) * u| < 1 := fun τ hτ => by
    rw [abs_mul, abs_of_nonneg (by linarith [hτ.2] : 0 ≤ 1 - τ)]
    exact (mul_le_of_le_one_left (abs_nonneg u) (by linarith [hτ.1])).trans_lt hu
  have hw0 : Winds (fun θ => ρ ((F.extend ∘ level C ∘ Φ) (G i (θ, 0)))) 0 := by
    have := winds_of_homotopy
      (G := fun τ θ => ρ ((F.extend ∘ level C ∘ Φ) (G i (θ, (1 - τ) * u))))
      (hρ.comp (hG.comp (f := fun z : ℝ × ℝ => (z.2, (1 - z.1) * u))
        (by fun_prop)).continuousOn fun z hz => hstrip _ (hscale z.1 hz.1))
      (fun τ hτ θ => hρ0 _ (hstrip _ (hscale τ hτ)))
      (fun τ _ θ => by simp only [(H.isBand i).periodic]) (n := 0) (by simpa using hw)
    simpa using this
  obtain ⟨l, hl, hle, hlp⟩ := exists_log_loop (fun θ => by simp only [(H.isBand i).periodic]) hw0
  obtain ⟨γ, hγc, hγp, hγ⟩ := exists_lift_line hφ h Φ H i (u := 0) (by simp)
  have hcore : ∀ v : Circle, sidePoint 0 v ∈ γ '' Icc 0 (2 * π) := fun v => by
    have hv : φ i (sidePoint 0 v) ∈ range fun w => φ i (sidePoint 0 w) := ⟨v, rfl⟩
    rw [← H.range_core i] at hv
    obtain ⟨_, ⟨θ, rfl⟩, e⟩ := hv
    obtain ⟨θ', hθ', e'⟩ := hγp.exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨θ', Ico_subset_Icc_self hθ', e'.symm.trans ((hφ.1 i).2 ((hγ θ).2.trans e))⟩
  obtain ⟨L, hL, hLe⟩ := exists_log_descend (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    hγc.continuousOn hl.continuousOn (f := fun x => ρ (F.extend (φ i x))) (fun θ _ => by
      rw [hle]
      exact congrArg ρ (congrArg F.extend (hγ θ).2.symm))
    fun a _ b _ e => by
      have e' : level C (Φ (G i (a, 0))) = level C (Φ (G i (b, 0))) := by
        rw [← (hγ a).2, ← (hγ b).2, e]
      have e'' := Φ.injective (congrArg Prod.fst (h.injective e'))
      obtain ⟨-, k, hk⟩ := (H.isBand i).injective (a, 0) (b, 0) (by simp) (by simp) e''
      rw [show a = b + k * (2 * π) from by linarith [hk]]
      exact hlp.int_mul k b
  have hsub : range (Surgery.sidePoint 0) ⊆ γ '' Icc 0 (2 * π) := range_subset_iff.2 hcore
  obtain ⟨lA, hlA, hlAe⟩ := exists_log_shell (ρ := fun x => ρ (F.extend (φ i x)))
    (hρ.comp ((continuousOn_extend_chart F hφ i).mono inter_subset_left) (mapsTo_image _ _))
    (fun x hx => hρ0 _ (mem_image_of_mem _ hx)) (hL.mono hsub) fun v => hLe _ (hcore v)
  exact exists_log_image (isCompact_tunnelCylinder.inter_right
      (isClosed_le continuous_const continuous_modelDefect))
    ((continuousOn_extend_chart F hφ i).mono inter_subset_left)
    ((injOn_extend_chart F hφ i).mono inter_subset_left) hlA hlAe

end Bands

omit [T2Space M] hφ in
/-- A circle that bounds a disc of the exterior bounds one of the lower piece. -/
theorem exists_disc_lower {S : Type*} [TopologicalSpace S] {ι : S → Y}
    (hι : Topology.IsEmbedding ι) {a : Circle → S} (ha : Topology.IsEmbedding a)
    (hD : Bridge.BoundsSingularDisc (tunnelExterior T φ) (ι '' range a)) :
    ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (F.lowerBody φ) ∧
      ∀ θ, D (rim θ) = F.extend (ι (a (Circle.exp θ))) := by
  classical
  obtain ⟨D, hDc, hDm, hDb⟩ := hD _ (hι.comp ha) (range_comp ι a)
  have hy : ∀ z, D z ∈ K.complement := fun z => tunnelExterior_subset_complement (hDm z)
  refine ⟨fun v => if hv : v ∈ closedBall (0 : ℂ) 1 then F.extend (D ⟨v, hv⟩)
    else F.extend (D ⟨0, mem_closedBall_self zero_le_one⟩), ?_, fun v hv => ?_, fun θ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_iff_continuousAt.2 fun z =>
      ((F.isLocalDiffeomorphAt_extend (hy z)).contMDiffAt.continuousAt.comp
        hDc.continuousAt)).congr fun z => ?_
    simp only [comp_apply, domRestrict_apply, dif_pos z.2]
  · simp only [dif_pos hv]
    exact mem_image_of_mem _ (hDm _)
  · exact (dif_pos (rim_mem θ)).trans
      (congrArg F.extend (hDb _ (Circle.exp θ) (Circle.coe_exp θ).symm))

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
