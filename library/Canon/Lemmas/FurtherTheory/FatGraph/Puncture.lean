import Canon.Lemmas.FurtherTheory.FatGraph.Plaquette
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PlanarSubset

/-!
# Taking marked points out of a plaquette

A fat graph stays one when a point is taken out of the inside of a plaquette, and is none when two
are taken out of the same plaquette: a disc without two interior points is no plaquette.

## Main results

* `FurtherTheory.FatGraph.not_isPlaquette_two_punctures`: the disc without two points.
* `FurtherTheory.FatGraph.isFatGraphEmbedding_puncture`: one point may be taken out.
* `FurtherTheory.FatGraph.not_isFatGraphEmbedding_puncture_two`: two may not.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph

open DefectTQFT.AGS

/-- The point `(x, 0)` of the plane. -/
def axisPoint (x : ℝ) : Plane := !₂[x, 0]

theorem norm_axisPoint (x : ℝ) : ‖axisPoint x‖ = |x| := by
  simp [axisPoint, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- The closed disc without two points on the axis is connected. -/
theorem isPreconnected_disc_sdiff_pair :
    IsPreconnected (closedBall (0 : Plane) 1 \ {axisPoint (1 / 2), axisPoint (-(1 / 2))}) := by
  set T : Set Plane := {axisPoint (1 / 2), axisPoint (-(1 / 2))}
  have half : ∀ s : ℝ, s = 1 ∨ s = -1 →
      IsPreconnected ((closedBall (0 : Plane) 1 \ T) ∩ {q | 0 ≤ s * q 1}) := by
    intro s hs
    refine
      (StarConvex.isPathConnected (a := (!₂[0, s / 2] : Plane)) ?_ ?_).isConnected.isPreconnected
    · intro y hy a b ha hb hab
      have hc : (!₂[0, s / 2] : Plane) ∈ closedBall (0 : Plane) 1 := by
        rw [mem_closedBall_zero_iff]
        rcases hs with rfl | rfl <;> norm_num [EuclideanSpace.norm_eq]
      refine ⟨⟨(convex_closedBall 0 1) hc hy.1.1 ha hb hab, fun hT => ?_⟩, ?_⟩
      · have h1 : s * (a • (!₂[0, s / 2] : Plane) + b • y) 1 = 0 := by
          rcases hT with h | h <;> rw [h] <;> simp [axisPoint]
        have h2 : a = 0 := by
          have := mul_nonneg hb (show (0 : ℝ) ≤ s * y 1 from hy.2)
          rcases hs with rfl | rfl <;> simp at h1 this <;> nlinarith
        have hb1 : b = 1 := by linarith
        rw [h2, hb1, zero_smul, one_smul, zero_add] at hT
        exact hy.1.2 hT
      · have := mul_nonneg hb (show (0 : ℝ) ≤ s * y 1 from hy.2)
        rcases hs with rfl | rfl <;> simp at this ⊢ <;> nlinarith
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff]
        rcases hs with rfl | rfl <;> norm_num [EuclideanSpace.norm_eq]
      · rintro (h | h) <;> have h' := congrArg (fun q : Plane => q 1) h <;>
          rcases hs with rfl | rfl <;> norm_num [axisPoint] at h'
      · rcases hs with rfl | rfl <;> norm_num
  have h0 : (0 : Plane) ∈ closedBall (0 : Plane) 1 \ T := by
    refine ⟨mem_closedBall_self zero_le_one, ?_⟩
    rintro (h | h) <;> have h' := congrArg (fun q : Plane => q 0) h <;> norm_num [axisPoint] at h'
  have h1 : ∀ s : ℝ, (0 : Plane) ∈ (closedBall (0 : Plane) 1 \ T) ∩ {q | 0 ≤ s * q 1} := fun s =>
    ⟨h0, by simp⟩
  have hu := (half 1 (Or.inl rfl)).union (0 : Plane) (h1 1) (h1 (-1)) (half (-1) (Or.inr rfl))
  rwa [← inter_union_distrib_left, inter_eq_left.2] at hu
  intro q _
  rcases le_total 0 (q 1) with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

/-- The closed disc without two interior points is no plaquette. -/
theorem not_isPlaquette_two_punctures {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ ↥(closedBall (0 : Plane) 1 \ {axisPoint (1 / 2), axisPoint (-(1 / 2))})) :
    ¬ IsPlaquette X := by
  set p := axisPoint (1 / 2)
  set q := axisPoint (-(1 / 2))
  set Y : Set Plane := closedBall 0 1 \ {p, q}
  have hp : ‖p‖ < 1 := by rw [norm_axisPoint]; norm_num
  have hq : ‖q‖ < 1 := by rw [norm_axisPoint]; norm_num
  have hd : ‖p - q‖ = 1 := by
    norm_num [p, q, axisPoint, EuclideanSpace.norm_eq]
  have hmem : ∀ c ∈ ({p, q} : Set Plane), ∀ x ∈ ball c (1 / 4), x ≠ c → x ∈ Y := by
    intro c hc x hx hne
    rw [mem_ball_iff_norm] at hx
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hcn : ‖c‖ = 1 / 2 := by
        rcases hc with rfl | rfl <;> rw [norm_axisPoint] <;> norm_num
      have := norm_le_norm_add_norm_sub' x c
      linarith
    · rintro (rfl | rfl) <;> rcases hc with rfl | rfl <;>
        first
          | exact hne rfl
          | (rw [norm_sub_rev] at hx; linarith)
          | linarith
  -- no compact part of the disc without `p` and `q` contains a punctured ball at `p` or at `q`
  have hno : ∀ c ∈ ({p, q} : Set Plane), ∀ K : Set Plane, IsCompact K → K ⊆ Y →
      ¬ ball c (1 / 4) ∩ {c}ᶜ ⊆ K := fun c hc K hK hKY h => by
    have hcc : c ∈ closure (ball c (1 / 4) ∩ {c}ᶜ) :=
      (dense_compl_singleton c).open_subset_closure_inter isOpen_ball (mem_ball_self (by norm_num))
    exact (hKY (closure_minimal h hK.isClosed hcc)).2 hc
  intro hX
  rcases hX with h | h <;> obtain ⟨φ⟩ := h
  · have : CompactSpace ↥(closedBall (0 : Plane) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have := (φ.symm.trans f).compactSpace
    exact hno p (Or.inl rfl) Y (isCompact_iff_compactSpace.2 inferInstance) subset_rfl
      fun x hx => hmem p (Or.inl rfl) x hx.1 hx.2
  let g : ↥Y ≃ₜ ↥(closedBall (0 : Plane) 1 \ {0}) := f.symm.trans φ
  -- the part of the disc outside both balls is compact
  let L : Set ↥Y := Subtype.val ⁻¹' (closedBall 0 1 \ (ball p (1 / 4) ∪ ball q (1 / 4)))
  have hL : IsCompact L := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage'
      ((isCompact_closedBall (0 : Plane) 1).diff (isOpen_ball.union isOpen_ball)) ?_
    rw [Subtype.range_coe]
    rintro x ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    rintro (rfl | rfl)
    · exact hn (Or.inl (mem_ball_self (by norm_num)))
    · exact hn (Or.inr (mem_ball_self (by norm_num)))
  have hLc : IsCompact ((fun y : ↥Y => (g y : Plane)) '' L) :=
    hL.image (continuous_subtype_val.comp g.continuous)
  obtain ⟨r, hr, hrL⟩ : ∃ r > 0, ball (0 : Plane) r ⊆ ((fun y : ↥Y => (g y : Plane)) '' L)ᶜ :=
    Metric.isOpen_iff.1 hLc.isClosed.isOpen_compl 0 fun ⟨y, _, hy⟩ => (g y).2.2 hy
  have hr' : 0 < min r 1 := lt_min hr one_pos
  let W : Set ↥(closedBall (0 : Plane) 1 \ {0}) := Subtype.val ⁻¹' ball 0 (min r 1)
  have hW : IsPreconnected W := by
    have hi : Subtype.val '' W = ball (0 : Plane) (min r 1) \ {0} := by
      refine Subset.antisymm (fun _ ⟨w, hw, e⟩ => e ▸ ⟨hw, w.2.2⟩) fun x hx =>
        ⟨⟨x, ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hx.1), hx.2⟩, hx.1, rfl⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hi]
    convert isPreconnected_norm_mem (isPreconnected_Ioo (a := (0 : ℝ)) (b := min r 1))
      Ioo_subset_Ioi_self using 1
    ext x
    simp [and_comm]
  -- near the puncture `g` sees one of the two balls only
  have hWb : (fun w => (g.symm w : Plane)) '' W ⊆ ball p (1 / 4) ∪ ball q (1 / 4) := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra hn
    refine hrL (ball_subset_ball (min_le_left _ _) hw) ⟨g.symm w, ⟨(g.symm w).2.1, hn⟩, ?_⟩
    simp
  have hdisj : Disjoint (ball p (1 / 4)) (ball q (1 / 4)) :=
    ball_disjoint_ball (by rw [dist_eq_norm, hd]; norm_num)
  have hK : IsCompact ((fun w => (g.symm w : Plane)) '' (Subtype.val ⁻¹'
      (closedBall (0 : Plane) 1 \ ball 0 (min r 1)) : Set ↥(closedBall (0 : Plane) 1 \ {0}))) := by
    refine IsCompact.image ?_ (continuous_subtype_val.comp g.symm.continuous)
    refine Topology.IsInducing.subtypeVal.isCompact_preimage'
      ((isCompact_closedBall (0 : Plane) 1).diff isOpen_ball) ?_
    rw [Subtype.range_coe]
    exact fun x hx => ⟨hx.1, fun h => hx.2 (h ▸ mem_ball_self hr')⟩
  have key : ∀ c ∈ ({p, q} : Set Plane),
      Disjoint ((fun w => (g.symm w : Plane)) '' W) (ball c (1 / 4)) → False := fun c hc hcd => by
    refine hno c hc _ hK (fun _ ⟨w, _, e⟩ => e ▸ (g.symm w).2) fun x hx => ?_
    refine ⟨g ⟨x, hmem c hc x hx.1 hx.2⟩, ⟨(g _).2.1, fun hw => ?_⟩, by simp⟩
    exact hcd.ne_of_mem ⟨_, hw, rfl⟩ hx.1 (by simp)
  rcases (hW.image _ (continuous_subtype_val.comp g.symm.continuous).continuousOn).subset_or_subset
    isOpen_ball isOpen_ball hdisj hWb with h | h
  · exact key q (Or.inr rfl) (hdisj.mono_left h)
  · exact key p (Or.inl rfl) (hdisj.symm.mono_left h)

variable {n : ℕ} {P : Surface.GluingPattern n} {S : Type*} [TopologicalSpace S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) 1 S]

/-- The map of a thickened graph into an open subsurface that contains it. -/
def restrictCod (e : C(GluingPattern.Carrier.{0} P, S)) (U : TopologicalSpace.Opens S)
    (h : ∀ m, e m ∈ U) : C(GluingPattern.Carrier.{0} P, U) :=
  ⟨fun m => ⟨e m, h m⟩, e.continuous.subtype_mk _⟩

/-- An embedded thickened graph of a closed surface as one of an open subsurface containing it. -/
theorem restrictCod_spec [CompactSpace S]
    {o : Manifold.Orientation (𝓡 2) S} {e : C(GluingPattern.Carrier.{0} P, S)}
    (he : IsFatGraphEmbedding o e) (U : TopologicalSpace.Opens S) (h : ∀ m, e m ∈ U)
    (hU : closure (range e) ⊆ U) :
    IsOpenEmbedding (restrictCod e U h) ∧
      IsLocalDiffeomorph (FactorizationHomology.orthantCorners ∅) (𝓡 2) ∞ (restrictCod e U h) ∧
      (Manifold.orientationOfAtlasEq (I := FactorizationHomology.orthantCorners ∅)
        (GluingPattern.atlas_eq_proj.{0} P)
        ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses (o.restrictOpens U)
          (restrictCod e U h) ∧
      IsCompact (closure (range (restrictCod e U h))) := by
  obtain ⟨heo, hed, her, -, -⟩ := he
  have hed' := Manifold.isLocalDiffeomorph_codRestrict_opens hed U h
  refine ⟨IsOpenEmbedding.of_comp _ U.2.isOpenEmbedding_subtypeVal heo, hed', fun x => ?_, ?_⟩
  · obtain ⟨A, hA, hAo⟩ := her x
    have hd : MDifferentiableAt (FactorizationHomology.orthantCorners ∅) (𝓡 2)
        (restrictCod e U h) x := hed'.contMDiff.mdifferentiable (by simp) x
    refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
    have hv := mfderiv_comp x (g := (Subtype.val : U → S)) (f := ⇑(restrictCod e U h))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hd
    rw [Manifold.mfderiv_opens_subtype_val] at hv
    exact DFunLike.congr_fun hv v
  · rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← range_comp]
    exact IsInducing.subtypeVal.isCompact_preimage' isClosed_closure.isCompact
      (hU.trans Subtype.range_coe.superset)

/-- The closed surface without the points `T` of the plaquette `φ`, and the graph in it: the
plaquette becomes the disc without them. -/
theorem exists_puncture [CompactSpace S] [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} {e : C(GluingPattern.Carrier.{0} P, S)}
    (he : IsFatGraphEmbedding o e) (φ : ↥(range e)ᶜ ≃ₜ closedBall (0 : Plane) 1) {T : Set Plane}
    (hT : T.Finite) (hTb : T ⊆ ball 0 1) :
    ∃ (U : TopologicalSpace.Opens S) (f : C(GluingPattern.Carrier.{0} P, U)),
      (∀ m, (f m : S) = e m) ∧
      (U : Set S)ᶜ = Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹' T)) ∧
      IsOpenEmbedding f ∧
      IsLocalDiffeomorph (FactorizationHomology.orthantCorners ∅) (𝓡 2) ∞ f ∧
      (Manifold.orientationOfAtlasEq (I := FactorizationHomology.orthantCorners ∅)
        (GluingPattern.atlas_eq_proj.{0} P)
        ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses (o.restrictOpens U) f ∧
      IsCompact (closure (range f)) ∧
      Nonempty (↥(range f)ᶜ ≃ₜ ↥(closedBall (0 : Plane) 1 \ T)) := by
  let R : Set S := Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹' T))
  have hR : R.Finite :=
    ((hT.preimage Subtype.val_injective.injOn).preimage φ.injective.injOn).image _
  let U : TopologicalSpace.Opens S := ⟨Rᶜ, hR.isClosed.isOpen_compl⟩
  have hmem : ∀ m, e m ∈ U := fun m ⟨z, _, hz⟩ => z.2 (hz ▸ mem_range_self m)
  -- a point of `R` is inside the disc, so away from the graph
  have hclo : closure (range e) ⊆ U := by
    rintro y hy ⟨z, hz, rfl⟩
    refine (interior_compl (s := range e)).subset ?_ hy
    rw [← Surface.image_isPlanarAt_eq_interior fun x _ =>
      (⟨chartAt Plane x, mem_chart_source Plane x⟩ : Surface.IsPlanarAt x)]
    refine ⟨z, (Surface.isPlanarAt_homeomorph_iff φ).1 (Surface.IsPlanarAt.of_mem_interior ?_
      (Surface.isPlanarAt_euclideanSpace _)), rfl⟩
    rw [interior_closedBall _ one_ne_zero]
    exact hTb hz
  obtain ⟨h1, h2, h3, h4⟩ := restrictCod_spec he U hmem hclo
  refine ⟨U, restrictCod e U hmem, fun _ => rfl, compl_compl R, h1, h2, h3, h4, ?_⟩
  refine ⟨?_⟩
  refine Homeomorph.trans (?_ : ↥(range (restrictCod e U hmem))ᶜ ≃ₜ
    {z : ↥(range e)ᶜ // (φ z : Plane) ∉ T}) ?_
  · refine
      { toFun := fun y => ⟨⟨y.1.1, fun ⟨m, hm⟩ => y.2 ⟨m, Subtype.ext hm⟩⟩,
          fun h => y.1.2 ⟨_, h, rfl⟩⟩
        invFun := fun z => ⟨⟨z.1.1, fun ⟨w, hw, e⟩ => z.2 (Subtype.ext e ▸ hw)⟩,
          fun ⟨m, hm⟩ => z.1.2 ⟨m, congrArg Subtype.val hm⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _).subtype_mk _ }
  · refine (φ.subtype (q := fun w : ↥(closedBall (0 : Plane) 1) => (w : Plane) ∉ T)
      fun _ => Iff.rfl).trans
      { toFun := fun w => ⟨w.1.1, w.1.2, w.2⟩
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, w.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- **A marked point inside a plaquette.** Without the centre of its one disc a closed surface
still has the fat graph. -/
theorem isFatGraphEmbedding_puncture [CompactSpace S] [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} {e : C(GluingPattern.Carrier.{0} P, S)}
    (he : IsFatGraphEmbedding o e) (φ : ↥(range e)ᶜ ≃ₜ closedBall (0 : Plane) 1) :
    ∃ (U : TopologicalSpace.Opens S) (f : C(GluingPattern.Carrier.{0} P, U)),
      IsFatGraphEmbedding (o.restrictOpens U) f ∧
        ∃ x ∈ (range f)ᶜ, ¬ IsCompact (connectedComponentIn (range f)ᶜ x) := by
  obtain ⟨U, f, -, -, h1, h2, h3, h4, ⟨ψ⟩⟩ :=
    exists_puncture he φ (finite_singleton (0 : Plane)) (by simp)
  have hp : IsPreconnected (range f)ᶜ := by
    refine isPreconnected_iff_preconnectedSpace.2 ?_
    have : PreconnectedSpace ↥(closedBall (0 : Plane) 1 \ {0}) := by
      refine isPreconnected_iff_preconnectedSpace.1 ?_
      convert isPreconnected_norm_mem (isPreconnected_Ioc (a := (0 : ℝ)) (b := 1))
        Ioc_subset_Ioi_self using 1
      ext x
      simp [and_comm]
    exact ψ.symm.surjective.denseRange.preconnectedSpace ψ.symm.continuous
  have hb : axisPoint (1 / 2) ∈ closedBall (0 : Plane) 1 \ {0} := by
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_closedBall_zero_iff, norm_axisPoint]; norm_num
    · have h' := congrArg (fun q : Plane => q 0) h; norm_num [axisPoint] at h'
  refine ⟨U, f, ⟨h1, h2, h3, h4, fun x hx => Or.inr ?_⟩, _, (ψ.symm ⟨_, hb⟩).2, fun hc => ?_⟩
  · rw [hp.connectedComponentIn hx]
    exact ⟨ψ⟩
  · rw [hp.connectedComponentIn (ψ.symm ⟨_, hb⟩).2] at hc
    have := isCompact_iff_compactSpace.1 hc
    exact isEmpty_homeomorph_puncturedDisc.false ψ

/-- **At most one marked point in a plaquette.** Without two points of its one disc a closed
surface does not have the graph as a fat graph. -/
theorem not_isFatGraphEmbedding_puncture_two [CompactSpace S] [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} {e : C(GluingPattern.Carrier.{0} P, S)}
    (he : IsFatGraphEmbedding o e) (φ : ↥(range e)ᶜ ≃ₜ closedBall (0 : Plane) 1) :
    ∃ (U : TopologicalSpace.Opens S) (f : C(GluingPattern.Carrier.{0} P, U)),
      (∀ m, (f m : S) = e m) ∧ IsOpenEmbedding f ∧
      IsLocalDiffeomorph (FactorizationHomology.orthantCorners ∅) (𝓡 2) ∞ f ∧
      (Manifold.orientationOfAtlasEq (I := FactorizationHomology.orthantCorners ∅)
        (GluingPattern.atlas_eq_proj.{0} P)
        ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses (o.restrictOpens U) f ∧
      IsCompact (closure (range f)) ∧ ¬ IsFatGraphEmbedding (o.restrictOpens U) f := by
  obtain ⟨U, f, hfe, -, h1, h2, h3, h4, ⟨ψ⟩⟩ := exists_puncture he φ
    (T := {axisPoint (1 / 2), axisPoint (-(1 / 2))}) (toFinite _)
    (by rintro x (rfl | rfl) <;> rw [mem_ball_zero_iff, norm_axisPoint] <;> norm_num)
  refine ⟨U, f, hfe, h1, h2, h3, h4, fun h => ?_⟩
  have hp : IsPreconnected (range f)ᶜ := by
    refine isPreconnected_iff_preconnectedSpace.2 ?_
    have := isPreconnected_iff_preconnectedSpace.1 isPreconnected_disc_sdiff_pair
    exact ψ.symm.surjective.denseRange.preconnectedSpace ψ.symm.continuous
  have h0 : (0 : Plane) ∈ closedBall (0 : Plane) 1 \ {axisPoint (1 / 2), axisPoint (-(1 / 2))} := by
    refine ⟨mem_closedBall_self zero_le_one, ?_⟩
    rintro (h | h) <;> have h' := congrArg (fun q : Plane => q 0) h <;> norm_num [axisPoint] at h'
  have hpl := h.2.2.2.2 _ (ψ.symm ⟨0, h0⟩).2
  rw [hp.connectedComponentIn (ψ.symm ⟨0, h0⟩).2] at hpl
  exact not_isPlaquette_two_punctures ψ hpl

end FurtherTheory.FatGraph
