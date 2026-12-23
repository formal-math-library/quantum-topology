import Canon.Lemmas.CurveDiagram.ConvexDisc
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Disc
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Smooth closed discs and closed discs of a surface

A closed disc of a surface `S` is either a subspace homeomorphic to the closed unit disc
(`CurveDiagram.IsClosedDisc`) or, for a smooth surface in a vector space, the image `Ω` of the
closed unit disc under a smooth patch, taken together with the image `C` of the unit circle
(`Canon.IsClosedDisc`).

## Main results

* `Published.Links.ClosedDisc.isClosedDisc_iff`: the pair `(Ω, C)` is a disc in the second sense
  exactly when `Ω` is a disc in the first sense with frontier `C` and this frontier is smooth.
* `Published.Links.ClosedDisc.exists_isClosedDisc_not_smooth`: a square of the plane is a disc in
  the first sense only.
-/

noncomputable section

open scoped ContDiff
open Set Filter Function Metric Topology

namespace Published.Links.ClosedDisc

open Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S Ω C : Set V}

/-- A patch of a surface as a map into the surface. -/
def toSurface (φ : SurfacePatch S) (z : ℂ) : S := ⟨φ z, φ.mem z⟩

lemma isOpenEmbedding_toSurface (φ : SurfacePatch S) : IsOpenEmbedding (toSurface φ) := by
  refine .of_continuous_injective_isOpenMap (φ.continuous.subtype_mk _)
    (fun a b h => φ.injective (congrArg Subtype.val h)) fun U hU => ?_
  obtain ⟨W, hW, h⟩ := φ.exists_open_image U hU
  refine ⟨W, hW, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨z, hz, e⟩ := h.ge ⟨x.2, hx⟩
    exact ⟨z, hz, Subtype.ext e⟩
  · rintro ⟨z, hz, rfl⟩
    exact (h.le (mem_image_of_mem _ hz)).2

/-- A smooth closed disc is a closed disc of the surface, and its edge is the frontier. -/
theorem exists_isClosedDisc (h : Canon.IsClosedDisc S Ω C) :
    ∃ K : Set S, CurveDiagram.IsClosedDisc S K ∧ (↑) '' K = Ω ∧ (↑) '' frontier K = C := by
  obtain ⟨φ, rfl, rfl⟩ := h
  have hφ := isOpenEmbedding_toSurface φ
  set K := toSurface φ '' closedBall 0 1
  have hK : IsClosed K := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  refine ⟨K, ⟨toSurface φ ∘ (↑), hφ.isEmbedding.comp .subtypeVal, ?_⟩, (image_comp _ _ _).symm, ?_⟩
  · rw [range_comp, Subtype.range_coe]
  · have hf : frontier K = toSurface φ '' sphere 0 1 := by
      rw [← frontier_closedBall (0 : ℂ) one_ne_zero,
        ← preimage_image_eq (closedBall (0 : ℂ) 1) hφ.injective,
        ← hφ.isOpenMap.preimage_frontier_eq_frontier_preimage hφ.continuous,
        image_preimage_eq_of_subset (hK.frontier_subset.trans (image_subset_range _ _))]
    rw [hf, ← image_comp]
    rfl

/-- The edge of a smooth closed disc is smooth: at each of its points a patch of the surface sends
the upper half plane into the disc and the rest of the plane off it. -/
theorem exists_patch_edge (h : Canon.IsClosedDisc S Ω C) {x : V} (hx : x ∈ C) :
    ∃ φ : SurfacePatch S, φ 0 = x ∧ ∀ z, φ z ∈ Ω ↔ 0 ≤ z.im := by
  obtain ⟨φ, rfl, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := hx
  rw [mem_sphere_zero_iff_norm] at hw
  obtain ⟨χ, hχ, h0, hc⟩ := exists_straighten (f := fun z => 1 - ‖z‖ ^ 2) (z₀ := w)
    (contDiff_const.sub (contDiff_norm_sq ℝ)) (by simp [hw]) fun h => by
      have h1 : HasFDerivAt (fun z : ℂ => 1 - ‖z‖ ^ 2) _ w :=
        (HasStrictFDerivAt.hasFDerivAt (hasStrictFDerivAt_norm_sq w)).const_sub 1
      rw [h1.fderiv] at h
      have := congrArg (fun A : ℂ →L[ℝ] ℝ => A w) h
      simp [hw] at this
  refine ⟨φ.comp hχ, congrArg φ h0, fun z => ?_⟩
  obtain ⟨c, hc, e⟩ := hc z
  rw [SurfacePatch.comp_apply, φ.injective.mem_set_image, mem_closedBall_zero_iff,
    ← sq_le_one_iff₀ (norm_nonneg _), ← sub_nonneg, e, mul_nonneg_iff_of_pos_left hc]

/-- **Invariance of domain** for maps of the plane to a smooth surface. -/
lemma isOpen_image (hS : IsSmoothSurface S) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → S}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨φ, w, hw⟩ := hS (f u) (f u).2
  have hφ := isOpenEmbedding_toSurface φ
  set U' := U ∩ f ⁻¹' range (toSurface φ)
  have hmem : ∀ z ∈ U', toSurface φ (φ.inv (f z)) = f z := fun z hz => by
    obtain ⟨v, hv⟩ := hz.2
    exact Subtype.ext (φ.apply_inv ⟨v, congrArg Subtype.val hv⟩)
  have hU' : IsOpen ((fun z => φ.inv (f z)) '' U') := by
    refine Complex.isOpen_image_of_continuousOn_of_injOn
      (hf.isOpen_inter_preimage hU hφ.isOpen_range) ?_ fun a ha b hb h => ?_
    · refine φ.continuousOn_inv.comp (continuous_subtype_val.comp_continuousOn
        (hf.mono inter_subset_left)) fun z hz => ?_
      exact ⟨_, congrArg Subtype.val (hmem z hz)⟩
    · exact hinj ha.1 hb.1 (by rw [← hmem a ha, ← hmem b hb]; exact congrArg _ h)
  refine mem_of_superset ((hφ.isOpenMap _ hU').mem_nhds ?_) ?_
  · have hu' : u ∈ U' := ⟨hu, w, Subtype.ext hw⟩
    exact ⟨_, mem_image_of_mem _ hu', hmem u hu'⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz.1, (hmem z hz).symm⟩

/-- The frontier of a closed disc of a smooth surface is the image of the unit circle. -/
lemma frontier_range (hS : IsSmoothSurface S) {e : closedBall (0 : ℂ) 1 → S}
    (he : IsEmbedding e) : frontier (range e) = e '' {z | ‖(z : ℂ)‖ = 1} := by
  have hK : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  have key : ∀ z, e z ∈ interior (range e) ↔ ‖(z : ℂ)‖ < 1 := fun z => by
    constructor
    · intro hz
      obtain ⟨φ, w, hw⟩ := hS (e z) (e z).2
      have hφ := isOpenEmbedding_toSurface φ
      set U := toSurface φ ⁻¹' interior (range e)
      have hU : IsOpen U := isOpen_interior.preimage hφ.continuous
      set g : ℂ → closedBall (0 : ℂ) 1 := fun v => invFun e (toSurface φ v)
      have hg : ∀ v ∈ U, e (g v) = toSurface φ v := fun v hv =>
        invFun_eq (mem_range.1 (interior_subset hv))
      have hopen : IsOpen ((fun v => (g v : ℂ)) '' U) := by
        refine Complex.isOpen_image_of_continuousOn_of_injOn hU
          (continuous_subtype_val.comp_continuousOn ?_) fun a ha b hb h => ?_
        · rw [continuousOn_iff_continuous_domRestrict, he.isInducing.continuous_iff]
          exact (hφ.continuous.comp continuous_subtype_val).congr fun v => (hg v v.2).symm
        · exact hφ.injective (by rw [← hg a ha, ← hg b hb, Subtype.ext h])
      have hw' : toSurface φ w = e z := Subtype.ext hw
      have hwU : w ∈ U := by rwa [mem_preimage, hw']
      have hgw : g w = z := he.injective ((hg w hwU).trans hw')
      have hsub : (fun v => (g v : ℂ)) '' U ⊆ closedBall 0 1 := by
        rintro _ ⟨v, -, rfl⟩
        exact (g v).2
      have := interior_maximal hsub hopen ⟨w, hwU, rfl⟩
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
      rwa [← hgw]
    · intro hz
      set f : ℂ → S := extend Subtype.val e fun _ => e z
      have hf : ∀ v : closedBall (0 : ℂ) 1, f v = e v := fun v =>
        Subtype.val_injective.extend_apply _ _ v
      have hfc : ContinuousOn f (closedBall 0 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact he.continuous.congr fun v => (hf v).symm
      have hfi : InjOn f (closedBall 0 1) := fun a ha b hb h => by
        rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩] at h
        exact congrArg Subtype.val (he.injective h)
      refine mem_interior.2 ⟨f '' ball 0 1, ?_, isOpen_image hS isOpen_ball
        (hfc.mono ball_subset_closedBall) (hfi.mono ball_subset_closedBall), z,
        mem_ball_zero_iff.2 hz, hf z⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨v, ball_subset_closedBall hv⟩, (hf ⟨v, ball_subset_closedBall hv⟩).symm⟩
  rw [hK.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    rw [key, not_lt] at hz
    exact ⟨z, le_antisymm (mem_closedBall_zero_iff.1 z.2) hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_range_self z, by rw [key]; exact hz.ge.not_gt⟩

/-- A patch of a surface whose image lies in a set is a patch of the part of the surface in it. -/
def restrict (φ : SurfacePatch S) {W : Set V} (h : ∀ z, φ z ∈ W) : SurfacePatch (S ∩ W) where
  toFun := φ
  contDiff := φ.contDiff
  injective := φ.injective
  injective_fderiv := φ.injective_fderiv
  mem z := ⟨φ.mem z, h z⟩
  exists_open_image U hU := by
    obtain ⟨O, hO, e⟩ := φ.exists_open_image U hU
    refine ⟨O, hO, ?_⟩
    rw [inter_right_comm, ← e, inter_eq_left.2 (image_subset_iff.2 fun z _ => h z)]

/-- A patch of an open part of a surface is a patch of the surface. -/
def extendPatch {W : Set V} (hW : IsOpen W) (φ : SurfacePatch (S ∩ W)) : SurfacePatch S where
  toFun := φ
  contDiff := φ.contDiff
  injective := φ.injective
  injective_fderiv := φ.injective_fderiv
  mem z := (φ.mem z).1
  exists_open_image U hU := by
    obtain ⟨O, hO, e⟩ := φ.exists_open_image U hU
    exact ⟨W ∩ O, hW.inter hO, e.trans (inter_assoc _ _ _)⟩

/-- At a point of an open part of a surface a patch shrinks to a patch of this part, which keeps
the upper half plane if the point is the origin of the patch. -/
lemma exists_restrict {W : Set V} (hW : IsOpen W) (φ : SurfacePatch S) (h0 : φ 0 ∈ W) :
    ∃ ψ : SurfacePatch (S ∩ W), ψ 0 = φ 0 ∧ ∀ z, ∃ w, ψ z = φ w ∧ (0 ≤ w.im ↔ 0 ≤ z.im) ∧
      (w.im = 0 ↔ z.im = 0) := by
  obtain ⟨ε, -, χ, hχ, hχ0, -, hχW, hc⟩ := φ.exists_shrink
    (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds h0))
  refine ⟨restrict (φ.comp hχ) fun z => hχW ⟨χ z, mem_range_self z, rfl⟩, congrArg φ hχ0,
    fun z => ⟨χ z, rfl, ?_⟩⟩
  obtain ⟨c, hc, e⟩ := hc z
  rw [e, Complex.smul_im, smul_eq_mul]
  exact ⟨mul_nonneg_iff_of_pos_left hc, mul_eq_zero_iff_left hc.ne'⟩

/-- An open part of a smooth surface is a smooth surface. -/
lemma isSmoothSurface_inter (hS : IsSmoothSurface S) {W : Set V} (hW : IsOpen W) :
    IsSmoothSurface (S ∩ W) := by
  rintro x ⟨hxS, hxW⟩
  obtain ⟨φ, z, rfl⟩ := hS x hxS
  have hz : IsPlaneEmbedding fun w : ℂ => w + z :=
    .of_leftInverse (contDiff_id.add contDiff_const) (g := fun w => w - z)
      (fun _ => differentiableAt_id.sub_const z) fun w => add_sub_cancel_right w z
  obtain ⟨ψ, h, -⟩ := exists_restrict hW (φ.comp hz) (by simpa using hxW)
  exact ⟨ψ, 0, h.trans (by simp)⟩

/-- **A closed disc with smooth frontier is a smooth closed disc.** A point of the surface off the
disc is removed, so that no piece of the surface is compact, and the disc is a region of what is
left: it is compact and connected, its frontier is a circle, and maps from it to the circle lift. -/
theorem isClosedDisc_of_smooth [FiniteDimensional ℝ V] (hS : IsSmoothSurface S) {K : Set S}
    (hK : CurveDiagram.IsClosedDisc S K)
    (hsm : ∀ x ∈ frontier K, ∃ φ : SurfacePatch S, φ 0 = x ∧ ∀ z, toSurface φ z ∈ K ↔ 0 ≤ z.im) :
    Canon.IsClosedDisc S ((↑) '' K) ((↑) '' frontier K) := by
  obtain ⟨e, he, rfl⟩ := hK
  have hball : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  set K := range e
  have hKc : IsClosed K := (isCompact_range he.continuous).isClosed
  have hfr := frontier_range hS he
  -- a point of the surface off the disc, in the same component
  set x₀ : S := e ⟨1, by simp⟩
  have hx₀ : x₀ ∈ frontier K := hfr ▸ ⟨_, by simp, rfl⟩
  set A := connectedComponent x₀
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨φ, z, hz⟩ := hS x x.2
    have hφ := isOpenEmbedding_toSurface φ
    have hxφ : x ∈ range (toSurface φ) := ⟨z, Subtype.ext hz⟩
    refine mem_of_superset (hφ.isOpen_range.mem_nhds hxφ) ?_
    rw [show A = connectedComponent x from connectedComponent_eq hx]
    exact (isPreconnected_range hφ.continuous).subset_connectedComponent hxφ
  obtain ⟨q, hqA, hqK⟩ : ∃ q ∈ A, q ∉ K := by
    obtain ⟨φ, h0, hφ⟩ := hsm x₀ hx₀
    have hr := isPreconnected_range (isOpenEmbedding_toSurface φ).continuous
    exact ⟨toSurface φ (-Complex.I),
      hr.subset_connectedComponent ⟨0, Subtype.ext h0⟩ (mem_range_self _),
      fun h => absurd ((hφ _).1 h) (by norm_num)⟩
  obtain ⟨W, hW, hWA⟩ : ∃ W : Set V, IsOpen W ∧ (↑) ⁻¹' W = A \ {q} :=
    isOpen_induced_iff.1 (hA.sdiff isClosed_singleton)
  have hmemW : ∀ x : S, (x : V) ∈ W ↔ x ∈ A ∧ x ≠ q := fun x => Set.ext_iff.1 hWA x
  have hKA : K ⊆ A := (isPreconnected_range he.continuous).subset_connectedComponent
    (hKc.frontier_subset hx₀)
  have hKW : ∀ x ∈ K, (x : V) ∈ W := fun x hx => (hmemW x).2 ⟨hKA hx, fun h => hqK (h ▸ hx)⟩
  have hnhds : ∀ (B : Set V) (x : S), (x : V) ∈ W →
      (B ∈ 𝓝[S ∩ W] (x : V) ↔ (↑) ⁻¹' B ∈ 𝓝 x) := fun B x hx => by
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hx)),
      ← preimage_coe_mem_nhds_subtype]
  have hreg : IsRegion (S ∩ W) ((↑) '' K) ((↑) '' frontier K) := by
    refine ⟨(isCompact_range he.continuous).image continuous_subtype_val,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.2, hKW x hx⟩
    · exact (isConnected_range he.continuous).image _ continuous_subtype_val.continuousOn
    · have : ConnectedSpace (sphere (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
        (isConnected_sphere (by simp) _ zero_le_one)
      have hr : frontier K = range fun z : sphere (0 : ℂ) 1 =>
          e ⟨z, sphere_subset_closedBall z.2⟩ := hfr.trans <| Set.ext fun x =>
        ⟨fun ⟨z, hz, hx⟩ => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, hx⟩,
          fun ⟨z, hx⟩ => ⟨_, mem_sphere_zero_iff_norm.1 z.2, hx⟩⟩
      rw [hr]
      exact (isConnected_range (he.continuous.comp (continuous_subtype_val.subtype_mk _))).image _
        continuous_subtype_val.continuousOn
    · exact image_mono hKc.frontier_subset
    · rw [← range_comp]
      intro f
      have := (IsEmbedding.subtypeVal.comp he).toHomeomorph.symm.contractibleSpace
      exact Circle.exists_lift_of_nullhomotopic f ((id_nullhomotopic _).comp_right f)
    · rintro _ ⟨x, hx, rfl⟩ hxC
      rw [hnhds _ x (hKW x hx), preimage_image_eq _ Subtype.val_injective,
        ← mem_interior_iff_mem_nhds]
      exact by_contra fun h => hxC ⟨x, ⟨subset_closure hx, h⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨φ, h0, hφ⟩ := hsm x hx
      obtain ⟨ψ, hψ0, hψ⟩ := exists_restrict hW φ (h0 ▸ hKW x (hKc.frontier_subset hx))
      refine ⟨ψ, hψ0.trans h0, fun z => ?_⟩
      obtain ⟨w, hw, h₁, h₂⟩ := hψ z
      have hφ' := isOpenEmbedding_toSurface φ
      have hpre : toSurface φ ⁻¹' K = {z | 0 ≤ z.im} := Set.ext hφ
      have hpre' : toSurface φ ⁻¹' frontier K = {z | z.im = 0} := by
        rw [hφ'.isOpenMap.preimage_frontier_eq_frontier_preimage hφ'.continuous, hpre,
          Complex.frontier_setOfPred_le_im]
      rw [hw, ← h₁, ← h₂]
      exact ⟨(Subtype.val_injective.mem_set_image (a := toSurface φ w)).trans (hφ w),
        (Subtype.val_injective.mem_set_image (a := toSurface φ w)).trans (Set.ext_iff.1 hpre' w)⟩
  obtain ⟨φ, h₁, h₂⟩ := hreg.isClosedDisc (isSmoothSurface_inter hS hW) fun B hB hBc hBne => by
    by_contra! h
    obtain ⟨x, hx⟩ := hBne
    have hcl : IsClopen ((↑) ⁻¹' B : Set S) := ⟨hBc.isClosed.preimage continuous_subtype_val,
      isOpen_iff_mem_nhds.2 fun y hy => (hnhds B y (hB hy).2).1 (h y hy)⟩
    have hxA : (⟨x, (hB hx).1⟩ : S) ∈ A := ((hmemW ⟨x, (hB hx).1⟩).1 (hB hx).2).1
    have hq := hcl.connectedComponent_subset (x := ⟨x, (hB hx).1⟩) hx
      ((connectedComponent_eq hxA).le hqA)
    exact ((hmemW q).1 (hB hq).2).2 rfl
  exact ⟨extendPatch hW φ, h₁, h₂⟩

/-- **Smooth closed discs are the closed discs with smooth edge.** In a smooth surface `S`, the pair
`(Ω, C)` is a disc with its edge in the sense of `Canon.IsClosedDisc` exactly when `Ω` is a closed
disc `K` of `S` in the sense of `CurveDiagram.IsClosedDisc`, `C` is the frontier of `K` in `S`, and
this frontier is smooth: at each of its points some patch of `S` sends the closed upper half plane
into `Ω` and the rest of the plane off it. -/
theorem isClosedDisc_iff [FiniteDimensional ℝ V] (hS : IsSmoothSurface S) :
    Canon.IsClosedDisc S Ω C ↔ ∃ K : Set S, CurveDiagram.IsClosedDisc S K ∧ (↑) '' K = Ω ∧
      (↑) '' frontier K = C ∧ ∀ x ∈ C, ∃ φ : SurfacePatch S, φ 0 = x ∧ ∀ z, φ z ∈ Ω ↔ 0 ≤ z.im := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨K, hK, h₁, h₂⟩ := exists_isClosedDisc h
    exact ⟨K, hK, h₁, h₂, fun x => exists_patch_edge h⟩
  · rintro ⟨K, hK, rfl, rfl, h⟩
    refine isClosedDisc_of_smooth hS hK fun x hx => ?_
    obtain ⟨φ, h0, hφ⟩ := h x ⟨x, hx, rfl⟩
    exact ⟨φ, h0, fun z =>
      (Subtype.val_injective.mem_set_image (a := toSurface φ z)).symm.trans (hφ z)⟩

/-- A square of the plane is a closed disc in the sense of `CurveDiagram.IsClosedDisc` and not in
the sense of `Canon.IsClosedDisc`, whatever its edge, because it has corners. -/
theorem exists_isClosedDisc_not_smooth : ∃ K : Set (univ : Set ℂ),
    CurveDiagram.IsClosedDisc (univ : Set ℂ) K ∧
      ∀ C : Set ℂ, ¬ Canon.IsClosedDisc univ ((↑) '' K) C := by
  set Q : Set ℂ := Icc 0 1 ×ℂ Icc 0 1
  have hint : interior Q = Ioo 0 1 ×ℂ Ioo 0 1 := by
    rw [Complex.interior_reProdIm, interior_Icc]
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨e, he, hr, -⟩ := CurveDiagram.exists_isEmbedding_range_eq_of_convex (K := Q)
    (((convex_Icc 0 1).linear_preimage Complex.reLm).inter
      ((convex_Icc 0 1).linear_preimage Complex.imLm)) hQ
    (hint ▸ ⟨⟨1 / 2, 1 / 2⟩, by norm_num [Complex.mem_reProdIm]⟩)
  refine ⟨(Homeomorph.Set.univ ℂ).symm '' Q, ⟨(Homeomorph.Set.univ ℂ).symm ∘ e,
    (Homeomorph.Set.univ ℂ).symm.isEmbedding.comp he, by rw [range_comp, hr]⟩, fun C hC => ?_⟩
  obtain ⟨K, -, h₁, rfl⟩ := exists_isClosedDisc hC
  obtain rfl := Subtype.val_injective.image_injective h₁
  have hc : (1 + Complex.I : ℂ) ∈ Subtype.val '' frontier ((Homeomorph.Set.univ ℂ).symm '' Q) := by
    rw [← Homeomorph.image_frontier, ← image_comp]
    refine ⟨1 + Complex.I, ?_, rfl⟩
    rw [hQ.isClosed.frontier_eq, hint]
    simp [Q, Complex.mem_reProdIm]
  obtain ⟨φ, h0, hφ⟩ := exists_patch_edge hC hc
  have hmem : ∀ t : ℝ, φ t ∈ Q := fun t => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := (hφ t).2 (Complex.ofReal_im t).ge
    exact e ▸ hw
  have hd : HasDerivAt (fun t : ℝ => φ t) (fderiv ℝ φ 0 1) 0 := by
    have h1 := (φ.contDiff.differentiable (by simp) ((0 : ℝ) : ℂ)).hasFDerivAt
    exact (h1.comp_hasDerivAt (0 : ℝ) Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
  have hmax : ∀ L : ℂ →L[ℝ] ℝ, L (1 + Complex.I) = 1 → (∀ z ∈ Q, L z ≤ 1) →
      L (fderiv ℝ φ 0 1) = 0 := fun L h1 hL =>
    IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun t => by
      simpa [h0, h1] using hL _ (hmem t)) (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd)
  refine one_ne_zero (φ.injective_fderiv 0 (a₁ := 1) (a₂ := 0) ?_)
  rw [map_zero]
  exact Complex.ext (hmax Complex.reCLM (by simp) fun z hz => hz.1.2)
    (hmax Complex.imCLM (by simp) fun z hz => hz.2.2)

end Published.Links.ClosedDisc
