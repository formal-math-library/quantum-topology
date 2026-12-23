/-
Spin characterizations of a flat surface: framed meridians and uniqueness.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FurtherNotions.SpinSurface.FlatSpin
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting
import Canon.Lemmas.Surface.Circle

/-!
# Spin characterizations of a flat surface

Let `F` be a closed subset of an oriented four-manifold `W` which is flat of codimension two.  A
spin structure of the complement extends across a component of `F` exactly when it has the value
`1` on the rim of a disc of frames that meets the component.  When `W` is simply connected, at most
one spin structure of the complement extends across no component of `F`.

## Main results

* `FurtherNotions.SpinSurface.ExtendsAcross.apply_eq_one`: the value on the rim of a disc of frames.
* `FurtherNotions.SpinSurface.extendsAcross_of_isTrivialAt`: one framed meridian decides.
* `FurtherNotions.SpinSurface.exists_disc_forall_apply_eq`: a small disc of frames on whose rim a spin
  characterization has the value `-1`.
* `FurtherNotions.SpinSurface.IsSpinCharacterization.eq`: there is at most one spin characterization.
-/

open Set Topology Metric Module Manifold SimplyConnectedFour TopologicalSpace
open scoped Manifold

noncomputable section

namespace FurtherNotions.SpinSurface

open PlaneChart OrientedFrameBundle

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {oW : Manifold.Orientation (𝓡∂ 4) W} {U : Opens W} [ConnectedSpace U]
  {q : OrientedFrameBundle (oW.restrictOpens U)} {s : SpinStructureB (oW.restrictOpens U) q}

/-- A spin structure which extends across `K` has the value `1` on every loop of frames that is the
rim of a disc of frames over the union with `K`.  So a spin structure with the value `-1` on one
such rim does not extend. -/
theorem ExtendsAcross.apply_eq_one {K : Set W} (h : ExtendsAcross s K)
    (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW))
    (hΔ : ∀ w, (proj (Δ w) : W) ∈ (U : Set W) ∪ K)
    {δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))}
    (hδ : IsImageLoop (Subtype.val : U → W) δ (Δ.comp Circle.toClosedBall))
    {g : FundamentalGroup (OrientedFrameBundle (oW.restrictOpens U)) q}
    (hg : FundamentalGroup.RepresentsLoop g δ) : s.1 g = 1 := by
  obtain ⟨V, hV, hUV, hVc, r, t, ht⟩ := h
  obtain ⟨γ, hγ, hst⟩ := ht δ
  have hPV : PathConnectedSpace (OrientedFrameBundle (oW.restrictOpens V)) :=
    ⟨⟨r⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop r γ
  -- the disc of frames lies in the frames of `V`
  have hval := oW.restrictOpens_preserves V
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 (Subtype.val : V → W) := contMDiff_subtype_val
  have he := isEmbedding_push hval hc IsEmbedding.subtypeVal
  choose f hf using fun w => mem_range_push hval hc (Δ w)
    ⟨⟨proj (Δ w), by rw [← SetLike.mem_coe, hV]; exact hΔ w⟩, rfl⟩
  let Δ' : C(closedBall (0 : ℂ) 1, OrientedFrameBundle (oW.restrictOpens V)) :=
    ⟨f, he.isInducing.continuous_iff.2 (Δ.continuous.congr fun w => (hf w).symm)⟩
  have hrim : γ = Δ'.comp Circle.toClosedBall := ContinuousMap.ext fun z => he.injective (by
    have h1 : γ z = inclFrames hUV (δ z) := (isImageFrame_push (preserves_inclusion hUV)
      (contMDiff_inclusion hUV) (δ z)).eq (hγ z) |>.symm
    rw [h1]
    refine (push_push (preserves_inclusion hUV) hval (oW.restrictOpens_preserves U)
      (contMDiff_inclusion hUV) hc (δ z)).trans ?_
    refine ((isImageFrame_push (oW.restrictOpens_preserves U) contMDiff_subtype_val (δ z)).eq
      (hδ z)).trans (hf _).symm)
  rw [hst g g' hg hg', hg'.eq_one_iff_nullhomotopic.2, map_one]
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  rw [hrim]
  exact ((id_nullhomotopic _).comp_right Δ').comp_left Circle.toClosedBall

variable {F : Set W} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A spin structure of the complement of a flat surface `F` which is trivial on one framed meridian
of a component extends across this component. -/
theorem extendsAcross_of_isTrivialAt (hF : IsClosed F)
    (hflat : ∀ x ∈ F, ∃ c : PlaneChart B W F, x ∈ c.source) (hU : (U : Set W) = Fᶜ) {x : W}
    {V : Opens W} (hV : (V : Set W) = (U : Set W) ∪ connectedComponentIn F x) (hUV : U ≤ V)
    [ConnectedSpace V]
    {c₀ : PlaneChart (B × (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4)))
      (OrientedFrameBundle (oW.restrictOpens V)) (proj ⁻¹' (Subtype.val ⁻¹' F))}
    (hne : (proj ⁻¹' (Subtype.val ⁻¹' F) ∩ c₀.source).Nonempty)
    (h : IsTrivialAt c₀ (inclFrames hUV) s.1) : ExtendsAcross s (connectedComponentIn F x) := by
  have hP : PathConnectedSpace (OrientedFrameBundle (oW.restrictOpens U)) :=
    ⟨⟨q⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
  have hinter : (Subtype.val : V → W) '' (Subtype.val ⁻¹' F) = connectedComponentIn F x := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      have h1 : (y : W) ∈ (U : Set W) ∪ connectedComponentIn F x := hV ▸ y.2
      exact h1.resolve_left fun hyU => (hU ▸ hyU : (y : W) ∈ Fᶜ) hy
    · have h1 : y ∈ (V : Set W) := hV ▸ Or.inr hy
      exact ⟨⟨y, h1⟩, connectedComponentIn_subset F x hy, rfl⟩
  have hcon : IsConnected (Subtype.val ⁻¹' F : Set V) := by
    obtain ⟨p, hp, -⟩ := hne
    refine ⟨⟨proj p, hp⟩, ?_⟩
    exact IsInducing.subtypeVal.isPreconnected_image.1
      ((congrArg IsPreconnected hinter).mpr isPreconnected_connectedComponentIn)
  choose c hc using fun p : {p : OrientedFrameBundle (oW.restrictOpens V) //
      p ∈ proj ⁻¹' (Subtype.val ⁻¹' F)} => exists_chart_opens hflat V p.2
  choose c₁ c₂ hc₁ _ hc₂ _ using fun p => exists_frameChart (c p) p.1 p.2 (hc p) isOpen_univ trivial
  have hcov : proj ⁻¹' (Subtype.val ⁻¹' F) ⊆ ⋃ p, (c₂ p).source := fun p hp =>
    mem_iUnion.2 ⟨⟨p, hp⟩, hc₂ ⟨p, hp⟩⟩
  obtain ⟨t, ht⟩ := exists_comp_inclFrames hUV hU s c₂ hcov fun p =>
    h.of_isPreconnected ((hF.preimage continuous_subtype_val).preimage proj.continuous) c₂
      (isOpenEmbedding_inclFrames hUV) (range_inclFrames_eq_compl hUV hU)
      (isConnected_preimage_proj (by simp) (hF.preimage continuous_subtype_val) hcon).isPreconnected
      subset_rfl hcov hne ⟨p.1, p.2, hc₂ p⟩
  exact ⟨V, hV, hUV, inferInstance, _, t, isPullback_inclusion hUV ht⟩

/-- The meridian of a chart of the frame bundle, as a loop of frames of the complement: a spin
structure which does not extend across the component has the value `-1` on it. -/
theorem exists_loop_forall_apply_eq (hF : IsClosed F)
    (hflat : ∀ x ∈ F, ∃ c : PlaneChart B W F, x ∈ c.source) (hU : (U : Set W) = Fᶜ) {x : W}
    {V : Opens W} (hV : (V : Set W) = (U : Set W) ∪ connectedComponentIn F x) (hUV : U ≤ V)
    [ConnectedSpace V]
    {c₀ : PlaneChart (B × (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4)))
      (OrientedFrameBundle (oW.restrictOpens V)) (proj ⁻¹' (Subtype.val ⁻¹' F))}
    (hne : (proj ⁻¹' (Subtype.val ⁻¹' F) ∩ c₀.source).Nonempty) :
    ∃ δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U)),
      (∀ z, inclFrames hUV (δ z) = circle c₀ z) ∧
      ∀ s : SpinStructureB (oW.restrictOpens U) q, ¬ ExtendsAcross s (connectedComponentIn F x) →
        ∀ g, FundamentalGroup.RepresentsLoop g δ → s.1 g = -1 := by
  have hP : PathConnectedSpace (OrientedFrameBundle (oW.restrictOpens U)) :=
    ⟨⟨q⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
  obtain ⟨e, he⟩ := exists_homeomorph (isOpenEmbedding_inclFrames (o := oW) hUV)
    (range_inclFrames_eq_compl hUV hU)
  let δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U)) :=
    (e.symm : C(_, OrientedFrameBundle (oW.restrictOpens U))).comp (circle c₀)
  have hδ : ∀ z, inclFrames hUV (δ z) = circle c₀ z := fun z =>
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  refine ⟨δ, hδ, fun s hs g hg => (Int.units_eq_one_or (s.1 g)).resolve_left fun h1 => hs ?_⟩
  refine extendsAcross_of_isTrivialAt hF hflat hU hV hUV hne (c₀ := c₀) ?_
  intro δ' g' hδ' hg'
  have h2 : δ' = δ := ContinuousMap.ext fun z =>
    (isOpenEmbedding_inclFrames (o := oW) hUV).injective ((hδ' z).trans (hδ z).symm)
  exact ((h2 ▸ hg' :).map_eq s.1 hg).trans h1

/-- At every point of the surface there is a chart with a loop of frames over its meridian on which
all spin characterizations have the value `-1`. -/
theorem exists_forall_apply_eq [ConnectedSpace W] (hF : IsClosed F)
    (hflat : ∀ x ∈ F, ∃ c : PlaneChart B W F, x ∈ c.source) (hU : (U : Set W) = Fᶜ) {x : W}
    (hx : x ∈ F) :
    ∃ (c : PlaneChart B W F) (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))),
      x ∈ c.source ∧ (∀ z, ((proj (δ z) : U) : W) = circle c z) ∧
      ∀ s : SpinStructureB (oW.restrictOpens U) q, ¬ ExtendsAcross s (connectedComponentIn F x) →
        ∀ g, FundamentalGroup.RepresentsLoop g δ → s.1 g = -1 := by
  let V : Opens W := ⟨_, isOpen_compl_union_component hF hflat x⟩
  have hV : (V : Set W) = (U : Set W) ∪ connectedComponentIn F x := by rw [hU]; rfl
  have hUV : U ≤ V := fun y hy => by
    have h1 : y ∈ (V : Set W) := hV ▸ Or.inl hy
    exact h1
  have hVc : ConnectedSpace V := isConnected_iff_connectedSpace.1
    (isConnected_of_compl_subset hF hflat subset_union_left)
  have hxV : x ∈ V := Or.inr (mem_connectedComponentIn hx)
  obtain ⟨p, hp⟩ := exists_proj_eq (oW.restrictOpens V) (by simp) ⟨x, hxV⟩
  have hpF : ((proj p : V) : W) ∈ F := (congrArg Subtype.val hp : ((proj p : V) : W) = x) ▸ hx
  obtain ⟨c, hc⟩ := exists_chart_opens hflat V hpF
  obtain ⟨c₁, c₂, hc₁, -, hc₂, hcirc⟩ := exists_frameChart c p hpF hc isOpen_univ trivial
  obtain ⟨δ, hδ, hs⟩ := exists_loop_forall_apply_eq (q := q) hF hflat hU hV hUV ⟨p, hpF, hc₂⟩
  refine ⟨ofOpen V.isOpen c₁, δ, ⟨c₁.toHomeomorph ⟨_, hc₁⟩, ?_⟩, fun z => ?_, hs⟩
  · show (((c₁.toHomeomorph.symm (c₁.toHomeomorph ⟨_, hc₁⟩) : c₁.source) : V) : W) = x
    rw [Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val hp
  · have h1 : (proj (inclFrames hUV (δ z)) : V) = circle c₁ z := (congrArg _ (hδ z)).trans (hcirc z)
    exact congrArg Subtype.val h1

/-- At every point of the surface there is an arbitrarily small disc of frames on whose rim all spin
characterizations have the value `-1`. -/
theorem exists_disc_forall_apply_eq [ConnectedSpace W] (hF : IsClosed F)
    (hflat : ∀ x ∈ F, ∃ c : PlaneChart B W F, x ∈ c.source) (hU : (U : Set W) = Fᶜ) {x : W}
    (hx : x ∈ F) {O : Set W} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U)))
      (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW)), (∀ w, proj (Δ w) ∈ O) ∧
      IsImageLoop (Subtype.val : U → W) δ (Δ.comp Circle.toClosedBall) ∧
      ∀ s : SpinStructureB (oW.restrictOpens U) q, ¬ ExtendsAcross s (connectedComponentIn F x) →
        ∀ g, FundamentalGroup.RepresentsLoop g δ → s.1 g = -1 := by
  let V : Opens W := ⟨_, isOpen_compl_union_component hF hflat x⟩
  have hV : (V : Set W) = (U : Set W) ∪ connectedComponentIn F x := by rw [hU]; rfl
  have hUV : U ≤ V := fun y hy => by
    have h1 : y ∈ (V : Set W) := hV ▸ Or.inl hy
    exact h1
  have hVc : ConnectedSpace V := isConnected_iff_connectedSpace.1
    (isConnected_of_compl_subset hF hflat subset_union_left)
  have hxV : x ∈ V := Or.inr (mem_connectedComponentIn hx)
  obtain ⟨p, hp⟩ := exists_proj_eq (oW.restrictOpens V) (by simp) ⟨x, hxV⟩
  have hpx : ((proj p : V) : W) = x := congrArg Subtype.val hp
  have hpF : ((proj p : V) : W) ∈ F := hpx ▸ hx
  obtain ⟨c, hc⟩ := exists_chart_opens hflat V hpF
  obtain ⟨-, c₂, -, -, hc₂, -⟩ := exists_frameChart c p hpF hc isOpen_univ trivial
  obtain ⟨c₃, hc₃, hc₃O⟩ := exists_subset c₂
    ((hO.preimage continuous_subtype_val).preimage proj.continuous) hpF hc₂
    (show ((proj p : V) : W) ∈ O from hpx ▸ hxO)
  obtain ⟨δ, hδ, hs⟩ := exists_loop_forall_apply_eq (q := q) hF hflat hU hV hUV ⟨p, hpF, hc₃⟩
  have hval := oW.restrictOpens_preserves V
  have hcv : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 (Subtype.val : V → W) := contMDiff_subtype_val
  let D : C(closedBall (0 : ℂ) 1, OrientedFrameBundle (oW.restrictOpens V)) :=
    ⟨fun w => (c₃.toHomeomorph.symm ((w : ℂ), 0) : c₃.source), by fun_prop⟩
  refine ⟨δ, (push hval hcv).comp D, fun w => hc₃O (c₃.toHomeomorph.symm ((w : ℂ), 0)).2,
    fun z => ?_, hs⟩
  have h1 : push hval hcv (D (Circle.toClosedBall z)) =
      push (oW.restrictOpens_preserves U) contMDiff_subtype_val (δ z) :=
    (congrArg (push hval hcv) (hδ z).symm).trans (push_push (preserves_inclusion hUV) hval
      (oW.restrictOpens_preserves U) (contMDiff_inclusion hUV) hcv (δ z))
  exact h1 ▸ isImageFrame_push (oW.restrictOpens_preserves U) contMDiff_subtype_val (δ z)

/-- **A flat surface in a simply connected four-manifold has at most one spin characterization.** -/
theorem IsSpinCharacterization.eq [SimplyConnectedSpace W] (hF : IsClosed F)
    (hflat : ∀ x ∈ F, ∃ c : PlaneChart B W F, x ∈ c.source)
    {s s' : SpinStructureB (oW.restrictOpens U) q} (hs : IsSpinCharacterization s F)
    (hs' : IsSpinCharacterization s' F) : s = s' := by
  have hW : ConnectedSpace W := inferInstance
  obtain ⟨α, rfl⟩ := SpinStructureB.exists_twist_eq s s'
  choose c δ hc hδ hval using fun x : F => exists_forall_apply_eq (q := q) hF hflat hs.1 x.2
  have hα : ∀ x, IsTrivialAt (c x) (Subtype.val : U → W) α := by
    intro x δ' g' hδ' hg'
    have hP : PathConnectedSpace (OrientedFrameBundle (oW.restrictOpens U)) :=
      ⟨⟨q⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop q (δ x)
    have h1 : δ' = proj.comp (δ x) :=
      ContinuousMap.ext fun z => Subtype.ext ((hδ' z).trans (hδ x z).symm)
    have h3 : α g' = α (FundamentalGroup.map proj q g) :=
      (h1 ▸ hg' :).map_eq α (hg.map proj)
    have h2 : s.1 g * α (FundamentalGroup.map proj q g) = -1 := hval x _ (hs'.2 x x.2) g hg
    rw [hval x s (hs.2 x x.2) g hg] at h2
    exact h3.trans (mul_left_cancel (h2.trans (mul_one _).symm))
  have hval' : IsOpenEmbedding (Subtype.val : U → W) := U.isOpen.isOpenEmbedding_subtypeVal
  have hUc : PathConnectedSpace U := by
    have hP : PathConnectedSpace (OrientedFrameBundle (oW.restrictOpens U)) :=
      ⟨⟨q⟩, fun p p' => OrientedFrameBundle.joined p p'⟩
    exact Function.Surjective.pathConnectedSpace
      (exists_proj_eq (oW.restrictOpens U) (by simp)) proj.continuous
  obtain ⟨-, α', hα'⟩ := exists_comp_map_eq hF c (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hc ⟨x, hx⟩⟩)
    (f := ⟨Subtype.val, continuous_subtype_val⟩) hval'
    (by rw [← hs.1]; exact Subtype.range_coe) hα
  have h1 : α = 1 := by
    rw [← hα']
    ext g
    rw [MonoidHom.comp_apply, Subsingleton.elim (FundamentalGroup.map _ _ g) 1, map_one,
      MonoidHom.one_apply]
  rw [h1]
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  show s.1 g = s.1 g * 1
  rw [mul_one]

end FurtherNotions.SpinSurface

end
