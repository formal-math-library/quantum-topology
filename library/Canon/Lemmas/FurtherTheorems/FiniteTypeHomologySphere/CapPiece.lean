/-
The interior of a cube as an open piece of the closed manifold which caps it.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Lemmas.FiniteTypeFoundations.Capping.PositiveCharts
import Canon.Lemmas.FiniteTypeFoundations.Topology.PieceCarries
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.StandardFraming.EndChart

/-!
# The interior of a capped cube

A cobordism between discs sits in the closed manifold which caps it.  Its interior is there an open
submanifold, and with the smooth structure and the orientation of the closed manifold it is an
interior piece of the cobordism.

## Main definitions and results

* `FurtherTheorems.FiniteTypeHomologySphere.KeepsPositive`: an embedding keeps the positive charts.
* `FurtherTheorems.FiniteTypeHomologySphere.capPiece`: the interior piece.
* `FurtherTheorems.FiniteTypeHomologySphere.isPositiveAlong_iff`: an embedding is positive along the
  cobordism when it keeps the positive charts.
* `FurtherTheorems.FiniteTypeHomologySphere.KeepsPositive.isOrientedPiece`: an open part of the closed
  manifold which lies in the cobordism is an oriented piece of it.
-/

open AlgebraicTopology Set Topology TopManifold TopologicalSpace Filter DoubleModels Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open FiniteTypeFoundations FiniteTypeFoundations.LocalDegree

variable {C : Cobordism 0 0} {N : BordismB.ClosedOrientedManifold 3} {i : C(C.carrier, N.carrier)}

/-- The map `i` makes every chart positive which carries the local classes of the cobordism. -/
def KeepsPositive (C : Cobordism 0 0) (N : BordismB.ClosedOrientedManifold 3)
    (i : C(C.carrier, N.carrier)) : Prop :=
  ∀ ⦃U : Set Space⦄ ⦃k : Space → C.carrier⦄ ⦃q : Space⦄, IsOpen U → ContinuousOn k U → InjOn k U →
    q ∈ U → Carries spaceClass (localClass C.orientation) k q →
      N.orientation.HasLocalSign (i ∘ k) q 1

/-- **One chart decides** whether an embedding of a cobordism keeps the positive charts. -/
theorem keepsPositive_of_hasLocalSign (hi : Function.Injective i) {U : Set Space}
    {k : Space → C.carrier} {q : Space} (hU : IsOpen U) (hc : ContinuousOn k U) (hk : InjOn k U)
    (hq : q ∈ U) (hcar : Carries spaceClass (localClass C.orientation) k q)
    (hs : N.orientation.HasLocalSign (i ∘ k) q 1) : KeepsPositive C N i := by
  have hC := C.isTopologicalManifold
  have hint : ∀ {U : Set Space} {k : Space → C.carrier} {q : Space}, IsOpen U → ContinuousOn k U →
      InjOn k U → q ∈ U → k q ∈ manifoldInterior 3 C.carrier := fun {U k q} hU hc hk hq =>
    (isOpenEmbedding_interior_of_injective hC (X := U) (fun w => by
      have : Nonempty U := ⟨w⟩
      exact ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      hc.domRestrict hk.injective).2 ⟨q, hq⟩
  exact fun U' k' q' hU' hc' hk' hq' hcar' => C.hasLocalSign_of_carries hi hU hc hk hq
    (hint hU hc hk hq) hcar hs hU' hc' hk' hq' (hint hU' hc' hk' hq') hcar'

/-- **All positive charts of a capped cobordism are positive in the cap.** -/
theorem keepsPositive_of_isPositiveAlong (hi : Function.Injective i)
    (hp : C.IsPositiveAlong N i) : KeepsPositive C N i := by
  obtain ⟨U, ψ, hψ, hU, ⟨q, hq⟩, hemb, hsm, hpres, hcl⟩ := hp
  have := C.isTopologicalManifold.t2Space
  have hinj : InjOn ψ U := injOn_iff_injective.2 hemb.injective
  obtain ⟨hm, hc⟩ := hcl q hq
  rw [localClass_eq C.orientation ⟨ψ q, hm⟩] at hc
  exact keepsPositive_of_hasLocalSign hi hU hψ hinj hq
    ((hasSimplexClass_iff_carries hψ hinj hU Subset.rfl hq _).1 hc)
    (hasLocalSign_of_preservesAt (hpres q hq)
      ((hsm.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
      (eventually_of_mem (hU.mem_nhds hq) fun z hz => hsm.continuousOn.continuousAt
        (hU.mem_nhds hz)))

/-- The sign of the inverse of a chart is that of the orientation read in the chart. -/
theorem hasLocalSign_chart (o : Manifold.Orientation (𝓡 3) N.carrier) {f : Space → N.carrier}
    {q : Space} (hf : ∀ᶠ v in 𝓝 q, extChartAt (𝓡 3) (f q) (f v) = v) :
    (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (o.toFun (f q)) =
        spaceOrientation → o.HasLocalSign f q 1) ∧
      (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (o.toFun (f q)) =
        -spaceOrientation → o.HasLocalSign f q (-1)) := by
  let std : Orientation ℝ Space (Fin (finrank ℝ Space)) :=
    Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm) spaceOrientation
  have hstd : Orientation.map (Fin (finrank ℝ Space)) (LinearEquiv.refl ℝ Space)
      ((Manifold.Orientation.euclidean 3).toFun q) = std := by
    rw [Orientation.map_refl]
    rfl
  have hid : IsOrientationPreservingAt
      (fun z => (LinearEquiv.refl ℝ Space).symm (extChartAt (𝓡 3) (f q) (f z))) q :=
    (isOrientationPreservingAt_id q).congr (hf.mono fun v hv => hv.symm)
  have hre : Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) std =
      spaceOrientation := reindex_reindex_finCongr _ _
  have key : ∀ w : Orientation ℝ Space (Fin (finrank ℝ Space)),
      (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) w = spaceOrientation →
        std = w) ∧
      (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) w = -spaceOrientation →
        std = -w) := fun w => by
    constructor <;> intro hw <;> rw [← Equiv.apply_eq_iff_eq
      (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)), hre]
    · exact hw.symm
    · rw [Orientation.reindex_neg, hw]
      exact (neg_neg (spaceOrientation : Module.Ray ℝ (Space [⋀^Fin 3]→ₗ[ℝ] ℝ))).symm
  exact ⟨fun h => ⟨LinearEquiv.refl ℝ Space, Or.inl ⟨rfl, hstd.trans ((key _).1 h)⟩, hid⟩,
    fun h => ⟨LinearEquiv.refl ℝ Space, Or.inr ⟨rfl, hstd.trans ((key _).2 h)⟩, hid⟩⟩

/-- **An open part of the cap which lies in the cobordism is an oriented piece of it.** -/
theorem KeepsPositive.isOrientedPiece (hp : KeepsPositive C N i) (hi : Function.Injective i)
    (V : Opens N.carrier) {j : V → C.carrier} (hj : ∀ v, i (j v) = v) :
    IsOrientedPiece (N.orientation.restrictOpens V) C.orientation j := by
  have hC := C.isTopologicalManifold
  have := hC.t2Space
  have := regularSpace_of_manifold hC
  have := C.compactSpace
  have hie : IsEmbedding i := (i.continuous.isClosedEmbedding hi).isEmbedding
  have hjc : Continuous j := hie.isInducing.continuous_iff.2
    (continuous_subtype_val.congr fun v => (hj v).symm)
  have hji : Function.Injective j := fun v w e => Subtype.ext (by rw [← hj v, ← hj w, e])
  obtain ⟨hje, hjint⟩ := isOpenEmbedding_interior_of_injective hC (X := V)
    (fun v => ⟨chartAt Space v, mem_chart_source _ v⟩) hjc hji
  refine ⟨hje, fun x => ?_⟩
  set e := extChartAt (𝓡 3) x with he
  have hopen : IsOpen e.target := isOpen_extChartAt_target x
  have hcts : ContinuousOn (j ∘ e.symm) e.target :=
    hjc.comp_continuousOn (continuousOn_extChartAt_symm x)
  have hinj : InjOn (j ∘ e.symm) e.target := hji.comp_injOn e.symm.injOn
  refine ⟨hcts, hjint x, ?_⟩
  rw [localClass_eq C.orientation ⟨j x, hjint x⟩, Manifold.Orientation.restrictOpens_toFun]
  set q := e x
  have hq : q ∈ e.target := e.map_source (mem_extChartAt_source x)
  have hx : e.symm q = x := e.left_inv (mem_extChartAt_source x)
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hopen q hq
  let B : Set Space := Metric.ball q r
  have hBo : IsOpen B := Metric.isOpen_ball
  have hqB : q ∈ B := Metric.mem_ball_self hr
  have hemb : IsOpenEmbedding (B.domRestrict (j ∘ e.symm)) :=
    (isOpenEmbedding_interior_of_injective hC (X := B) (fun w => by
      have : Nonempty B := ⟨w⟩
      exact ⟨hBo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      (hcts.mono hB).domRestrict (hinj.mono hB).injective).1
  -- the inverse of the chart, with values in the cap
  let f : Space → N.carrier := fun v => (e.symm v : N.carrier)
  have hfi : i ∘ (j ∘ e.symm) = f := funext fun v => hj _
  have hfc : ContinuousOn f B := hfi ▸ i.continuous.comp_continuousOn (hcts.mono hB)
  have hfinj : InjOn f B := hfi ▸ hi.comp_injOn (hinj.mono hB)
  have hfq : f q = x := congrArg Subtype.val hx
  have hch : ∀ᶠ v in 𝓝 q, extChartAt (𝓡 3) (f q) (f v) = v := by
    rw [hfq]
    exact eventually_of_mem (hopen.mem_nhds hq) fun v hv => e.right_inv hv
  obtain ⟨hpos, hneg⟩ := hasLocalSign_chart N.orientation hch
  rw [hfq] at hpos hneg
  have hjx : (j ∘ e.symm) q = j x := congrArg j hx
  rcases carries_or_carries_neg (isFamilyOn_spaceClass.mono hBo (subset_univ _))
      (isFamilyOn_localClass C.orientation hC) (convex_ball q r).isPreconnected hemb
      (fun v _ => hjint _) with h | h
  · have h1 : N.orientation.HasLocalSign f q 1 := hfi ▸ hp hBo
      (hcts.mono hB) (hinj.mono hB) hqB (h q hqB)
    have hω := (reindex_eq_spaceOrientation_or (N.orientation.toFun x)).resolve_right fun h' =>
      absurd (h1.unique hBo hfc hfinj hqB (hneg h')) (by norm_num)
    have h2 := (hasSimplexClass_iff_carries hcts hinj hopen Subset.rfl hq _).2 (h q hqB)
    rw [hjx] at h2
    rwa [hω]
  · have hω := (reindex_eq_spaceOrientation_or (N.orientation.toFun x)).resolve_left fun h' => by
      -- the chart composed with a reflection would be positive and negative
      obtain ⟨R, hR, hdet⟩ := exists_reflection_three
      let L := R.toContinuousLinearEquiv
      have hL : ∀ v, L v + 0 = reflect 3 v := fun v => by rw [add_zero, ← hR]; rfl
      have hq' : reflect 3 (reflect 3 q) = q := reflect_reflect 3 q
      have hB' : IsOpen (reflect 3 ⁻¹' B) := hBo.preimage (continuous_reflect 3)
      have hqB' : reflect 3 q ∈ reflect 3 ⁻¹' B := by rwa [mem_preimage, hq']
      have hri : InjOn (reflect 3) (reflect 3 ⁻¹' B) := (reflect_injective 3).injOn
      have hcar := (h q hqB).neg
      rw [neg_neg, ← hq'] at hcar
      have h1 := hp hB'
        ((hcts.mono hB).comp (continuous_reflect 3).continuousOn fun v hv => hv)
        ((hinj.mono hB).comp hri fun v hv => hv) hqB'
        ((carries_spaceClass_reflect (reflect 3 q)).comp hcar)
      have h2 : N.orientation.HasLocalSign f (L (reflect 3 q) + 0) 1 := by
        rw [hL, hq']
        exact hpos h'
      have h3 := Manifold.Orientation.HasLocalSign.comp_linear_add (d := -1) L 0
        (Or.inr ⟨rfl, lt_of_eq_of_lt hdet (by norm_num)⟩) h2
      have h4 : (fun w => f (L w + 0)) = i ∘ ((j ∘ e.symm) ∘ reflect 3) := by
        funext w
        rw [hL, ← hfi]
        rfl
      rw [h4] at h3
      refine absurd (h1.unique hB' (i.continuous.comp_continuousOn
        ((hcts.mono hB).comp (continuous_reflect 3).continuousOn fun v hv => hv))
        (hi.comp_injOn ((hinj.mono hB).comp hri fun v hv => hv)) hqB' h3) (by norm_num)
    have h2 := ((hasSimplexClass_iff_carries hcts hinj hopen Subset.rfl hq _).2 (h q hqB)).neg
      finrank_euclideanSpace_fin (by norm_num) hopen hinj
    rw [Pi.neg_apply, neg_neg (localClass C.orientation ((j ∘ e.symm) q)), hjx] at h2
    rwa [hω]

/-- The interior of an embedded cobordism is open in the closed manifold. -/
theorem isOpen_image_interior (hi : Function.Injective i) :
    IsOpen (i '' manifoldInterior 3 C.carrier) := by
  have hC := C.isTopologicalManifold
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  rw [← range_domRestrict]
  refine (isOpenEmbedding_interior_of_injective (.of_chartedSpace_euclideanSpace) (fun x => ?_)
    (i.continuous.comp continuous_subtype_val) (hi.comp Subtype.val_injective)).1.isOpen_range
  have : Nonempty (manifoldInterior 3 C.carrier) := ⟨x⟩
  rcases hC.exists_chart (x : C.carrier) with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
  · exact ⟨((LocalDegree.isOpen_manifoldInterior hC).isOpenEmbedding_subtypeVal
      |>.toOpenPartialHomeomorph _).trans Φ, trivial, hΦ⟩
  · exact absurd ⟨Φ, hΦ, h0⟩ x.2

/-- An embedding is positive along a cobordism exactly when it keeps the positive charts. -/
theorem isPositiveAlong_iff (hi : Function.Injective i) :
    C.IsPositiveAlong N i ↔ KeepsPositive C N i := by
  refine ⟨keepsPositive_of_isPositiveAlong hi, fun h => ?_⟩
  have := C.isTopologicalManifold.t2Space
  let V : Opens N.carrier := ⟨i '' manifoldInterior 3 C.carrier, isOpen_image_interior hi⟩
  choose j hjI hj using fun v : V => v.2
  have hP := h.isOrientedPiece hi V hj
  obtain ⟨ψ, _, -, -, hψ⟩ := C.preservesBoundaryOrientation
  obtain ⟨hp, -⟩ := hψ _ (patchInterior_subset patchInterior_nonempty) patchInterior_nonempty.2.2.2
  obtain ⟨e, he, hei, -, -, heo⟩ := Manifold.exists_endChart_subset
    (-N.orientation.restrictOpens V) isOpen_univ (mem_univ (⟨_, _, hp, rfl⟩ : V))
  rw [Manifold.Orientation.neg_neg] at heo
  have hee : IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap he.contMDiff.continuous hei he.isOpenMap
  have hc : Continuous (j ∘ e) := hP.1.continuous.comp hee.continuous
  have hji : Function.Injective (j ∘ e) := hP.1.injective.comp hei
  have hij : i ∘ (j ∘ e) = Subtype.val ∘ e := funext fun q => hj (e q)
  refine ⟨univ, j ∘ e, hc.continuousOn, isOpen_univ, univ_nonempty,
    (hP.1.comp hee).comp isOpen_univ.isOpenEmbedding_subtypeVal, ?_, fun q _ => ?_, fun q _ => ?_⟩
  · rw [hij]
    exact (contMDiff_subtype_val.comp he.contMDiff).contMDiffOn
  · rw [hij]
    exact (N.orientation.restrictOpens_preserves V (e q)).comp (heo q)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (he.contMDiff.mdifferentiableAt (by simp))
  · refine ⟨hjI _, ?_⟩
    rw [localClass_eq C.orientation ⟨(j ∘ e) q, hjI _⟩]
    exact (hasSimplexClass_iff_carries hc.continuousOn hji.injOn isOpen_univ Subset.rfl
      (mem_univ q) _).2 (hP.carries_comp isOpen_univ (mem_univ q) hee.continuous.continuousOn
        hei.injOn (he.contMDiff.mdifferentiableAt (by simp)) (heo q))

/-- An open part `V` of the cap which lies in the cobordism, as an interior piece of it. -/
def capPiece (hi : Function.Injective i) (hp : KeepsPositive C N i) (V : Opens N.carrier)
    {j : V → C.carrier} (hj : ∀ v, i (j v) = v) : C.InteriorPiece where
  space :=
    haveI := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
    { carrier := V, orientation := N.orientation.restrictOpens V }
  map := j
  isOrientedPiece := hp.isOrientedPiece hi V hj

end FurtherTheorems.FiniteTypeHomologySphere

end
