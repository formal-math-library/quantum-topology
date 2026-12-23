/-
Orbifolds of links are given by local equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Cone
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold

/-!
# Local equations of the orbifold of a link

Near each point of a link the orbifold is a branched double cover.  The functions which have square
roots there are local equations of the link.

## Main result

* `FurtherProofs.WebHomology.IsBifold.exists_coneStructure`: **local equations** of the link.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb GaugeAnalysis.WebAtlas

/-- The transverse coordinate is a square root for the squaring map. -/
private theorem isRootAt_sq (v : Space) :
    IsRootAt (𝓡 3) (𝓡 3) GaugeAnalysis.WebAtlas.sq (fun u : Space => (split u).2)
      (fun u => (split u).2) v where
  eventually_contMDiffAt_proj := .of_forall fun _ => contDiff_sq.contMDiff.contMDiffAt
  eventually_contMDiffAt := .of_forall fun _ =>
    (contDiff_snd.comp split.contDiff).contMDiff.contMDiffAt
  eventually_sq := .of_forall fun u => by simp [GaugeAnalysis.WebAtlas.sq]
  eq_zero t ht ht' := by
    have hs := (split : Space →L[ℝ] ℝ × ℂ).hasFDerivAt (x := v)
    have h : HasFDerivAt GaugeAnalysis.WebAtlas.sq _ v :=
      (split.symm : ℝ × ℂ →L[ℝ] Space).hasFDerivAt.comp v (hs.fst.prodMk (hs.snd.pow 2))
    have h1 := (congrArg (· t) h.hasMFDerivAt.mfderiv).symm.trans ht
    have h2 := (congrArg (· t) hs.snd.hasMFDerivAt.mfderiv).symm.trans ht'
    have h3 := (EmbeddingLike.map_eq_zero_iff (f := split.symm)).1 h1
    have h4 : (split t).1 = 0 := congrArg Prod.fst h3
    exact split.injective ((Prod.ext h4 h2 : split t = 0).trans (map_zero split).symm)

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [OrbifoldSpace (𝓡 3) N] {K : Set N}

/-- Square roots for the projection are carried along local diffeomorphisms over the identity. -/
private theorem isRootAt_comp {w : N → ℂ} {r : Cover (𝓡 3) N → ℂ} {y : Cover (𝓡 3) N}
    {e : OpenPartialHomeomorph (Cover (𝓡 3) N) (Cover (𝓡 3) N)}
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source) (he' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hy : y ∈ e.source) (hp : ∀ u ∈ e.source, proj (e u) = proj u)
    (hr : IsRootAt (𝓡 3) (𝓡 3) proj w r (e y)) : IsRootAt (𝓡 3) (𝓡 3) proj w (r ∘ e) y :=
  (hr.comp ⟨{ toPartialEquiv := e.toPartialEquiv
              open_source := e.open_source
              open_target := e.open_target
              contMDiffOn_toFun := he
              contMDiffOn_invFun := he' }, hy, fun _ _ => rfl⟩).congr
    (eventually_of_mem (e.open_source.mem_nhds hy) fun u hu => (hp u hu).symm)

/-- Square roots for the projection are carried to the points over the same point. -/
private theorem exists_isRootAt_of_proj_eq {w : N → ℂ} {r : Cover (𝓡 3) N → ℂ}
    {y z : Cover (𝓡 3) N} (h : proj y = proj z) (hr : IsRootAt (𝓡 3) (𝓡 3) proj w r y) :
    ∃ r, IsRootAt (𝓡 3) (𝓡 3) proj w r z := by
  rw [← move_base y] at hr
  have h1 := isRootAt_comp (contMDiffOn_move _) (contMDiffOn_move_symm _) (lift_mem_source y)
    (fun u hu => proj_move _ hu) hr
  have hz := lift_mem_source z
  have h2 : (move (base z)).symm z = lift (proj y) :=
    (congrArg (move (base z)).symm (move_base z).symm).trans
      (((move (base z)).left_inv hz).trans (congrArg lift h.symm))
  rw [← h2] at h1
  have h3 := (move (base z)).map_source hz
  rw [move_base] at h3
  exact ⟨_, isRootAt_comp (contMDiffOn_move_symm _) (contMDiffOn_move _) h3 (fun u hu => by
    rw [← proj_move _ ((move (base z)).map_target hu), (move (base z)).right_inv hu]) h1⟩

/-- Near a point of the link, the orbifold is given by a local equation. -/
private theorem exists_equation (h : IsBifold K ∅) {x : N} (hx : x ∈ K) :
    ∃ (U : Set N) (w : N → ℂ), IsOpen U ∧ x ∈ U ∧ w x = 0 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ w U ∧
      (∀ z ∈ U, Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) w z)) ∧
      ∀ y : Cover (𝓡 3) N, proj y ∈ U → ∃ r, IsRootAt (𝓡 3) (𝓡 3) proj w r y := by
  have hx' : proj (lift x : Cover (𝓡 3) N) ∈ K \ ∅ := by rwa [proj_lift, sdiff_empty]
  obtain ⟨f, b, hf0, ⟨Ψ, hΨ0, hΨ⟩, ⟨Φ, hΦ0, hΦ⟩, hfb⟩ := h.exists_edge hx'
  have hs0 : GaugeAnalysis.WebAtlas.sq 0 = 0 := by simp [GaugeAnalysis.WebAtlas.sq]
  have hb0 : Φ 0 = x := by rw [← hΦ hΦ0, ← hs0, ← hfb.self_of_nhds, hf0, proj_lift]
  have hΨx : Ψ 0 = lift x := (hΨ hΨ0).symm.trans hf0
  have hΦt : x ∈ Φ.target := hb0 ▸ Φ.map_source hΦ0
  have hΨt : lift x ∈ Ψ.target := hΨx ▸ Ψ.map_source hΨ0
  have hΨc {u} (hu : u ∈ Ψ.target) : ContinuousAt Ψ.symm u :=
    (Ψ.symm.isLocalDiffeomorphAt _ _ _ hu).contMDiffAt.continuousAt
  have hΨs : Ψ.symm (lift x) = 0 := by rw [← hΨx]; exact Ψ.left_inv hΨ0
  set w : N → ℂ := fun z => (split (Φ.symm z)).2 with hw
  have h1 : ∀ᶠ v in 𝓝 (0 : Space), IsRootAt (𝓡 3) (𝓡 3) (b ∘ GaugeAnalysis.WebAtlas.sq) w
      (fun u => (split u).2) v := by
    have h3 : IsOpen (GaugeAnalysis.WebAtlas.sq ⁻¹' Φ.source) :=
      Φ.open_source.preimage contDiff_sq.continuous
    have h4 : GaugeAnalysis.WebAtlas.sq 0 ∈ Φ.source := hs0.symm ▸ hΦ0
    filter_upwards [h3.mem_nhds h4] with v hv
    refine IsRootAt.postcomp (f := w) { isRootAt_sq v with eventually_sq := ?_ } ⟨Φ, hv, hΦ⟩
    filter_upwards [h3.mem_nhds hv] with u hu
    have h5 : Φ.symm (b (GaugeAnalysis.WebAtlas.sq u)) = GaugeAnalysis.WebAtlas.sq u :=
      (congrArg Φ.symm (hΦ hu)).trans (Φ.left_inv hu)
    simp only [hw, Function.comp_apply, h5]
    simp [GaugeAnalysis.WebAtlas.sq]
  have h2 : ∀ᶠ u in 𝓝 (lift x : Cover (𝓡 3) N), IsRootAt (𝓡 3) (𝓡 3) proj w
      (fun u => (split (Ψ.symm u)).2) u := by
    have h3 := hΨc hΨt
    rw [ContinuousAt, hΨs] at h3
    filter_upwards [Ψ.open_target.mem_nhds hΨt, h3.eventually h1, h3.eventually hfb.eventually_nhds]
      with u hu h4 h5
    refine (h4.comp (Ψ.symm.isLocalDiffeomorphAt _ _ _ hu)).congr ?_
    filter_upwards [Ψ.open_target.mem_nhds hu, (hΨc hu).eventually h5] with u' hu' h6
    refine Eq.trans (congrArg proj ?_) h6
    exact ((hΨ (Ψ.map_target hu')).trans (Ψ.right_inv hu')).symm
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 h2
  refine ⟨Φ.target ∩ proj '' O, w, Φ.open_target.inter (isOpenMap_proj O hOo), ⟨hΦt, _, hxO,
    proj_lift x⟩, ?_, ?_, fun z hz => ?_, fun y hy => ?_⟩
  · have h3 : Φ.symm x = 0 := by rw [← hb0]; exact Φ.left_inv hΦ0
    exact (congrArg (fun v => (split v).2) h3).trans (by simp)
  · exact (contDiff_snd.comp split.contDiff).contMDiff.comp_contMDiffOn
      (Φ.symm.contMDiffOn.mono inter_subset_left)
  · have h3 := Φ.symm.isLocalDiffeomorphAt _ _ _ hz.1
    have h4 : HasFDerivAt (fun v : Space => (split v).2) _ (Φ.symm z) :=
      (split : Space →L[ℝ] ℝ × ℂ).hasFDerivAt.snd
    have h5 := (h4.hasMFDerivAt.comp z (h3.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    intro c
    obtain ⟨v, hv⟩ := (h3.mfderivToContinuousLinearEquiv (by simp)).surjective (split.symm (0, c))
    exact ⟨v, (congrArg (· v) h5).trans ((congrArg (fun t : Space => (split t).2) hv).trans
      (congrArg Prod.snd (split.apply_symm_apply (0, c))))⟩
  · obtain ⟨-, u, hu, huy⟩ := hy
    exact exists_isRootAt_of_proj_eq huy (hO u hu)

variable [IsManifold (𝓡 3) ∞ N]

/-- The orbifold is a covering off the link. -/
private theorem exists_injOn_iff (h : IsBifold K ∅) (y : Cover (𝓡 3) N) :
    (∃ V ∈ 𝓝 y, InjOn proj V) ↔ proj y ∉ K := by
  refine ⟨fun h1 hy => ?_, fun hy => ?_⟩
  · obtain ⟨U, w, hU, hyU, h0, hw, hs, hr⟩ := exists_equation h hy
    obtain ⟨r, hr⟩ := hr y hyU
    refine (hr.exists_injOn_iff rfl ?_ fun _ => hs _ hyU).1 h1 h0
    filter_upwards [hU.mem_nhds hyU] with z hz using hw.contMDiffAt (hU.mem_nhds hz)
  · obtain ⟨Φ, hΦy, hΦ⟩ := h.isLocalDiffeomorphAt hy
    exact ⟨Φ.source, Φ.open_source.mem_nhds hΦy, Φ.toPartialEquiv.injOn.congr hΦ.symm⟩

/-- **Local equations of the orbifold of a link.** -/
theorem IsBifold.exists_coneStructure (h : IsBifold K ∅) :
    ∃ C : ConeStructure (𝓡 3) N, C.zeros = K ∧ ∀ y : Cover (𝓡 3) N, C.IsCoverAt (𝓡 3) proj y := by
  choose! U w hU hxU h0 hw hs hr using fun x (hx : x ∈ K) => exists_equation h hx
  have hw' {x z : N} (hx : x ∈ K) (hz : z ∈ U x) :
      ∀ᶠ z in 𝓝 z, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (w x) z := by
    filter_upwards [(hU x hx).mem_nhds hz] with z hz
    exact (hw x hx).contMDiffAt ((hU x hx).mem_nhds hz)
  have hK : IsClosed K := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    obtain ⟨V, hV, hi⟩ := (exists_injOn_iff h (lift z)).2 (by rwa [proj_lift])
    have h1 := (isOpenMap_proj _ isOpen_interior).mem_nhds
      (mem_image_of_mem proj (mem_interior_iff_mem_nhds.2 hV))
    rw [proj_lift] at h1
    refine mem_of_superset h1 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (exists_injOn_iff h y).1 ⟨V, mem_interior_iff_mem_nhds.1 hy, hi⟩
  have hsys : Manifold.IsEquationSystem (𝓡 3) K (fun x : K => U x) fun x => w x := by
    refine ⟨fun x => hU x x.2, fun x => hw x x.2, fun {x z} hz => ?_,
      fun {x z} hz _ => hs x x.2 z hz, fun {x x' z} hz hz' => ?_⟩
    · obtain ⟨r, hr⟩ := hr x x.2 (lift z) (by rwa [proj_lift])
      have h1 := hr.exists_injOn_iff rfl (by rw [proj_lift]; exact hw' x.2 hz)
        fun _ => by rw [proj_lift]; exact hs x x.2 z hz
      rw [exists_injOn_iff h, proj_lift] at h1
      exact not_iff_not.1 h1.symm
    · obtain ⟨r, hr'⟩ := hr x x.2 (lift z) (by rwa [proj_lift])
      obtain ⟨r', hr''⟩ := hr x' x'.2 (lift z) (by rwa [proj_lift])
      have h1 := hr''.isConformalAt hr' rfl (by rw [proj_lift]; exact hw' x'.2 hz')
        (fun _ => by rw [proj_lift]; exact hs x' x'.2 z hz') (by rw [proj_lift]; exact hw' x.2 hz)
        fun _ => by rw [proj_lift]; exact hs x x.2 z hz
      rwa [proj_lift] at h1
  refine ⟨hsys.coneStructure hK fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU x hx⟩, rfl, fun y => ?_⟩
  by_cases hy : proj y ∈ K
  · obtain ⟨r, hr⟩ := hr _ hy y (hxU _ hy)
    exact ⟨some ⟨_, hy⟩, r, hxU _ hy, hr⟩
  · obtain ⟨r, hr⟩ := exists_isRootAt_of_ne_zero (f := 1) (h.isLocalDiffeomorphAt hy)
      (.of_forall fun _ => contMDiffAt_const) one_ne_zero
    exact ⟨none, r, hy, hr⟩

end FurtherProofs.WebHomology
