/-
The smooth collar of the boundary of a compact surface.
-/
import Canon.Bridge.Proofs.Spin.FillingCopy
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.BoundaryGerm
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.BoundaryInverse

/-!
# The smooth collar of the boundary of a compact surface

A compact smooth surface `F` with boundary, modelled on the half-plane, has a collar: with the
restricted charts (`Manifold.BoundaryChart.boundaryChartedSpace`) its boundary `∂F` is a closed
smooth curve, and there is an injective local diffeomorphism `c : [0, ∞) × ∂F → F` with
`c (0, b) = b`, which sends the points with `t > 0` to interior points and whose velocity at time
`0` points strictly inwards.

The collar is cut out of a germ of collar (`Manifold.exists_contMDiff_bijective_mfderiv_boundary`,
an inward push with positive normal speed restricted to the boundary): by the inverse function
theorem at boundary points (`Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv`)
the germ is a local diffeomorphism along the bottom `{0} × ∂F`; it is injective on the bottom,
hence on a neighbourhood of the bottom, since the bottom is compact; a tube `[0, ε) × ∂F` lies
in that neighbourhood, and `[0, ∞)` is squeezed into `[0, ε)`.

## Main results

* `Manifold.isLocalDiffeomorph_halfLineMap_of_deriv_pos`: a smooth function with positive
  derivative that fixes `0` induces a local diffeomorphism of the half line.
* `Manifold.exists_collar_of_germ`: the collar from a germ of collar.
* `Manifold.exists_collar_boundary`: the collar of the boundary of a compact surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

/-- Every neighbourhood of the end point of the half line contains an initial segment. -/
theorem exists_halfLineCoord_lt_subset {u : Set (EuclideanHalfSpace 1)} (hu : IsOpen u)
    (h0 : halfLineMk 0 ∈ u) :
    ∃ ε > 0, ∀ t : EuclideanHalfSpace 1, halfLineCoord t < ε → t ∈ u := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hu.preimage continuous_halfLineMk) 0 h0
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hmem : halfLineCoord t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg t)]
    exact ht
  have h := hball hmem
  rwa [mem_preimage, halfLineMk_coord] at h

/-- For a smooth function `κ` with positive derivative and `κ 0 = 0`, the self-map
`t ↦ κ t` of the half line `[0, ∞)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_halfLineMap_of_deriv_pos {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hd : ∀ t, 0 < deriv κ t) (h0 : κ 0 = 0) :
    IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineMap κ) := by
  have hmono : StrictMono κ := strictMono_of_deriv_pos hd
  have hnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => h0 ▸ hmono.monotone ht
  have hcoord : ∀ p : EuclideanHalfSpace 1,
      halfLineCoord (halfLineMap κ p) = κ (halfLineCoord p) := fun p =>
    halfLineCoord_map (hnn _ (halfLineCoord_nonneg p))
  -- on the points with coordinate in the range of `κ`, the inverse function is nonnegative
  have hinv : ∀ p : EuclideanHalfSpace 1, halfLineCoord p ∈ range κ →
      0 ≤ Function.invFun κ (halfLineCoord p) := by
    rintro p ⟨t, ht⟩
    rw [← ht, MonotoneInterpolation.invFun_apply hd]
    by_contra hcon
    have h1 : κ t < κ 0 := hmono (not_le.1 hcon)
    rw [ht, h0] at h1
    exact absurd (halfLineCoord_nonneg p) (not_le.2 h1)
  let Φ : PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) ∞ :=
    { toFun := halfLineMap κ
      invFun := halfLineMap (Function.invFun κ)
      source := univ
      target := {p | halfLineCoord p ∈ range κ}
      map_source' := fun p _ => ⟨halfLineCoord p, (hcoord p).symm⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => by
        refine halfLine_ext ?_
        have h1 : 0 ≤ Function.invFun κ (halfLineCoord (halfLineMap κ p)) := by
          rw [hcoord, MonotoneInterpolation.invFun_apply hd]
          exact halfLineCoord_nonneg p
        rw [halfLineCoord_map h1, hcoord, MonotoneInterpolation.invFun_apply hd]
      right_inv' := fun p hp => by
        refine halfLine_ext ?_
        rw [hcoord, halfLineCoord_map (hinv p hp), MonotoneInterpolation.apply_invFun hp]
      open_source := isOpen_univ
      open_target := (MonotoneInterpolation.isOpen_range_of_deriv_pos hκ hd).preimage
        continuous_halfLineCoord
      contMDiffOn_toFun := (contMDiff_halfLineMap hκ hnn).contMDiffOn
      contMDiffOn_invFun := by
        rw [contMDiffOn_iff_halfLineCoord_comp]
        have h1 : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ) ∞
            (fun p : EuclideanHalfSpace 1 => Function.invFun κ (halfLineCoord p))
            {p | halfLineCoord p ∈ range κ} :=
          (MonotoneInterpolation.contDiffOn_invFun hκ hd).contMDiffOn.comp
            contMDiff_halfLineCoord.contMDiffOn fun p hp => hp
        exact h1.congr fun p hp => halfLineCoord_map (hinv p hp) }
  exact fun p => ⟨Φ, mem_univ p, fun _ _ => rfl⟩

section Collar

open BoundaryChart BoundaryStatement

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The boundary of a surface is a curve, with the restricted charts. -/
noncomputable local instance boundaryCurve :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
  boundaryChartedSpace 2 F

/-- The boundary of a smooth surface is a smooth curve. -/
local instance isManifold_boundaryCurve : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) :=
  isManifold_boundary 2 F

/-- The boundary of a compact surface is compact. -/
theorem compactSpace_boundary [CompactSpace F] : CompactSpace ((𝓡∂ 2).boundary F) :=
  isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := F) (n := ∞) (by simp)).isCompact

/-- **Collar from a germ of collar.**  Let `c₀ : [0, ∞) × ∂F → F` be smooth, the inclusion on
the bottom `{0} × ∂F`, with bijective differential along the bottom, for a compact surface `F`.
Then the boundary has a collar: an injective local diffeomorphism `c : [0, ∞) × ∂F → F` which is
the inclusion on the bottom and coincides with `c₀` near the bottom; for `t > 0` the point
`c (t, b)` is `c₀ (t', b)` for some `t' > 0`. -/
theorem exists_collar_of_germ [T2Space F] [CompactSpace F]
    {c₀ : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F}
    (hc₀s : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₀) (hc₀0 : ∀ b, c₀ (halfLineMk 0, b) = b)
    (hbij : ∀ b, Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c₀ (halfLineMk 0, b))) :
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
      (∀ b, c (halfLineMk 0, b) = b) ∧
      (∀ b, c =ᶠ[𝓝 ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F)] c₀) ∧
      ∀ t b, 0 < halfLineCoord t → ∃ t', 0 < halfLineCoord t' ∧ c (t, b) = c₀ (t', b) := by
  have : CompactSpace ((𝓡∂ 2).boundary F) := compactSpace_boundary
  have hloc : ∀ b, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₀ (halfLineMk 0, b) :=
    fun b => isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv hc₀s b (hbij b)
      (Eventually.of_forall fun b' => by rw [hc₀0]; exact b'.2)
  -- the bottom, and a neighbourhood of it on which `c₀` is an injective local diffeomorphism
  set S : Set (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F) := {halfLineMk 0} ×ˢ univ with hS
  have hScpt : IsCompact S := isCompact_singleton.prod isCompact_univ
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinjS : InjOn c₀ S := by
    intro p hp q hq h
    rw [hSeq p hp, hSeq q hq, hc₀0, hc₀0] at h
    rw [hSeq p hp, hSeq q hq, Subtype.ext h]
  obtain ⟨T, hT, hinjT⟩ := hinjS.exists_mem_nhdsSet hScpt
    (fun p _ => hc₀s.continuous.continuousAt)
    (fun p hp => by rw [hSeq p hp]; exact (hloc p.2).exists_injOn)
  set O : Set (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F) :=
    {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₀ p} with hO
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun p hp => by
    obtain ⟨Φ, hx, hΦ⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hSO : S ⊆ O ∩ interior T := fun p hp =>
    ⟨by rw [hSeq p hp]; exact hloc p.2, subset_interior_iff_mem_nhdsSet.2 hT hp⟩
  obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hOo.inter isOpen_interior) hSO
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  -- squeeze `[0, ∞)` into `[0, ε)`
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκmono.monotone ht
  set sq : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F :=
    Prod.map (halfLineMap κ) id with hsq
  have hcoord : ∀ t : EuclideanHalfSpace 1, halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) :=
    fun t => halfLineCoord_map (hκnn _ (halfLineCoord_nonneg t))
  have hsqmem : ∀ p, sq p ∈ O ∩ interior T := fun p =>
    huv ⟨hεu _ (by
      change halfLineCoord (halfLineMap κ p.1) < ε
      rw [hcoord]
      exact hκlt _), hSv (mem_univ _)⟩
  have hsq0 : ∀ b, sq (halfLineMk 0, b) = (halfLineMk 0, b) := fun b =>
    prodMap_halfLineMap_of_eq (by
      change κ (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
      rw [halfLineCoord_mk_of_nonneg le_rfl, hκ0])
  refine ⟨c₀ ∘ sq, fun p => ?_, fun p q h => ?_, fun b => ?_, fun b => ?_, fun t b ht => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
        (Diffeomorph.refl (𝓡 1) ((𝓡∂ 2).boundary F) ∞).isLocalDiffeomorph) p) (hsqmem p).1
  · exact injective_prodMap_halfLineMap hκmono hκ0
      (hinjT (interior_subset (hsqmem p).2) (interior_subset (hsqmem q).2) h)
  · rw [Function.comp_apply, hsq0, hc₀0]
  · have hopen : IsOpen {p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F |
        halfLineCoord p.1 < ε / 4} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    have hmem : ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F) ∈
        {p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F | halfLineCoord p.1 < ε / 4} := by
      change halfLineCoord (halfLineMk 0) < ε / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      positivity
    filter_upwards [hopen.mem_nhds hmem] with p hp
    rw [Function.comp_apply, hsq, prodMap_halfLineMap_of_eq (hκid _ (le_of_lt hp))]
  · refine ⟨halfLineMap κ t, ?_, rfl⟩
    rw [hcoord, ← hκ0]
    exact hκmono ht

end Collar

/-- **The collar of the boundary of a compact surface.**  The boundary `∂F` of a compact smooth
surface `F`, with the restricted charts, has a collar: an injective local diffeomorphism
`c : [0, ∞) × ∂F → F` which is the inclusion on the bottom `{0} × ∂F`, sends the points with
`t > 0` to interior points of `F`, and whose velocity at time `0` points strictly inwards: its
first coordinate in the preferred chart at `b` is positive. -/
theorem exists_collar_boundary {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
      BoundaryChart.boundaryChartedSpace 2 F
    haveI : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := BoundaryChart.isManifold_boundary 2 F
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
      (∀ b, c (halfLineMk 0, b) = b) ∧
      (∀ t b, 0 < halfLineCoord t → (𝓡∂ 2).IsInteriorPoint (c (t, b))) ∧
      ∀ b, 0 < EuclideanSpace.proj (0 : Fin 2) (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
        (halfLineMk 0, b) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin 1)))) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
    BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := BoundaryChart.isManifold_boundary 2 F
  obtain ⟨c₀, hc₀s, hc₀0, hc₀int, hbij, hc₀v⟩ :
      ∃ c₀ : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F → F,
        ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₀ ∧ (∀ b, c₀ (halfLineMk 0, b) = b) ∧
        (∀ t b, 0 < halfLineCoord t → (𝓡∂ 2).IsInteriorPoint (c₀ (t, b))) ∧
        (∀ b, Function.Bijective
          (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c₀ (halfLineMk 0, b))) ∧
        ∀ b, 0 < EuclideanSpace.proj (0 : Fin 2) (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c₀
          (halfLineMk 0, b) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin 1)))) :=
    exists_contMDiff_bijective_mfderiv_boundary (n := 2) (M := F)
      (BoundaryChart.boundaryChartedSpace 2 F)
      (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 F)
  obtain ⟨c, hc, hinj, h0, hev, hint⟩ := exists_collar_of_germ hc₀s hc₀0 hbij
  refine ⟨c, hc, hinj, h0, fun t b ht => ?_, fun b => ?_⟩
  · obtain ⟨t', ht', hct⟩ := hint t b ht
    rw [hct]
    exact hc₀int t' b ht'
  · rw [(hev b).mfderiv_eq]
    exact hc₀v b

end FurtherProofs.RationalSurgery.Manifold
