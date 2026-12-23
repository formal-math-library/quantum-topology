/-
Conical bifold atlases of webs are orbifolds of the web.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Stabiliser
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves
import Canon.Lemmas.FurtherProofs.TightWeb.TripodLine
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold
import Canon.Lemmas.FurtherProofs.WebHomology.NormalChart

/-!
# Conical bifold atlases

A bifold atlas which is in normal coordinates at every singular point gives an orbifold of the web.

## Main result

* `FurtherProofs.WebHomology.isBifold_official`
-/

open scoped Manifold ContDiff
open Set Filter Topology
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.Official Orbifold.OrbifoldSpace TightWeb

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] {K V : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M K}

instance (A : BifoldAtlas 3 (𝓡 3) M K) : ChartedSpace Space (Bifold A) :=
  inferInstanceAs (ChartedSpace Space M)

/-- The local group of a singular point changes the signs of two or three axes. -/
theorem card_eq_two_or_eq_univ {J : Finset (Fin 3)} {x : Coord 3} (h : ¬ IsFree J x) :
    J.card = 2 ∨ J = Finset.univ := by
  rw [GaugeAnalysis.WebAtlas.isFree_iff] at h
  push Not at h
  obtain ⟨a, ha, b, hb, -, -, hab⟩ := h
  have h1 := Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩
  have h2 := card_finset_fin_le J
  rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  lia

section Chart

variable [IsManifold (𝓡 3) ∞ M]

/-- A conical chart is normal across two or three axes. -/
private theorem exists_isNormalChart {p : M} (hp : p ∈ K) (h : A.IsConicalAt p) :
    ∃ (i : A.Index) (J : Finset (Fin 3)) (φ q : Coord 3 → Coord 3) (ψ : Coord 3 → M),
      φ 0 ∈ A.domain i ∧ A.chart i (φ 0) = p ∧ IsNormalChart K J φ q ψ ∧
        (J.card = 2 ∨ J = Finset.univ) ∧ ∀ᶠ v in 𝓝 0, A.chart i (φ v) = ψ (q v) := by
  obtain ⟨i, φ, ψ, q, h0, hp0, hφ, hψ, hq, e⟩ := h
  set J : Finset (Fin 3) := {k ∈ A.axes i | φ 0 k = 0}
  have hφc := hφ.contMDiffAt.continuousAt
  have hd := hφc.eventually ((A.isOpen_domain i).mem_nhds h0)
  have hf : ∀ᶠ v in 𝓝 0, IsFree (A.axes i) (φ v) ↔ IsFree J (φ v) :=
    hφc.eventually (ConicalBifolds.eventually_isFree_iff (A.axes i) (φ 0))
  have hK : ∀ᶠ v in 𝓝 0, ψ (q v) ∈ K ↔ ¬ IsFree J (φ v) := by
    filter_upwards [e, hd, hf] with v hv hd hf
    rw [← hv, A.chart_mem_iff i _ hd, hf]
  refine ⟨i, J, φ, q, ψ, h0, hp0, ⟨hq, hφ, hψ, fun k hk => (Finset.mem_filter.1 hk).2, ?_, hK, ?_⟩,
    ?_, e⟩
  · obtain ⟨W, hW, hi⟩ := hψ.exists_injOn
    obtain ⟨U, hU, hs⟩ := ConicalBifolds.exists_forall_signAct_iff (A.axes i) (φ 0)
    refine ⟨_, inter_mem (inter_mem e (hφc hU)) (inter_mem hd
      (ConicalBifolds.tendsto_square hq hW)), fun v hv v' hv' => ?_⟩
    rw [← hi.eq_iff hv.2.2 hv'.2.2, ← hv.1.1, ← hv'.1.1, A.chart_eq_iff i _ hv.2.1 _ hv'.2.1]
    exact hs _ hv.1.2 _ hv'.1.2
  · obtain ⟨Φ, hΦ0, hΦ⟩ := id hφ
    filter_upwards [hf, hd, Φ.open_source.mem_nhds hΦ0, e.eventually_nhds] with v hf hd hΦv e hv
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      ⟨Φ, hΦv, hΦ⟩ (BifoldAtlas.isLocalDiffeomorphAt_chart ⟨hd, hf.2 hv⟩)) e
  · exact card_eq_two_or_eq_univ (hK.self_of_nhds.1 (by rwa [← e.self_of_nhds, hp0]))

end Chart

section Over

variable [LindelofSpace M] [T2Space M]

/-- A chart lifts to the manifold over the bifold. -/
theorem exists_lift_over {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) {y : Over A}
    (h : A.chart i x = (proj y : Bifold A)) : ∃ F : Coord 3 → Over A, F x = y ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) (𝓡 3) ∞ F x ∧
        ∀ᶠ v in 𝓝 x, (proj (F v) : Bifold A) = A.chart i v := by
  obtain ⟨ψ, hψx, hψ, ho⟩ := BifoldAtlas.exists_isLocalDiffeomorphAt hx y.coord_mem
    (h.trans (chart_coord y).symm)
  have hy : ψ x ∈ A.domain y.index := hψx.symm ▸ y.coord_mem
  refine ⟨Over.mk y.index ∘ ψ, ?_, hψ.comp (hg := ⟨Over.diffeomorph A y.index, hy,
    fun _ _ => rfl⟩), ?_⟩
  · rw [Function.comp_apply, hψx, Over.mk_coord]
  · filter_upwards [ho, hψ.contMDiffAt.continuousAt.eventually_mem
      ((A.isOpen_domain _).mem_nhds hy)] with v h1 h2 using (proj_mk h2).trans h1

variable [IsManifold (𝓡 3) ∞ M]

/-- The projection from the manifold over the bifold is a local diffeomorphism off the web. -/
theorem isLocalDiffeomorphAt_chart_coord {y : Over A}
    (hy : A.chart y.index y.coord ∉ K) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : Over A => A.chart z.index z.coord) y := by
  have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (ψ := fun z : Over A => A.chart z.index z.coord)
    ⟨Over.diffeomorph A y.index, y.coord_mem, fun _ _ => rfl⟩
    (BifoldAtlas.isLocalDiffeomorphAt_chart
      ⟨y.coord_mem, not_not.1 (mt (A.chart_mem_iff y.index y.coord y.coord_mem).2 hy)⟩)
    (eventually_of_mem ((A.isOpen_domain y.index).mem_nhds y.coord_mem) fun v hv => proj_mk hv)
  exact y.mk_coord ▸ h1

/-- The manifold over the bifold in normal coordinates at a singular point. -/
private theorem exists_isNormalChart_over {y : Over A} (hy : A.chart y.index y.coord ∈ K)
    (h : A.IsConicalAt (A.chart y.index y.coord)) :
    ∃ (J : Finset (Fin 3)) (φ q : Coord 3 → Coord 3) (ψ : Coord 3 → M) (g : Coord 3 → Over A),
      g 0 = y ∧ IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) (𝓡 3) ∞ g 0 ∧ ψ 0 = A.chart y.index y.coord ∧
        IsNormalChart K J φ q ψ ∧ (J.card = 2 ∨ J = Finset.univ) ∧
          ∀ᶠ v in 𝓝 0, (proj (g v) : Bifold A) = ψ (q v) := by
  obtain ⟨i, J, φ, q, ψ, h0, hp, hN, hJ, e⟩ := exists_isNormalChart hy h
  obtain ⟨F, hF0, hF, hF'⟩ := exists_lift_over h0 (y := y) hp
  have hq0 : q 0 = 0 := ConicalBifolds.square_zero hN.isSquareAcross
  refine ⟨J, φ, q, ψ, F ∘ φ, hF0, hN.source.comp (hg := hF), ?_, hN, hJ, ?_⟩
  · rw [← hp, e.self_of_nhds, hq0]
  · filter_upwards [e, hN.source.contMDiffAt.continuousAt.eventually hF'] with v h1 h2
    exact h2.trans h1

end Over

/-- **A conical bifold atlas** gives an orbifold of the web. -/
theorem isBifold_official [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] (hK : IsWeb K V)
    (A : BifoldAtlas 3 (𝓡 3) M K) (hA : ∀ p ∈ K, A.IsConicalAt p) :
    IsBifold (N := Bifold A) K V where
  mem_regular_iff (y : Over A) := Official.mem_regular_iff.trans
    (not_not.symm.trans (not_iff_not.2 (A.chart_mem_iff y.index y.coord y.coord_mem)).symm)
  isLocalDiffeomorphAt hy := isLocalDiffeomorphAt_chart_coord (A := A) hy
  exists_edge {y} hy := by
    obtain ⟨J, φ, q, ψ, g, hg0, hg, hψ0, h, hJ | rfl, e⟩ :=
      exists_isNormalChart_over (A := A) hy.1 (hA _ hy.1)
    · obtain ⟨f, b, hf0, -, hf, hb, hb', -⟩ := h.exists_edge hJ
      refine ⟨g ∘ f, b, (congrArg g hf0).trans hg0, hf.comp (hg := hf0.symm ▸ hg), hb, ?_⟩
      have h1 := hf.contMDiffAt.continuousAt.tendsto
      rw [hf0] at h1
      filter_upwards [hb', h1.eventually e] with v h2 h3
      exact h3.trans h2
    -- a vertex of the atlas is not on an edge
    · obtain ⟨f, e, -, -, h0, he0, he, -, h1⟩ := h.exists_vertex
      obtain ⟨c, b, -, -, hb, hb0, -⟩ := exists_isConeChart (V := {e 0}) h0 he h1
        (.of_forall fun y => .rfl)
      obtain ⟨φ', h2, -, -, -, h3⟩ := hK.exists_lineChart _ hy
      have h4 : b 0 ∈ φ'.source := (hb0.trans (he0.trans hψ0)).symm ▸ h2
      exact (hb.not_eventually_line h4 (eventually_of_mem (φ'.open_source.mem_nhds h4)
        fun y hy => (h3 y hy).1)).elim
  exists_vertex {y} hy := by
    obtain ⟨b₁, hb₁, h0⟩ := hK.exists_coneChart _ hy
    have hyK : A.chart (Over.index y) (Over.coord y) ∈ K := by
      have h1 : (0 : Space) ∈ tripod := mem_tripod_iff_exists.2 ⟨0, 0, le_rfl, (zero_smul ℝ _).symm⟩
      rw [← hb₁.preimage_web] at h1
      exact (congrArg (· ∈ K) h0).mp h1
    obtain ⟨J, φ, q, ψ, g, hg0, hg, hψ0, h, hJ | rfl, e⟩ :=
      exists_isNormalChart_over (A := A) hyK (hA _ hyK)
    -- an edge of the atlas has no vertex
    · obtain ⟨f, b, -, hb0, -, ⟨Φ, h1, hΦ⟩, -, h2⟩ := h.exists_edge hJ
      have h3 : b₁ 0 = Φ 0 := h0.trans (hψ0.symm.trans (hb0.symm.trans (hΦ h1)))
      have h4 : b₁ 0 ∈ Φ.target := h3 ▸ Φ.map_source h1
      have h5 := (Φ.symm.toOpenPartialHomeomorph.continuousAt h4).tendsto
      rw [show Φ.symm.toOpenPartialHomeomorph (b₁ 0) = 0 from
        (congrArg Φ.symm h3).trans (Φ.left_inv h1)] at h5
      refine (hb₁.not_eventually_line (e := Φ.symm.toOpenPartialHomeomorph) h4 ?_).elim
      filter_upwards [h5.eventually h2, Φ.open_target.mem_nhds h4] with z h6 hz hzK
      exact h6 (((hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)).symm ▸ hzK)
    · obtain ⟨f, e', hf0, hf, h0, he0, he, h1, h2⟩ := h.exists_vertex
      have h3 : e' 0 ∈ V := (he0.trans hψ0).symm ▸ hy
      have h4 := (hK.finite_vertices.subset (sdiff_subset (t := {e' 0}))).isClosed.isOpen_compl
      obtain ⟨c, b, hc0, hc, hb, -, hb'⟩ := exists_isConeChart h0 he h2 (eventually_of_mem
        (h4.mem_nhds fun h => h.2 rfl) fun z hz =>
          ⟨fun h => by_contra fun hne => hz ⟨h, hne⟩, fun h => h ▸ h3⟩)
      have hfc := hc.comp (hg := hc0.symm ▸ hf)
      have hfc0 : (f ∘ c) 0 = 0 := (congrArg f hc0).trans hf0
      refine ⟨g ∘ f ∘ c, b, (congrArg g hfc0).trans hg0, hfc.comp (hg := hfc0.symm ▸ hg), hb, ?_⟩
      have h5 := hc.contMDiffAt.continuousAt.tendsto
      have h6 := hfc.contMDiffAt.continuousAt.tendsto
      rw [hc0] at h5
      rw [hfc0] at h6
      filter_upwards [h5.eventually h1, h6.eventually e] with v h7 h8
      exact h8.trans (h7.trans (hb' v).symm)

end FurtherProofs.WebHomology
