/-
Bifold atlases of webs are orbifolds of the web up to homeomorphisms.
-/
import Canon.Lemmas.Supplements.StrongMarking.OddRoot
import Canon.Lemmas.FurtherProofs.RoughBifold.Fold
import Canon.Lemmas.FurtherProofs.RoughBifold.Loose
import Canon.Lemmas.FurtherProofs.RoughBifold.QuotientCoord
import Canon.Lemmas.FurtherProofs.WebHomology.OfficialBifold

/-!
# Bifold atlases without normal coordinates

Near a singular point each chart of a bifold atlas is the quotient by the even sign changes of two
or three axes.  This tells edges from vertices, and the atlas gives an orbifold of the web.

## Main results

* `FurtherProofs.RoughBifold.exists_quotient_edge`,
  `FurtherProofs.RoughBifold.exists_quotient_vertex`: the charts near edges and vertices.
* `FurtherProofs.RoughBifold.isLooseBifold_official`: the orbifold of the web.
-/

open scoped Manifold ContDiff
open Set Filter Topology
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.RoughBifold

open Orbifold Orbifold.Official Orbifold.OrbifoldSpace TightWeb WebHomology GaugeAnalysis.WebAtlas
open Supplements.StrongMarking (eventually_quotient exists_split)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] {K V : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M K} {i : A.Index} {x₀ : Coord 3}

/-- Near a singular point a chart is the quotient by the even sign changes of two or three axes. -/
private theorem exists_quotient (hx : x₀ ∈ A.domain i) (hK : A.chart i x₀ ∈ K) :
    ∃ J : Finset (Fin 3), (J.card = 2 ∨ J = Finset.univ) ∧ (∀ k, k ∈ J ↔ k ∈ A.axes i ∧ x₀ k = 0) ∧
      (∀ᶠ v in 𝓝 0, A.chart i (x₀ + v) ∈ K ↔ ¬ IsFree J v) ∧
        ∀ᶠ p : Coord 3 × Coord 3 in 𝓝 0, A.chart i (x₀ + p.1) = A.chart i (x₀ + p.2) ↔
          ∃ s ∈ signGroup J, p.2 = signAct s p.1 :=
  ⟨{k ∈ A.axes i | x₀ k = 0}, card_eq_two_or_eq_univ fun h => (A.chart_mem_iff i _ hx).1 hK
    ((ConicalBifolds.eventually_isFree_iff (A.axes i) x₀).self_of_nhds.2 h),
    fun _ => Finset.mem_filter, eventually_quotient hx⟩

theorem map_vertexMap_nhds (v : Space) : map vertexMap (𝓝 v) = 𝓝 (vertexMap v) :=
  isOpenMap_vertexMap.map_nhds_eq isProperMap_vertexMap.continuous.continuousAt

theorem vertexMap_zero : vertexMap 0 = 0 :=
  norm_eq_zero.1 (by rw [norm_vertexMap]; simp)

/-- The quotient map at a vertex is proper at the origin. -/
theorem comap_vertexMap_le : comap vertexMap (𝓝 (vertexMap 0)) ≤ 𝓝 0 := by
  have h1 : Tendsto vertexMap (comap vertexMap (𝓝 (vertexMap 0))) (𝓝 0) := by
    rw [vertexMap_zero]
    exact tendsto_comap
  have h2 := h1.norm.sqrt
  simp only [norm_vertexMap, norm_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h2
  exact tendsto_id'.1 (tendsto_zero_iff_norm_tendsto_zero.2 h2)

/-- **Near a point of an edge** a chart is the quotient by a half turn. -/
theorem exists_quotient_edge [IsManifold (𝓡 3) ∞ M] (hK : IsWeb K V) (hx : x₀ ∈ A.domain i)
    (hp : A.chart i x₀ ∈ K \ V) : ∃ J : Finset (Fin 3), J.card = 2 ∧
      (∀ k, k ∈ J ↔ k ∈ A.axes i ∧ x₀ k = 0) ∧
        (∀ᶠ v in 𝓝 0, A.chart i (x₀ + v) ∈ K ↔ ¬ IsFree J v) ∧
          ∀ᶠ p : Coord 3 × Coord 3 in 𝓝 0, A.chart i (x₀ + p.1) = A.chart i (x₀ + p.2) ↔
            ∃ s ∈ signGroup J, p.2 = signAct s p.1 := by
  obtain ⟨J, hJ | rfl, h0, h1, h2⟩ := exists_quotient hx hp.1
  · exact ⟨J, hJ, h0, h1, h2⟩
  -- a vertex of the atlas is not on an edge
  obtain ⟨e, -, -, -, -, he, he0, -, h3⟩ := exists_isQuotientCoord hx h1 h2 (.refl ℝ _)
    map_vertexMap_nhds surjective_vertexMap comap_vertexMap_le vertexMap_eq_iff
    vertexMap_mem_tripod_iff univ_mem
  rw [vertexMap_zero] at he0
  obtain ⟨φ, h4, -, -, -, h5⟩ := hK.exists_lineChart _ hp
  have h6 : (0 : Space) ∈ e.target := he0 ▸ e.map_source he
  have h7 : e.symm 0 = A.chart i x₀ := he0 ▸ e.left_inv he
  have h8 := e.symm.continuousAt h6
  have h9 : e.symm 0 ∈ φ.source := h7 ▸ h4
  rw [ContinuousAt, h7] at h8
  refine (not_eventually_line (Φ := e.symm.trans φ) ⟨h6, h9⟩ ?_).elim
  filter_upwards [h8.eventually (φ.open_source.mem_nhds h4), e.open_target.mem_nhds h6]
    with x h10 h11 hx
  exact (h5 _ h10).1 ((h3 _ (e.map_target h11)).2 ((e.right_inv h11).symm ▸ hx))

/-- **Near a vertex** a chart is the quotient by the even sign changes. -/
theorem exists_quotient_vertex (hK : IsWeb K V) (hx : x₀ ∈ A.domain i) (hp : A.chart i x₀ ∈ V) :
    (∀ᶠ v in 𝓝 0, A.chart i (x₀ + v) ∈ K ↔ ¬ IsFree Finset.univ v) ∧
      ∀ᶠ p : Coord 3 × Coord 3 in 𝓝 0, A.chart i (x₀ + p.1) = A.chart i (x₀ + p.2) ↔
        ∃ s ∈ signGroup Finset.univ, p.2 = signAct s p.1 := by
  obtain ⟨b, hb, h0⟩ := hK.exists_coneChart _ hp
  have hyK : A.chart i x₀ ∈ K := by
    have h1 : (0 : Space) ∈ tripod := mem_tripod_iff_exists.2 ⟨0, 0, le_rfl, (zero_smul ℝ _).symm⟩
    rwa [← hb.preimage_web, mem_preimage, h0] at h1
  obtain ⟨J, hJ | rfl, -, h1, h2⟩ := exists_quotient hx hyK
  -- an edge of the atlas has no vertex
  · obtain ⟨T, hT, hT'⟩ := exists_split hJ
    obtain ⟨e, -, -, -, -, he, -, -, h3⟩ := exists_isQuotientCoord (R := {q | q.2 = 0}) hx h1 h2 T
      map_fold_nhds surjective_fold comap_fold_le
      (fun v v' => Prod.mk_inj.trans (hT' v v').symm) (fun v => by simp [hT, fold]) univ_mem
    refine (hb.not_eventually_line (e := e.transHomeomorph split.symm.toHomeomorph)
      (h0.symm ▸ he) ?_).elim
    filter_upwards [e.open_source.mem_nhds (h0.symm ▸ he)] with x hx hxK
      using Complex.ext_iff.1 ((h3 x hx).1 hxK)
  · exact ⟨h1, h2⟩

/-- Such a chart in linear coordinates lifts to the manifold over the bifold. -/
private theorem exists_lift_linear [T2Space M] [LindelofSpace M] {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [CompleteSpace N] (L : N ≃L[ℝ] Coord 3) {y : Over A} {J : Finset (Fin 3)}
    (h : ∀ᶠ v in 𝓝 0, A.chart y.index (y.coord + v) ∈ K ↔ ¬ IsFree J v)
    (h' : ∀ᶠ p : Coord 3 × Coord 3 in 𝓝 0, A.chart y.index (y.coord + p.1) =
      A.chart y.index (y.coord + p.2) ↔ ∃ s ∈ signGroup J, p.2 = signAct s p.1) :
    ∃ f : N → Over A, f 0 = y ∧ IsLocalDiffeomorphAt 𝓘(ℝ, N) (𝓡 3) ∞ f 0 ∧
      (∀ᶠ p in 𝓝 0, (proj (f p) : Bifold A) ∈ (K : Set M) ↔ ¬ IsFree J (L p)) ∧
        ∀ᶠ p : N × N in 𝓝 0, (proj (f p.1) : Bifold A) = proj (f p.2) ↔
          ∃ s ∈ signGroup J, L p.2 = signAct s (L p.1) := by
  obtain ⟨F, hF0, hF, hF'⟩ := exists_lift_over y.coord_mem (y := y) (chart_coord y)
  have h0 : y.coord + L 0 = y.coord := by rw [map_zero, add_zero]
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, N) 𝓘(ℝ, Coord 3) ∞ (fun p => y.coord + L p) 0 :=
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun p => (contDiff_const.add L.contDiff).contDiffAt)
      (L.hasFDerivAt.const_add y.coord) L.bijective
  have h1 := hL.contMDiffAt.continuousAt.tendsto
  rw [h0] at h1
  have h2 := h1.eventually hF'
  refine ⟨fun p => F (y.coord + L p), (congrArg F h0).trans hF0, hL.comp (hg := h0.symm ▸ hF), ?_,
    ?_⟩
  · filter_upwards [h2, (L.continuous.tendsto' 0 0 (map_zero L)).eventually h] with p h3 h4
    rw [h3]
    exact h4
  · have h3 := (L.continuous.prodMap L.continuous).tendsto' 0 0
      (Prod.ext (map_zero L) (map_zero L))
    filter_upwards [(continuous_fst.tendsto' 0 0 rfl).eventually h2,
      (continuous_snd.tendsto' 0 0 rfl).eventually h2, h3.eventually h'] with p h3 h4 h5
    rw [h3, h4]
    exact h5

/-- **A bifold atlas of a web** gives an orbifold of the web, up to homeomorphisms. -/
theorem isLooseBifold_official [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] (hK : IsWeb K V)
    (A : BifoldAtlas 3 (𝓡 3) M K) : IsLooseBifold (N := Bifold A) K V where
  isLocalDiffeomorphAt hy := isLocalDiffeomorphAt_chart_coord (A := A) hy
  exists_edge {y} hy := by
    have hx := Over.coord_mem (A := A) y
    obtain ⟨J, hJ, -, h1, h2⟩ := exists_quotient_edge hK hx hy
    obtain ⟨T, hT, hT'⟩ := exists_split hJ
    obtain ⟨f, hf0, hf, h3, h4⟩ := exists_lift_linear T.symm h1 h2
    refine ⟨f, hf0, hf, h3.mono fun p hp => hp.trans ?_, h4.mono fun p hp => hp.trans ?_⟩
    · rw [hT, T.apply_symm_apply, not_not]
    · rw [hT', T.apply_symm_apply, T.apply_symm_apply]
  exists_vertex {y} hy := by
    obtain ⟨h1, h2⟩ := exists_quotient_vertex hK (Over.coord_mem (A := A) y) hy
    obtain ⟨f, hf0, hf, h3, h4⟩ := exists_lift_linear (.refl ℝ _) h1 h2
    exact ⟨f, hf0, hf, h3.mono fun p hp => hp.trans (vertexMap_mem_tripod_iff p).symm,
      h4.mono fun p hp => hp.trans (vertexMap_eq_iff p.1 p.2).symm⟩

end FurtherProofs.RoughBifold
