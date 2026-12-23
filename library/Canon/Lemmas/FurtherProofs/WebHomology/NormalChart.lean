/-
Charts of bifolds in normal coordinates.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FreePoints
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Square
import Canon.Lemmas.FurtherProofs.TightWeb.ConeChart
import Canon.Lemmas.FurtherProofs.WebHomology.SquareEdge
import Canon.Lemmas.FurtherProofs.WebHomology.SquareVertex

/-!
# Charts in normal coordinates

Along an edge of its web a bifold in normal coordinates is the quotient of space by a half turn, and
at a vertex it is the quotient by the even sign changes of the coordinates, in a cone chart of the
web.

## Main definition

* `FurtherProofs.WebHomology.IsNormalChart`: charts in normal coordinates.

## Main results

* `FurtherProofs.WebHomology.IsNormalChart.exists_edge`
* `FurtherProofs.WebHomology.IsNormalChart.exists_vertex`
* `FurtherProofs.WebHomology.isConeChart_comp_univBall`,
  `FurtherProofs.WebHomology.exists_isConeChart`: cone charts at the vertices.
-/

open scoped Manifold ContDiff
open Set Filter Topology
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb

/-- A change of coordinates which keeps the orbits keeps the free points. -/
private theorem eventually_isFree_iff {T T' : Finset (Fin 3)} {g : Coord 3 → Coord 3}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ g 0)
    (h : ∃ U ∈ 𝓝 (0 : Coord 3), ∀ v ∈ U, ∀ v' ∈ U, (∃ s ∈ signGroup T', g v' = signAct s (g v)) ↔
      ∃ s ∈ signGroup T, v' = signAct s v) : ∀ᶠ v in 𝓝 0, IsFree T' (g v) ↔ IsFree T v := by
  obtain ⟨Φ, h0, hΦ⟩ := hg
  obtain ⟨U, hU, h⟩ := h
  filter_upwards [Φ.open_source.mem_nhds h0, eventually_mem_nhds_iff.2 hU] with v hv hvU
  have h1 : map g (𝓝 v) = 𝓝 (g v) := IsLocalDiffeomorphAt.map_nhds_eq' ⟨Φ, hv, hΦ⟩
  have h2 := inter_mem hvU (Φ.open_source.mem_nhds hv)
  rw [FoamBifolds.isFree_iff_eventually, FoamBifolds.isFree_iff_eventually, nhds_prod_eq,
    nhds_prod_eq, ← h1, prod_map_map_eq, eventually_map]
  refine eventually_congr ?_
  filter_upwards [prod_mem_prod h2 h2] with p ⟨hp, hp'⟩
  rw [h _ hp.1 _ hp'.1, (Φ.injOn.congr hΦ.symm).eq_iff hp.2 hp'.2]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] {K V : Set N}
  {J : Finset (Fin 3)} {q φ : Coord 3 → Coord 3} {ψ : Coord 3 → N}

/-- In the coordinates `φ` and `ψ` the map `q` is the quotient by the even sign changes of the axes
in `J`, with the singular points `K`, and it is a square across these axes. -/
structure IsNormalChart (K : Set N) (J : Finset (Fin 3)) (φ q : Coord 3 → Coord 3)
    (ψ : Coord 3 → N) : Prop where
  isSquareAcross : IsSquareAcross J q
  source : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ φ 0
  target : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) (𝓡 3) ∞ ψ 0
  apply_zero : ∀ k ∈ J, φ 0 k = 0
  eq_iff : ∃ U ∈ 𝓝 (0 : Coord 3), ∀ v ∈ U, ∀ v' ∈ U,
    q v = q v' ↔ ∃ s ∈ signGroup J, φ v' = signAct s (φ v)
  mem_iff : ∀ᶠ v in 𝓝 0, ψ (q v) ∈ K ↔ ¬ IsFree J (φ v)
  isLocalDiffeomorphAt : ∀ᶠ v in 𝓝 0, IsFree J (φ v) →
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) (𝓡 3) ∞ (ψ ∘ q) v

/-- **Along an edge** a normal chart is the square of a complex coordinate, and the singular points
are a line. -/
theorem IsNormalChart.exists_edge (h : IsNormalChart K J φ q ψ) (hJ : J.card = 2) :
    ∃ (f : Coord 3 → Coord 3) (b : Coord 3 → N), f 0 = 0 ∧ b 0 = ψ 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ f 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) (𝓡 3) ∞ b 0 ∧
      (∀ᶠ v in 𝓝 0, ψ (q (f v)) = b (GaugeAnalysis.WebAtlas.sq v)) ∧
      ∀ᶠ x in 𝓝 0, b x ∈ K → x 1 = 0 ∧ x 2 = 0 := by
  obtain ⟨f, b, hf0, hb0, hf, hb, e⟩ := exists_eq_sq h.isSquareAcross hJ h.source h.eq_iff
  refine ⟨f, ψ ∘ b, hf0, congrArg ψ hb0, hf, hb.comp (hg := hb0.symm ▸ h.target),
    e.mono fun v hv => congrArg ψ hv, ?_⟩
  have hs0 : GaugeAnalysis.WebAtlas.sq 0 = 0 := by
    rw [GaugeAnalysis.WebAtlas.sq, map_zero]
    simp
  have hsc := GaugeAnalysis.WebAtlas.contDiff_sq.continuous.tendsto 0
  have hfc := hf.contMDiffAt.continuousAt.tendsto
  have hso := GaugeAnalysis.WebAtlas.isOpenMap_sq.nhds_le 0
  rw [hs0] at hsc hso
  rw [hf0] at hfc
  obtain ⟨U, hU, h1⟩ := h.eq_iff
  obtain ⟨W, hW, h2⟩ := hb.exists_injOn
  have h3 := eventually_isFree_iff (T := {1, 2}) (T' := J) (g := φ ∘ f)
    (hf.comp (hg := hf0.symm ▸ h.source)) ⟨_, inter_mem e (inter_mem (hfc hU) (hsc hW)),
      fun v hv v' hv' => by
        rw [← GaugeAnalysis.WebAtlas.sq_eq_iff, ← h2.eq_iff hv.2.2 hv'.2.2, ← hv.1, ← hv'.1]
        exact (h1 _ hv.2.1 _ hv'.2.1).symm⟩
  refine (eventually_map.2 ?_).filter_mono hso
  filter_upwards [h3, e, hfc.eventually h.mem_iff] with v hv he hK hb
  have h4 := (not_iff_not.2 hv).1 (hK.1 (by rwa [he]))
  rw [GaugeAnalysis.WebAtlas.isFree_pair, not_not] at h4
  have h5 : (GaugeAnalysis.WebAtlas.split (GaugeAnalysis.WebAtlas.sq v)).2 = 0 := by
    simp [GaugeAnalysis.WebAtlas.sq, h4]
  exact ⟨congrArg Complex.re h5, congrArg Complex.im h5⟩

/-- **At a vertex** a normal chart is the corner map, in a chart of the web which is smooth off the
vertex and in which the singular points are the tripod. -/
theorem IsNormalChart.exists_vertex (h : IsNormalChart K Finset.univ φ q ψ) :
    ∃ (f : Coord 3 → Coord 3) (e : OpenPartialHomeomorph Space N), f 0 = 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ f 0 ∧ 0 ∈ e.source ∧ e 0 = ψ 0 ∧
      (∀ x ∈ e.source, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x) ∧
      (∀ᶠ v in 𝓝 0, ψ (q (f v)) = e (vertexMap v)) ∧ ∀ᶠ x in 𝓝 0, e x ∈ K ↔ x ∈ tripod := by
  have hφ0 : φ 0 = 0 := PiLp.ext fun k => h.apply_zero k (Finset.mem_univ k)
  have hq0 := ConicalBifolds.tendsto_square h.isSquareAcross
  obtain ⟨U, hU, h1⟩ := h.eq_iff
  obtain ⟨Φ, h0, hΦ⟩ := id h.target
  obtain ⟨B, Θ, hΘ, hΘ', e⟩ := exists_eq_vertexMap h.isSquareAcross h.source hφ0
    ⟨_, inter_mem hU (inter_mem h.isLocalDiffeomorphAt (hq0 (Φ.open_source.mem_nhds h0))),
      fun v hv v' hv' => h1 v hv.1 v' hv'.1, fun v hv hf => by
        refine IsLocalDiffeomorphAt.of_comp_left ?_ ⟨Φ, hv.2.2, hΦ⟩ (hv.2.1 hf)
        refine (h.isSquareAcross.2.2.2.2 (by simp) v fun hv0 => ?_).1.continuousAt
        have h2 : v = 0 := hv0 ▸ PiLp.ext fun k => by simp [stretch]
        rw [h2, hφ0, GaugeAnalysis.WebAtlas.isFree_iff] at hf
        exact absurd (hf 0 (by simp) 1 (by simp) rfl rfl) (by decide)⟩
  have hΘ0 : Θ 0 = 0 := by
    have h2 := hΘ 0 le_rfl 0
    rwa [zero_smul, zero_smul] at h2
  have hB := B.continuous.tendsto 0
  have hvo := isOpenMap_vertexMap.nhds_le 0
  rw [map_zero] at hB
  rw [show vertexMap 0 = 0 from norm_eq_zero.1 (by rw [norm_vertexMap]; simp)] at hvo
  have h2 : ∀ᶠ v in 𝓝 0, Θ (vertexMap v) ∈ Φ.source :=
    ((hq0.comp hB).eventually (Φ.open_source.mem_nhds h0)).mono fun v hv => e v ▸ hv
  have hB' := B.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0
  refine ⟨B, Θ.toOpenPartialHomeomorph.trans Φ.toOpenPartialHomeomorph, map_zero B, hB',
    ⟨mem_univ _, show Θ 0 ∈ Φ.source from hΘ0.symm ▸ h0⟩, (congrArg Φ hΘ0).trans (hΦ h0).symm,
    fun x hx hx0 => (hΘ' x hx0).comp (hg := Φ.isLocalDiffeomorphAt _ _ _ hx.2),
    h2.mono fun v hv => (congrArg ψ (e v)).trans (hΦ hv), (eventually_map.2 ?_).filter_mono hvo⟩
  have h3 := eventually_isFree_iff (T := Finset.univ) (T' := Finset.univ) (g := φ ∘ B)
    (hB'.comp (hg := (map_zero B).symm ▸ h.source)) ⟨_, hB hU, fun v hv v' hv' => by
      rw [← vertexMap_eq_iff v v', ← Θ.injective.eq_iff, ← e, ← e]
      exact (h1 _ hv _ hv').symm⟩
  filter_upwards [h2, h3, hB.eventually h.mem_iff] with v hv hf hK
  rw [vertexMap_mem_tripod_iff, ← hf]
  exact (iff_of_eq (congrArg (· ∈ K) ((congrArg ψ (e v)).trans (hΦ hv)))).symm.trans hK

private theorem isLocalDiffeomorphAt_smul {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (h0 : c 0 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun v => c v • v) 0 := by
  have h := ((hc.differentiable (by simp)) 0).hasFDerivAt.smul (hasFDerivAt_id (0 : Space))
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun y => (hc.smul contDiff_id).contDiffAt) h ?_
  convert (Homeomorph.smulOfNeZero (c 0) h0 : Space ≃ₜ Space).bijective using 1
  ext v
  simp

/-- A small ball of a chart at a vertex is a cone chart. -/
theorem isConeChart_comp_univBall {e : OpenPartialHomeomorph Space N}
    (he : ∀ x ∈ e.source, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x) {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ Metric.ball 0 r, x ∈ e.source ∧ (e x ∈ K ↔ x ∈ tripod) ∧ (e x ∈ V ↔ e x = e 0)) :
    IsConeChart K V (e ∘ OpenPartialHomeomorph.univBall 0 r) := by
  set σ := OpenPartialHomeomorph.univBall (0 : Space) r
  have hσ0 : σ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hσ (x) : σ x ∈ Metric.ball 0 r := by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact σ.map_source (by simp [σ])
  have hi : IsOpenEmbedding (e ∘ σ) := (σ.trans e).isOpenEmbedding
    (eq_univ_of_forall fun x => ⟨by simp [σ], (h _ (hσ x)).1⟩)
  refine ⟨hi, fun x => ?_, ext fun x => ?_, ext fun x => ?_⟩
  · exact (isLocalDiffeomorph_univBall hr x).comp (hg := he _ (h _ (hσ x)).1 fun h =>
      x.2 (hi.injective (congrArg e (h.trans hσ0.symm))))
  · refine (h _ (hσ x)).2.1.trans ?_
    rw [univBall_zero_apply hr]
    exact smul_mem_tripod (by positivity)
  · refine (h _ (hσ x)).2.2.trans ⟨fun h => hi.injective (h.trans (congrArg e hσ0.symm)), ?_⟩
    rintro rfl
    exact congrArg e hσ0

/-- **Cone charts.** A chart at a vertex in which the web is the tripod near the origin gives a cone
chart, and after a change of coordinates the corner map is the same in both. -/
theorem exists_isConeChart {e : OpenPartialHomeomorph Space N} (h0 : 0 ∈ e.source)
    (he : ∀ x ∈ e.source, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x)
    (hK : ∀ᶠ x in 𝓝 0, e x ∈ K ↔ x ∈ tripod) (hV : ∀ᶠ y in 𝓝 (e 0), y ∈ V ↔ y = e 0) :
    ∃ (c : Space → Space) (b : Space → N), c 0 = 0 ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c 0 ∧
      IsConeChart K V b ∧ b 0 = e 0 ∧ ∀ v, b (vertexMap v) = e (vertexMap (c v)) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds h0)
    (inter_mem hK ((e.continuousAt h0).eventually hV)))
  have h1 (v : Space) : 0 < 1 + (‖v‖ ^ 2) ^ 2 := by positivity
  have hc : ContDiff ℝ ∞ fun v : Space => √(r * (√(1 + (‖v‖ ^ 2) ^ 2))⁻¹) :=
    (contDiff_const.mul (((contDiff_const.add ((contDiff_norm_sq ℝ).pow 2)).sqrt
      fun v => (h1 v).ne').inv fun v => (Real.sqrt_pos.2 (h1 v)).ne')).sqrt fun v =>
        (mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (h1 v)))).ne'
  refine ⟨fun v => √(r * (√(1 + (‖v‖ ^ 2) ^ 2))⁻¹) • v, _, smul_zero _,
    isLocalDiffeomorphAt_smul hc (by positivity), isConeChart_comp_univBall he hr h,
    congrArg e (OpenPartialHomeomorph.univBall_apply_zero _ _), fun v => congrArg e ?_⟩
  rw [univBall_zero_apply hr, vertexMap_smul (by positivity), norm_vertexMap,
    Real.sq_sqrt (by positivity)]

end FurtherProofs.WebHomology
