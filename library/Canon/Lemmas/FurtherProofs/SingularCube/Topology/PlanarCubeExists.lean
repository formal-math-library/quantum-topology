/-
The smoothings of a marked diagram in space exist.
-/
import Canon.Diagram.Pointed
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Bridge
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.EdgePoints
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.PlanarCube
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.StrandChartExists
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Unlinked

/-!
# The smoothings of a marked diagram in space exist

For a link in space over a marked diagram any small charts at the crossings are those of the
smoothings of the diagram.

## Main results

* `FurtherProofs.SingularCube.PlanarCube.isBallSystem`: the balls at the crossings, with one more
  under the marked point.
* `FurtherProofs.SingularCube.exists_planarCube_of_isChartSystem`: the smoothings of a marked
  diagram in given charts.
* `FurtherProofs.SingularCube.exists_planarCube`: the smoothings of a marked diagram of a link.
-/

open Diagram Filter Metric Set SingularInstanton Topology
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD} {p : P.mirror.Edge} {o : P.Orientation} {k : ℕ}

/-- The balls at the crossings, and one more under the marked point. -/
theorem PlanarCube.isBallSystem (C : PlanarCube P p) :
    IsBallSystem (C.link fun _ => 2)
      (Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (C.strand ∘ bridge) C.chart) (Fin.cons 0 fun _ => 2) := by
  have h := C.isChartSystem.isBallSystem
  have hs := C.isStrandChart
  have hb := hs.toIsColumnChart.comp_bridge
  have hd : ∀ i p q, C.strand (bridge p) ≠ C.chart i q := fun i p q =>
    disjoint_iff_forall_ne.1 (C.disjoint_range i) (mem_range_self _) (mem_range_self _)
  refine ⟨Fin.cases hb.isOrientedBall h.isOrientedBall, ?_,
    Fin.cases (fun q => (hs.mem_iff _).trans (bridge_mem_iff q)) h.mem_iff⟩
  refine Fin.cases (Fin.cases (fun p q e => ⟨rfl, hb.injective e⟩) fun i p q e =>
    absurd e (hd i p q)) fun i => Fin.cases (fun p q e => absurd e.symm (hd i q p)) fun j p q e =>
      (h.eq_of_apply_eq i j p q e).imp_left (congrArg _)

/-- **The smoothings of a marked diagram in given charts**, if the charts are small. -/
theorem exists_planarCube_of_isChartSystem {D : PlaneDiagram k}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : D.IsProjectionOf L)
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hM : P.IsMarking o D comp par) {i : Fin k}
    (hcomp : ∀ d, P.mirror.edgeOf d = p → comp d = i)
    (hloop : ∀ l, p = Sum.inr l → ∀ t, D i t ∉ D.crossings) :
    ∃ ε > 0, ∀ φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsChartSystem L φ → (∀ c, vertProj (φ c 0) = D (comp (c, 0)) (par (c, 0))) →
        (∀ c q, dist (vertProj (φ c q)) (vertProj (φ c 0)) < ε) →
          ∃ C : PlanarCube P p, C.chart = φ ∧ (C.link fun _ => 2).carrier = L.carrier ∧
            C.strand 0 ∈ range (L i) := by
  obtain ⟨j, t, hi, hjt, H⟩ := exists_edgePoints hM hcomp hloop
  -- another point on the marked arc
  obtain ⟨s, hs, hs', hse⟩ : ∃ s, t p < s ∧ (∀ u ∈ Icc (t p) s, D (j p) u ∉ D.crossings) ∧
      ∀ e, D (j e) (t e) ≠ D (j p) s := by
    have h1 : ∀ᶠ u in 𝓝 (t p), D (j p) u ∉ D.crossings :=
      (D.contDiff (j p)).continuous.continuousAt.eventually
        (D.finite_crossings.isClosed.isOpen_compl.mem_nhds (hjt p))
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 h1
    have hcount : (⋃ e, range fun m : ℤ => t e + m * (2 * Real.pi)).Countable :=
      countable_iUnion fun e => countable_range _
    obtain ⟨s, hs, hsr⟩ := (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (show t p < t p + r by linarith))
    have h2 : ∀ u ∈ Icc (t p) s, D (j p) u ∉ D.crossings := fun u hu => h1 (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, hsr.2])
    refine ⟨s, hsr.1, h2, fun e he => hs ?_⟩
    obtain ⟨-, m, hm⟩ : SameParam (j p) (j e) s (t e) := by
      by_contra h3
      exact h2 s (right_mem_Icc.2 hsr.1.le) (D.mem_crossings he.symm h3)
    exact mem_iUnion.2 ⟨e, m, by linarith⟩
  obtain ⟨x, hx⟩ : ∃ x : P.Crossing → EuclideanSpace ℝ (Fin 2),
      ∀ c, D (comp (c, 0)) (par (c, 0)) = x c := ⟨_, fun _ => rfl⟩
  have hxD : BijOn x univ D.crossings := funext hx ▸ hM.2.2.2.2.1
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3⟩, hε⟩ : ∃ ε : ℝ, (((∀ c e, ε < dist (D (j e) (t e)) (x c)) ∧
      ∀ c, ∀ u ∈ Icc (t p) s, 2 * ε < dist (D (j p) u) (x c)) ∧
        ∀ e, ε < dist (D (j e) (t e)) (D (j p) s)) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c e, ε < dist (D (j e) (t e)) (x c) :=
      eventually_all.2 fun c => eventually_all.2 fun e => nhdsWithin_le_nhds
        (eventually_lt_nhds (dist_pos.2 fun h => hjt e (h ▸ hxD.mapsTo (mem_univ c))))
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, ∀ u ∈ Icc (t p) s, 2 * ε < dist (D (j p) u) (x c) := by
      refine eventually_all.2 fun c => ?_
      obtain ⟨a, ha, h⟩ := isCompact_Icc.exists_forall_le' (s := Icc (t p) s)
        (f := fun u => dist (D (j p) u) (x c))
        ((D.contDiff (j p)).continuous.dist continuous_const).continuousOn (a := 0)
        fun u hu => dist_pos.2 fun h => hs' u hu (h ▸ hxD.mapsTo (mem_univ c))
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < a / 2 := eventually_lt_nhds (by linarith)
      exact nhdsWithin_le_nhds (h3.mono fun ε hε u hu => by linarith [h u hu])
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ε < dist (D (j e) (t e)) (D (j p) s) :=
      eventually_all.2 fun e => nhdsWithin_le_nhds (eventually_lt_nhds (dist_pos.2 (hse e)))
    exact (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  obtain ⟨ψ, hψ, hψ0, hψε⟩ := exists_isStrandChart hL (hs' s (right_mem_Icc.2 hs.le)) hε
  refine ⟨ε, hε, fun φ hφ h0 hφε => ?_⟩
  replace hφε : ∀ c q, dist (vertProj (φ c q)) (x c) < ε := fun c q => by
    rw [← hx, ← h0]
    exact hφε c q
  obtain ⟨c, σ, hS⟩ := hφ.exists_isColouredSystem hL fun y hy => by
    obtain ⟨i, -, hi⟩ := hM.2.2.2.2.1.surjOn hy
    exact ⟨i, (h0 i).trans hi⟩
  choose m link hlink using hφ.isBallSystem.exists_link
  have hcar : (link fun _ => 2).carrier = L.carrier :=
    (hlink _).trans hφ.isBallSystem.smoothing_self
  have hball : ∀ e c, L (j e) (t e) ∉ range (φ c) := by
    rintro e c ⟨q, hq⟩
    have h4 := hφε c q
    rw [hq, ← hL.1] at h4
    exact (h1 c e).not_gt h4
  obtain ⟨C, hC⟩ := H ⟨hL, hφ, hM, h0⟩ hball hlink
  refine ⟨{ size := m, link := link, chart := φ
            isChartSystem := ⟨fun i => ⟨(hφ.isCrossingChart i).toIsColumnChart, fun q => by
              rw [hcar]
              exact (hφ.isCrossingChart i).mem_iff q⟩, hφ.eq_of_vertProj⟩
            carrier_eq := fun v => by rw [hlink, smoothing, smoothing, hcar]
            injOn_vertProj := fun v hv => by
              rw [hlink]
              exact fun _ hy _ hz => hS.eq_of_vertProj_eq hv hy hz
            vertProj_deriv_ne_zero := fun v hv => hS.vertProj_deriv_ne_zero hv (hlink v)
            corners := C
            point_notMem := fun e => hC ▸ hball e
            strand := ψ
            isStrandChart := ⟨hψ.toIsColumnChart, fun q => by
              rw [hcar]
              exact hψ.mem_iff q⟩
            disjoint_range := fun i => disjoint_left.2 ?_
            point_notMem_strand := fun e => ?_
            strand_mem := fun v => ?_ }, rfl, hcar, ?_⟩
  · rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
    have h4 := hφε i q'
    have h5 := hψε q
    rw [hq'] at h4
    linarith [h2 i s (right_mem_Icc.2 hs.le), dist_triangle_left (D (j p) s) (x i) (vertProj (ψ q))]
  · rw [hC]
    rintro ⟨q, hq⟩
    have h4 := hψε q
    rw [hq, ← hL.1] at h4
    exact (h3 e).not_gt h4
  · have h4 : L (j p) '' Icc (t p) s ⊆ (link (vertexIndex v)).carrier := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hlink, mem_smoothing_iff_of_notMem]
      · exact mem_iUnion.2 ⟨_, mem_range_self u⟩
      · intro h4
        obtain ⟨c, q, -, hq⟩ := mem_iUnion.1 h4
        have h5 := hφε c q
        rw [hq, ← hL.1] at h5
        linarith [h2 c u hu]
    obtain ⟨l, hl⟩ := (link (vertexIndex v)).exists_subset_range_of_subset_carrier
      (isPreconnected_Icc.image _ (L.contDiff _).continuous.continuousOn)
      ((nonempty_Icc.2 hs.le).image _) h4
    obtain ⟨u, hu⟩ := C.point_mem v p
    obtain ⟨u', hu'⟩ := hl (mem_image_of_mem _ (left_mem_Icc.2 hs.le))
    have h5 := ((link _).injective (hu.trans ((congrFun hC p).trans hu'.symm))).1
    rw [h5]
    change ψ 0 ∈ _
    exact hψ0 ▸ hl (mem_image_of_mem _ (right_mem_Icc.2 hs.le))
  · change ψ 0 ∈ _
    rw [hψ0, hi]
    exact mem_range_self s

/-- **The smoothings of a marked diagram** of a link in the 3-sphere. -/
theorem exists_planarCube {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {i : Fin k} (h : P.IsPointedDiagramOfSphere o p K i) :
    ∃ (C : PlanarCube P p) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      K.IsotopicB L.toSphere ∧ L.carrier = (C.link fun _ => 2).carrier ∧
        C.strand 0 ∈ range (L i) := by
  obtain ⟨L', D, comp, par, hKL, hD, hM, hcomp, hloop⟩ := h
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  obtain ⟨ε, hε, H⟩ := exists_planarCube_of_isChartSystem hL hM hcomp hloop
  have hx := hM.2.2.2.2.1
  obtain ⟨φ, hφ, h0, hd⟩ := exists_isChartSystem hL (fun c => hx.mapsTo (mem_univ c))
    (injOn_univ.1 hx.injOn) hε
  obtain ⟨C, -, hC, hp⟩ := H φ hφ h0 fun c q => (h0 c).symm ▸ hd c q
  exact ⟨C, L, hKL.trans ((hD.isotopic hL).map _ _ _ _), hC.symm, hp⟩

end FurtherProofs.SingularCube
