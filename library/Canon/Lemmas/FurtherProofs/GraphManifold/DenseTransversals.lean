/-
Closed transversals that come close to every point of a taut foliation.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlane
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Dense transversals

A foliation is taut if every leaf meets a closed transversal.  On a compact space finitely many
closed transversals then come close to every point within its leaf.  They meet each leaf in a
discrete set, and each of their points has counterparts in the nearby leaves.

## Main results

* `exists_dense_transversals`: finitely many closed transversals, as a map from a compact space.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {r : ℝ} {y z : Y}

/-- Two points of one height in a small convex part of a chart are near each other in their leaf. -/
private theorem isLeafNear_of_snd_eq {φ : HeightChart Y} (hφ : φ ∈ F.charts)
    {B : Set (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1))} (hB : Convex ℝ B)
    (hBφ : B ⊆ φ.target) (hBr : ∀ v ∈ B, ∀ w ∈ B, dist (φ.symm v) (φ.symm w) < r)
    (hy : y ∈ φ.source) (hz : z ∈ φ.source) (hyB : φ y ∈ B) (hzB : φ z ∈ B)
    (h : (φ y).2 = (φ z).2) : IsLeafNear F r y z := by
  have hc (t : I) : (AffineMap.lineMap (φ y).1 (φ z).1 (t : ℝ), (φ y).2) ∈ B := by
    convert hB.lineMap_mem hyB hzB t.2 using 1
    ext1 <;> simp [AffineMap.lineMap_apply, h]
  refine ⟨⟨⟨fun t => Leafwise.of F (φ.symm (AffineMap.lineMap (φ y).1 (φ z).1 (t : ℝ), (φ y).2)),
    (Leafwise.chart hφ (φ y).2).continuousOn_symm.comp_continuous (by fun_prop) fun t =>
      hBφ (hc t)⟩, ?_, ?_⟩, fun s t => hBr _ (hc s) _ (hc t)⟩
  · simp [hy]
  · simp [h, hz]

variable {c : ℝ → Y}

/-- The points near a point of a closed transversal are near nearby points of the transversal in
their leaves. -/
private theorem eventually_isLeafNear (hc : IsClosedTransversal F c) {s : ℝ} {N : Set ℝ}
    (hN : N ∈ 𝓝 s) (hr : 0 < r) : ∀ᶠ y in 𝓝 (c s), ∃ t ∈ N, IsLeafNear F r y (c t) := by
  obtain ⟨φ, hφ, hs⟩ := F.exists_mem_charts (c s)
  obtain ⟨q, hq, hB⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds (φ.map_source hs))
    ((φ.continuousAt_symm (φ.map_source hs)).preimage_mem_nhds
      (by rw [φ.left_inv hs]; exact Metric.ball_mem_nhds _ (half_pos hr))))
  have hW : ∀ᶠ y in 𝓝 (c s), y ∈ φ.source ∧ φ y ∈ Metric.ball (φ (c s)) q :=
    (φ.open_source.eventually_mem hs).and
      ((φ.continuousAt hs).eventually (Metric.ball_mem_nhds _ hq))
  obtain ⟨δ, hδ, hm⟩ := hc.2.2 s φ hφ hs
  obtain ⟨e, he, heU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hN (hc.1.continuousAt.eventually hW))
      (Ioo_mem_nhds (sub_lt_self s hδ) (lt_add_of_pos_right s hδ)))
  rw [Real.closedBall_eq_Icc] at heU
  have hab : s - e ≤ s + e := by linarith
  have h1 := heU (left_mem_Icc.2 hab)
  have h2 := heU (right_mem_Icc.2 hab)
  have h0 := heU (show s ∈ Icc (s - e) (s + e) from ⟨by linarith, by linarith⟩)
  have hu : uIcc ((φ (c (s - e))).2 0) ((φ (c (s + e))).2 0) ∈ 𝓝 ((φ (c s)).2 0) := by
    rcases hm with hm | hm
    · exact mem_of_superset (Icc_mem_nhds (hm h1.2 h0.2 (by linarith)) (hm h0.2 h2.2 (by linarith)))
        Icc_subset_uIcc
    · exact mem_of_superset (Icc_mem_nhds (hm h0.2 h2.2 (by linarith)) (hm h1.2 h0.2 (by linarith)))
        Icc_subset_uIcc'
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1) => v.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  rw [← uIcc_of_le hab] at heU
  have hcont : ContinuousOn (fun t => (φ (c t)).2 0) (uIcc (s - e) (s + e)) :=
    h0.comp_continuousOn (φ.continuousOn.comp hc.1.continuousOn fun t ht => (heU ht).1.2.1)
  filter_upwards [hW, (h0.continuousAt.comp (φ.continuousAt hs)).eventually hu] with y hy hyu
  obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc hcont hyu
  have ht' := (heU ht).1
  refine ⟨t, ht'.1, isLeafNear_of_snd_eq hφ (convex_ball _ _) (hB.trans inter_subset_left)
    (fun v hv w hw => ?_) hy.1 ht'.2.1 hy.2 ht'.2.2 (eq_iff_apply_zero.2 hty.symm)⟩
  have h1 : dist (φ.symm v) (c s) < r / 2 := (hB hv).2
  have h2 : dist (φ.symm w) (c s) < r / 2 := (hB hw).2
  exact (dist_triangle_right _ _ (c s)).trans_lt (by linarith)

/-- Nearby points of a closed transversal are not near each other in their leaves. -/
private theorem exists_eq_of_isLeafNear (hc : IsClosedTransversal F c) (s : ℝ) :
    ∃ N ∈ 𝓝 s, ∃ r > 0, ∀ a ∈ N, ∀ b ∈ N, IsLeafNear F r (c a) (c b) → a = b := by
  obtain ⟨φ, hφ, hs⟩ := F.exists_mem_charts (c s)
  obtain ⟨r, hr, hrφ⟩ := Metric.mem_nhds_iff.1 (φ.open_source.mem_nhds hs)
  obtain ⟨δ, hδ, hm⟩ := hc.2.2 s φ hφ hs
  refine ⟨_, inter_mem (hc.1.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)))
    (Ioo_mem_nhds (sub_lt_self s hδ) (lt_add_of_pos_right s hδ)), r / 2, half_pos hr,
    fun a ha b hb ⟨d, hd⟩ => ?_⟩
  have hdφ (t : I) : (Leafwise.of F).symm (d t) ∈ φ.source := by
    have h1 : dist (c a) (c s) < r / 2 := ha.1
    have h2 : dist ((Leafwise.of F).symm (d t)) (c a) < r / 2 := by simpa using hd t 0
    exact hrφ ((dist_triangle _ (c a) _).trans_lt (by linarith))
  have hl : IsLocallyConstant fun t => (φ ((Leafwise.of F).symm (d t))).2 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      Leafwise.isLeafMap_map d t φ hφ (hdφ t)
  have h : (φ (c a)).2 = (φ (c b)).2 := by
    simpa using hl.apply_eq_of_preconnectedSpace 0 1
  exact (hm.elim StrictMonoOn.injOn StrictAntiOn.injOn) ha.2 hb.2 (congrArg (· 0) h)

/-- A condition that holds uniformly near each point of a compact space holds uniformly. -/
private theorem exists_pos_forall {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {P : ℝ → T → Prop} (hP : ∀ q r t, q ≤ r → P r t → P q t)
    (h : ∀ t, ∃ r > 0, ∀ᶠ s in 𝓝 t, P r s) : ∃ r > 0, ∀ t, P r t := by
  obtain ⟨r, hr, h⟩ := isCompact_univ.induction_on (p := fun s => ∃ r > 0, ∀ t ∈ s, P r t)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨r, hr, h⟩ => ⟨r, hr, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨q, hq, hs⟩ ⟨r, hr, ht⟩ => ⟨min q r, lt_min hq hr, fun x hx => hx.elim
      (fun hx => hP _ _ x (min_le_left q r) (hs x hx))
      fun hx => hP _ _ x (min_le_right q r) (ht x hx)⟩) fun t _ => by
    obtain ⟨r, hr, h⟩ := h t
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, r, hr, fun s hs => hs⟩
  exact ⟨r, hr, fun t => h t (mem_univ t)⟩

/-- **Closed transversals come close to every point of a taut foliation within its leaf.**  They
meet each leaf in a discrete set, and each of their points has counterparts in the nearby leaves. -/
theorem exists_dense_transversals [CompactSpace Y] (hF : IsTopologicallyTaut F) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (γ : C(T, Y)),
      (∀ y, ∃ t, IsLeafNear F ε y (γ t)) ∧
      (∃ ρ > 0, ∀ t t', dist t t' < ρ → IsLeafNear F ρ (γ t) (γ t') → t = t') ∧
      ∀ ρ > 0, ∃ η > 0, ∀ y t, dist y (γ t) < η →
        ∃ t', dist t t' < ρ ∧ IsLeafNear F ρ y (γ t') := by
  have h1 (y : Y) : ∃ c : ℝ → Y, IsClosedTransversal F c ∧
      ∀ᶠ z in 𝓝 y, ∃ s, IsLeafNear F ε z (c s) := by
    obtain ⟨c, hc, t, ht⟩ := hF y
    obtain ⟨c', hc', ⟨s, rfl⟩, -⟩ := hc.exists_through ht
    exact ⟨c', hc', (eventually_isLeafNear hc' univ_mem hε).mono fun z ⟨s, _, h⟩ => ⟨s, h⟩⟩
  choose c hc h using h1
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => {z | ∃ s, IsLeafNear F ε z (c y s)}) h
  let e : Iio t.card ≃ t := Fin.equivSubtype.symm.trans t.equivFin.symm
  have hd (k : Iio t.card) : IsClosedTransversal F (c (e k)) := hc _
  let γ (x : Iio t.card × UnitAddCircle) : Y := (hd x.1).2.1.lift x.2
  have hnhds (k : Iio t.card) (s : ℝ) : 𝓝 ((k, s) : Iio t.card × UnitAddCircle) =
      map (fun r : ℝ => (k, (r : UnitAddCircle))) (𝓝 s) := by
    rw [nhds_prod_eq, nhds_discrete, pure_prod, QuotientAddGroup.nhds_eq, map_map]
    rfl
  have hγ : Continuous γ := continuous_iff_continuousAt.2 fun ⟨k, x⟩ => by
    induction x using QuotientAddGroup.induction_on with | H s =>
    rw [ContinuousAt, hnhds, tendsto_map'_iff]
    exact (hd k).1.continuousAt
  refine ⟨Iio t.card × UnitAddCircle, inferInstance, inferInstance, ⟨γ, hγ⟩, fun y => ?_,
    exists_pos_forall (fun q r x hqr h x' h1 h2 => h x' (h1.trans_le hqr) (h2.mono hqr)) ?_,
    fun ρ hρ => ?_⟩
  · obtain ⟨y₀, hy₀, s, hs⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
    obtain ⟨k, hk⟩ := e.surjective ⟨y₀, hy₀⟩
    refine ⟨(k, s), ?_⟩
    rw [← show (e k : Y) = y₀ from congrArg _ hk] at hs
    exact hs
  · rintro ⟨k, x⟩
    induction x using QuotientAddGroup.induction_on with | H s =>
    obtain ⟨N, hN, r, hr, h⟩ := exists_eq_of_isLeafNear (hd k) s
    obtain ⟨q, hq, hqN⟩ := Metric.mem_nhds_iff.1 ((hnhds k s).le (image_mem_map hN))
    refine ⟨min r (q / 2), lt_min hr (half_pos hq), ?_⟩
    filter_upwards [Metric.ball_mem_nhds _ (half_pos hq)] with x hx x' hxx' hn
    have hx' : dist x' x < q / 2 := by
      rw [dist_comm]
      exact hxx'.trans_le (min_le_right _ _)
    obtain ⟨a, ha, rfl⟩ := hqN (Metric.ball_subset_ball (half_le_self hq.le) hx)
    obtain ⟨b, hb, rfl⟩ := hqN ((dist_triangle x' _ _).trans_lt
      ((add_lt_add hx' hx).trans_eq (add_halves q)))
    rw [h a ha b hb (hn.mono (min_le_left _ _))]
  · refine (exists_pos_forall (P := fun η x => ∀ y, dist y (γ x) < η →
        ∃ x', dist x x' < ρ ∧ IsLeafNear F ρ y (γ x'))
      (fun q r x hqr h y hy => h y (hy.trans_le hqr)) ?_).imp fun η h => ⟨h.1, fun y x => h.2 x y⟩
    rintro ⟨k, x⟩
    induction x using QuotientAddGroup.induction_on with | H s =>
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 (eventually_isLeafNear (hd k)
      ((hnhds k s).ge (Metric.ball_mem_nhds _ (half_pos hρ))) hρ)
    refine ⟨η / 2, half_pos hη, ?_⟩
    filter_upwards [Metric.ball_mem_nhds _ (half_pos hρ), hγ.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hη))] with x hx hγx y hy
    obtain ⟨r, hr, hn⟩ := h ((dist_triangle y (γ x) _).trans_lt
      ((add_lt_add hy hγx).trans_eq (add_halves η)))
    exact ⟨(k, r), (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add hx hr).trans_eq (add_halves ρ)), hn⟩

end FurtherProofs.GraphManifold
