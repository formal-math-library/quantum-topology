/-
The regular part of a bifold with a bundle.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Bundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ChartMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OverForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# The regular part of a bifold

The regular points of a bifold are a manifold, and the restriction of the bundle of quaternion
algebras to them is the bundle of the restricted bifold bundle.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isBundleMap_toRegular`: the bundles correspond, with
  their connections and one-forms.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb TopologicalSpace
open GaugeAnalysis.ConvexCharts (inv inv_spec inv_chart)
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.InstantonKnot.Official (IsChartMap baseChart frameCover mem_baseChart
  quaternionTurn quaternionTurn_mul quaternionTurn_mul_apply quaternionTurn_one)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace BifoldPart RegularPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

/-- The bundle of quaternion algebras over the regular part. -/
abbrev regularBundle (hB : P.IsConnection B) := InstantonKnot.Official.quaternionBundle (I := I)
  (metric (disjoint_regularPart A) g) (isOriented_atlas (disjoint_regularPart A) ho)
    (fun p => p.convex_domain) (isConnection_oneForm (disjoint_regularPart A) hB)

/-- The piece in which the fibre at a point of the regular part is read. -/
private def basePiece (z : regularPart A) : Piece A (regularPart A) :=
  baseChart (I := I) (metric (disjoint_regularPart A) g)
    (isOriented_atlas (disjoint_regularPart A) ho) (fun p => p.convex_domain) z

/-- The coordinates in the piece in which the fibre is read. -/
private def baseCoord (z : regularPart A) : Coord n :=
  inv (atlas A _ (disjoint_regularPart A)) (basePiece (I := I) g ho z) z

private theorem baseCoord_mem (z : regularPart A) : baseCoord g ho z ∈ (basePiece g ho z).domain :=
  (inv_spec (mem_baseChart (I := I) (metric (disjoint_regularPart A) g)
    (isOriented_atlas (disjoint_regularPart A) ho) (fun p => p.convex_domain) z)).1

private theorem chart_baseCoord (z : regularPart A) :
    (basePiece g ho z).chart (baseCoord g ho z) = z :=
  (inv_spec (mem_baseChart (I := I) (metric (disjoint_regularPart A) g)
    (isOriented_atlas (disjoint_regularPart A) ho) (fun p => p.convex_domain) z)).2

/-- The change of frames from the regular part to the manifold over the bifold. -/
private def turnTo (P : BifoldBundle A) (z : regularPart A) (u : Over A) : End3 :=
  P.transition (basePiece g ho z).index u.index (baseCoord g ho z) u.coord

/-- In charts a sheet turns the frames by smooth rotations. -/
private theorem exists_isChartMap (P : BifoldBundle A)
    {e : OpenPartialHomeomorph (RegularPart 𝓘(ℝ, Coord n) (Bifold A)) (Over A)} (he : IsSheet e)
    {z : regularPart A} (hz : toRegular A z ∈ e.source) {j : charts A}
    (hj : Over.index (e (toRegular A z)) = j) :
    ∃ x U ψ h, x ∈ U ∧ (basePiece g ho z).chart x = z ∧
      IsFrameChange P (basePiece g ho z).index j U ψ h ∧
        IsChartMap (I := I) (I' := 𝓘(ℝ, Coord n)) (metric (disjoint_regularPart A) g)
          (isOriented_atlas (disjoint_regularPart A) ho) (fun p => p.convex_domain) (overMetric g)
            (isOriented_overAtlas A) (fun i => hA i.1) (bundle (disjoint_regularPart A) P)
              (overBundle A) (fun z => e (toRegular A z))
                (fun z => quaternionTurn (turnTo g ho P z (e (toRegular A z))))
                  (basePiece g ho z) j x ψ h := by
  subst hj
  set k := basePiece g ho z
  set u := e (toRegular A z)
  set A₀ := atlas A _ (disjoint_regularPart A)
  have hu : A.chart u.index u.coord = z := (chart_coord u).trans (he _ hz)
  have hx := baseCoord_mem g ho z
  have hxz := chart_baseCoord g ho z
  set x := baseCoord g ho z
  have hkx : A.chart k.index x = z := (k.coe_chart hx).symm.trans (congrArg Subtype.val hxz)
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift k.index u.index x
    (k.isRegularPoint hx).1 u.coord u.coord_mem (hkx.trans hu.symm)
  obtain ⟨h, hh⟩ := exists_isFrameChange P (i := k.index) (j := u.index) ⟨hU, hUd, hm, hψ, hc⟩
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ k.domain ∧
      e (toRegular A (k.chart y)) = Over.mk u.index (ψ y) := by
    have h2 : ContinuousAt (Over.mk (A := A) u.index ∘ ψ) x :=
      ((Over.contMDiffOn_mk u.index).continuousOn.continuousAt
        ((A.isOpen_domain _).mem_nhds (hm hxU))).comp (hψ.continuousOn.continuousAt
          (hU.mem_nhds hxU))
    have h3 : (Over.mk (A := A) u.index ∘ ψ) x ∈ e.target := by
      rw [Function.comp_apply, hψx, Over.mk_coord]
      exact e.map_source hz
    filter_upwards [hU.mem_nhds hxU, k.isOpen_domain.mem_nhds hx,
      h2.eventually_mem (e.open_target.mem_nhds h3)] with y hy hyk hye
    exact ⟨hy, hyk, he.apply_eq hye ((proj_mk (hm hy)).trans
      ((hc y hy).trans (k.coe_chart hyk).symm))⟩
  refine ⟨x, U, ψ, h, hxU, hxz, hh, hx, hm hxU, hψ.contDiffAt (hU.mem_nhds hxU),
    hh.contDiffOn.contDiffAt (hU.mem_nhds hxU), h1.mono fun y hy => hy.2.2,
      h1.mono fun y hy => hh.isRotation hy.1, h1.mono fun y hy q => ?_⟩
  -- the changes of frames
  obtain ⟨hyU, hyk, hy⟩ := hy
  set l := basePiece g ho (k.chart y)
  set v := baseCoord g ho (k.chart y)
  have hl : v ∈ l.domain := baseCoord_mem g ho (k.chart y)
  have hy' := k.isRegularPoint hyk
  have hψy : A.IsRegularPoint u.index (ψ y) :=
    ⟨hm hyU, (isFree_iff_of_isLift hh.isLift hyU).2 hy'.2⟩
  have hv := l.isRegularPoint hl
  have h2 : A.chart l.index v = A.chart k.index y := (l.coe_chart hl).symm.trans
    ((congrArg Subtype.val (chart_baseCoord g ho (k.chart y))).trans (k.coe_chart hyk))
  have h3 : inv A₀ k (k.chart y) = y :=
    inv_chart (A := A₀) (GaugeAnalysis.ConvexCharts.injOn_chart k.convex_domain fun x hx =>
      GaugeAnalysis.Marking.isFree_of_mem_domain hx) hyk
  have h4 : turnTo g ho P (k.chart y) (e (toRegular A (k.chart y))) =
      h y * P.transition l.index k.index v y := by
    rw [hy, hh.apply_eq hyU hy'.2, P.transition_comp _ _ _ _ _ _ hv hy' hψy h2 (hc y hyU).symm,
      turnTo, Over.index_mk, Over.coord_mk (hm hyU)]
  have h5 := quaternionTurn_mul_apply (hh.isRotation hyU)
    (P.isRotation _ _ _ _ hv hy' h2) q
  refine (quaternionTurn_one _).trans ((congrArg (fun t => quaternionTurn t q) h4).trans
    (h5.trans (congrArg (fun v' => quaternionTurn (h y)
      (quaternionTurn (P.transition l.index k.index v v') q)) h3.symm)))

/-- The frames of the regular part in a sheet. -/
private theorem mfderiv_sheet
    {e : OpenPartialHomeomorph (RegularPart 𝓘(ℝ, Coord n) (Bifold A)) (Over A)} (he : IsSheet e)
    {z : regularPart A} (hz : toRegular A z ∈ e.source) {v : TangentSpace I z}
    {R : Matrix (Fin n) (Fin n) ℝ} {i : Fin n} (hv : mfderiv I 𝓘(ℝ, Coord n) (toRegular A) z v =
      ∑ l, R i l • (metricFrame g ho hA).onRegular.frame l (toRegular A z)) :
    mfderiv I 𝓘(ℝ, Coord n) (e ∘ toRegular A) z v =
      ∑ m, (R * InvariantMetric.spin (isIsometry_move g ho hA) (base (e (toRegular A z)))
        (e (toRegular A z))) i m • (overFrame g hA).frame m (e (toRegular A z)) := by
  have h1 := (isIsometry_toRegular (I := I) g ho hA).isPositive.contMDiffAt (mem_univ z)
  have h2 := he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz)
  have h3 := mfderiv_comp z (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  refine (congrArg (fun L : E →L[ℝ] Coord n => L v) h3).trans ?_
  refine (congrArg (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) e (toRegular A z)) hv).trans ?_
  rw [map_sum, InstantonKnot.sum_mul_smul]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans (congrArg (R i l • ·)
    (((metricFrame g ho hA).isIdentification_sheet he).mfderiv_frame l _ hz))

/-- In a sheet the bundle over the regular part is that on the manifold over the bifold. -/
private theorem isBundleMap_sheet (hB : P.IsConnection B)
    {e : OpenPartialHomeomorph (RegularPart 𝓘(ℝ, Coord n) (Bifold A)) (Over A)} (he : IsSheet e)
    {R : regularPart A → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ z, R z ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hR' : ∀ z i, mfderiv I 𝓘(ℝ, Coord n) (toRegular A) z ((frameCover (I := I)
      (metric (disjoint_regularPart A) g) (isOriented_atlas (disjoint_regularPart A) ho)
        fun p => p.convex_domain).toMetricFrame.frame i z) =
          ∑ l, R z i l • (metricFrame g ho hA).onRegular.frame l (toRegular A z)) :
    (regularBundle g ho hB).IsBundleMap (overQuaternions g hA hB)
      ((toRegular A).toOpenPartialHomeomorph.trans e)
        (fun z => quaternionTurn (turnTo g ho P z (e (toRegular A z))))
          (fun z => R z * InvariantMetric.spin (isIsometry_move g ho hA)
            (base (e (toRegular A z))) (e (toRegular A z))) 0 := by
  have h1 (z) (hz : z ∈ ((toRegular A).toOpenPartialHomeomorph.trans e).source) (i) :=
    mfderiv_sheet g ho hA he hz.2 (hR' z i)
  have h2 := (isIsometry_toRegular (I := I) g ho hA).isPositive.trans
    ((metricFrame g ho hA).isIdentification_sheet he).isPositive
  refine InstantonKnot.Official.isBundleMap_of_isChartMap _ _ _ _ _ _ _ _ ?_
    (fun _ => quaternionTurn_mul _) h1 fun z hz => ?_
  · refine ⟨h2.contMDiffOn, h2.contMDiffOn_symm, fun z hz => ⟨_, ?_, h1 z hz⟩⟩
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (mul_mem (hR z)
      (InvariantMetric.spin_mem (isIsometry_move g ho hA) _ _))).2]
    exact one_pos
  · have h3 := mem_baseChart (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
      (fun i => hA i.1) (e (toRegular A z))
    have h4 := (congrArg Over.index (inv_spec h3).2).symm.trans (Over.index_mk _ _)
    obtain ⟨x, U, ψ, h, hx, hxz, hh, hc⟩ := exists_isChartMap g ho hA P he hz.2 h4
    refine ⟨_, _, x, ψ, h, hxz, hc, fun μ => ?_⟩
    have h5 := hh.mul_connection hB hx μ
    rw [← oneForm_apply (disjoint_regularPart A) B hc.mem] at h5
    exact h5

/-- The changes of frames to the manifold over the bifold differ by those of the moves. -/
private theorem quaternionTurn_turnTo (P : BifoldBundle A) {z : regularPart A} {u : Over A}
    (hu : proj u = (toRegular A z).1) (q : ℍ[ℝ]) :
    quaternionTurn (rotation P (base u) (lift (proj u)))
      (quaternionTurn (turnTo g ho P z (lift (toRegular A z).1)) q) =
        quaternionTurn (turnTo g ho P z u) q := by
  set y : Over A := lift (toRegular A z).1
  have hy : y ∈ (regular : Set (Over A)) := (toRegular A z).2
  have hr {u : Over A} (hu : u ∈ regular) : A.IsRegularPoint u.index u.coord :=
    ⟨u.coord_mem, mem_regular_iff.1 hu⟩
  have h1 := lift_mem_source u
  have h2 := move_base u
  rw [hu] at h1 h2 ⊢
  have h3 := tendsto_transition P h1
  rw [isOpen_regular.nhdsWithin_eq hy] at h3
  have h4 := tendsto_nhds_unique (h3.mono_left (pure_le_nhds y)) (tendsto_pure_nhds _ y)
  rw [h2] at h4
  have h5 : A.chart y.index y.coord = z := (chart_coord y).trans (proj_lift (toRegular A z).1)
  have h6 : A.chart u.index u.coord = z := (chart_coord u).trans hu
  have h7 : A.chart (basePiece g ho z).index (baseCoord g ho z) = z :=
    ((basePiece g ho z).coe_chart (baseCoord_mem g ho z)).symm.trans
      (congrArg Subtype.val (chart_baseCoord g ho z))
  have hz := (basePiece g ho z).isRegularPoint (baseCoord_mem g ho z)
  have hu' := hr (lift_mem_regular_iff.1 (show lift (proj u) ∈ regular by rwa [hu]))
  rw [h4, turnTo, turnTo, ← quaternionTurn_mul_apply
    (P.isRotation _ _ _ _ (hr hy) hu' (h5.trans h6.symm))
    (P.isRotation _ _ _ _ hz (hr hy) (h7.trans h5.symm)),
    P.transition_comp _ _ _ _ _ _ hz (hr hy) hu' (h7.trans h5.symm) (h5.trans h6.symm)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A section over the regular part in the sheet through a chosen point. -/
private theorem isSmoothAt_sheetAt (hB : P.IsConnection B)
    {φ : RegularPart 𝓘(ℝ, Coord n) (Bifold A) → ℍ[ℝ]} {x : RegularPart 𝓘(ℝ, Coord n) (Bifold A)}
    (hφ : (quaternionBundle g ho hA hB).onRegular.IsSmoothAt φ x) :
    (overQuaternions g hA hB).IsSmoothAt (fun u => quaternionTurn (rotation P (base u)
      (lift (proj u))) (φ ((sheetAt x).symm u))) (sheetAt x x) ∧
        ∀ i, (overQuaternions g hA hB).deriv i (fun u => quaternionTurn (rotation P (base u)
          (lift (proj u))) (φ ((sheetAt x).symm u))) (sheetAt x x) =
            (quaternionBundle g ho hA hB).onRegular.deriv i φ x := by
  have hU := isInvariant_overQuaternions g ho hA hB
  have hx := mem_source_sheetAt x
  have h1 := ((quaternionBundle g ho hA hB).toMetricBundle.isIdentification_sheet
    (isSheet_sheetAt x)).symm
  have h2 : (sheetAt x).symm (sheetAt x x) = x := (sheetAt x).left_inv hx
  have h3 := (h1.isSmoothAt_comp_iff (f := φ) ((sheetAt x).map_source hx)).2 (h2.symm ▸ hφ)
  have h4 : (overQuaternions g hA hB).IsSmoothAt (fun u => quaternionTurn (rotation P (base u)
      (lift (proj u))) (φ ((sheetAt x).symm u))) (sheetAt x x) :=
    hU.isSmoothAt_cover.1 (h3.congr_of_eventuallyEq (.of_forall fun u =>
      LinearIsometryEquiv.symm_apply_apply _ _))
  refine ⟨h4, fun i => ?_⟩
  have h5 := hU.deriv_cover h4.isDiffAt i
  have h6 := h1.deriv_comp (f := φ) ((sheetAt x).map_source hx) (h2.symm ▸ hφ.isDiffAt) i
  have h7 : (fun u => (quaternionTurn (rotation P (base u) (lift (proj u)))).symm (quaternionTurn
      (rotation P (base u) (lift (proj u))) (φ ((sheetAt x).symm u)))) = φ ∘ (sheetAt x).symm :=
    funext fun u => LinearIsometryEquiv.symm_apply_apply _ _
  rw [h7] at h5
  rw [h2] at h6
  refine Eq.trans ?_ (h5.symm.trans h6)
  rw [sheetAt_self, InvariantMetric.spin_base_lift, proj_lift, LinearIsometryEquiv.eq_symm_apply]
  refine (hU.apply_lift x.1 _).trans ?_
  simp [Matrix.one_apply]

/-- **The restriction to the regular part** of the bundle of quaternion algebras is that of the
restricted bifold bundle. -/
theorem exists_isBundleMap_toRegular (hB : P.IsConnection B) :
    ∃ U R, (regularBundle g ho hB).IsBundleMap (quaternionBundle g ho hA hB).onRegular
      (toRegular A).toOpenPartialHomeomorph U R 0 ∧ ∀ b, P.IsOneForm b → ∀ p : regularPart A,
        InstantonKnot.Official.toForm (I := I) (metric (disjoint_regularPart A) g)
          (isOriented_atlas (disjoint_regularPart A) ho) (fun p => p.convex_domain)
            (oneForm A _ (disjoint_regularPart A) b) p =
          formMap (R p) (U p).symm (toForm g hA b (p : M)) := by
  have hi := isIsometry_toRegular (I := I) g ho hA
  choose R hR hR' using fun z : regularPart A => hi.exists_turn z (mem_univ z)
  let U (z : regularPart A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    quaternionTurn (turnTo g ho P z (lift (toRegular A z).1))
  refine ⟨U, R, InstantonKnot.QuaternionBundle.isBundleMap_of_forall hi.isPositive
    (fun z => quaternionTurn_mul _) (fun z _ => hR' z) fun φ z _ hφ => ?_, fun b hb z => ?_⟩
  · set e := sheetAt (toRegular A z)
    have hz : z ∈ ((toRegular A).toOpenPartialHomeomorph.trans e).source :=
      ⟨mem_univ z, mem_source_sheetAt _⟩
    have h1 := isBundleMap_sheet g ho hA hB (isSheet_sheetAt (toRegular A z)) hR hR'
    obtain ⟨h2, h3⟩ := isSmoothAt_sheetAt g ho hA hB hφ
    set χ : Over A → ℍ[ℝ] := fun u => quaternionTurn (rotation P (base u) (lift (proj u)))
      (φ (e.symm u))
    have h4 : (fun w => (U w).symm (φ (toRegular A w))) =ᶠ[𝓝 z] fun w =>
        (quaternionTurn (turnTo g ho P w (e (toRegular A w)))).symm (χ (e (toRegular A w))) := by
      filter_upwards [((toRegular A).toOpenPartialHomeomorph.trans e).open_source.mem_nhds hz]
        with w hw
      rw [LinearIsometryEquiv.eq_symm_apply, ← quaternionTurn_turnTo g ho P
        (isSheet_sheetAt (toRegular A z) _ hw.2), LinearIsometryEquiv.apply_symm_apply]
      exact congrArg (fun x => quaternionTurn _ (φ x)) (e.left_inv hw.2).symm
    refine ⟨(h1.isSmoothAt_comp hz h2).congr_of_eventuallyEq h4, fun i => ?_⟩
    refine (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h4 i).trans
      ((h1.deriv_comp i hz h2.isDiffAt).trans ?_)
    have h5 : e (toRegular A z) = lift (toRegular A z).1 := sheetAt_self _
    have h6 : R z * InvariantMetric.spin (isIsometry_move g ho hA) (base (e (toRegular A z)))
        (e (toRegular A z)) = R z := by
      rw [h5, InvariantMetric.spin_base_lift, mul_one]
    have h7 (c : ℍ[ℝ]) : ⁅(0 : ℍ[ℝ]), c⁆ = 0 := by simp [Ring.lie_def]
    refine (sub_eq_self.2 (h7 _)).trans ?_
    exact (congrArg (fun u => (quaternionTurn (turnTo g ho P z u)).symm _) h5).trans
      (congrArg (U z).symm (Finset.sum_congr rfl fun l _ =>
        congrArg₂ (· • ·) (congrFun (congrFun h6 i) l) (h3 l)))
  · set e := sheetAt (toRegular A z)
    have hz : z ∈ ((toRegular A).toOpenPartialHomeomorph.trans e).source :=
      ⟨mem_univ z, mem_source_sheetAt _⟩
    have h1 := isBundleMap_sheet g ho hA hB (isSheet_sheetAt (toRegular A z)) hR hR'
    obtain ⟨x, V, ψ, h, hx, hxz, hh, hc⟩ :=
      exists_isChartMap g ho hA P (isSheet_sheetAt (toRegular A z)) hz.2 rfl
    have h2 := hc.toForm_eq hxz ((h1.contMDiffAt hz).mdifferentiableAt (by simp))
      (isConnection_oneForm (disjoint_regularPart A) hB) (isOneForm_oneForm _ hb)
        (isConnection_overForm hB) (isOneForm_overForm hb) (fun μ => ?_)
          fun i => h1.mfderiv_frame i hz
    · have h3 : e (toRegular A z) = lift (toRegular A z).1 := sheetAt_self _
      rw [h3, InvariantMetric.spin_base_lift, mul_one] at h2
      exact h2
    · have h3 := hh.mul_oneForm hb hx μ
      rw [← oneForm_apply (disjoint_regularPart A) b hc.mem] at h3
      exact h3

end FurtherProofs.Orbifold.Official
