/-
The lift of a marked connection over the orbifold of its bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SectionValues

/-!
# The lift of a marked connection over the orbifold

The bundle of a marked connection is lifted to the unit quaternions off the singular set and the
marking curve.  So is the bundle of quaternion algebras over the orbifold.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isChartFrame_transition`: the frames of the charts.
* `FurtherProofs.Orbifold.Official.exists_isUnitLift`: the lift.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.InstantonKnot.Official (contDiff_imTurn exists_contDiff_quaternionTurn imTurn
  imTurn_quaternionTurn imTurn_trans isRotation_of_lifts quaternionTurn quaternionTurn_of_lifts
  quaternionTurn_star)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

/-- Near a point of a chart a function is continuous if it is so in the chart. -/
private theorem continuousAt_of_comp_chart {A : BifoldAtlas n I M S} {X : Type*}
    [TopologicalSpace X] {f : M → X} {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (h : ContinuousAt (fun r => f (A.chart i r)) x) : ContinuousAt f (A.chart i x) := by
  intro N hN
  obtain ⟨W, hW, hWo, hxW⟩ :=
    mem_nhds_iff.1 (inter_mem (h hN) ((A.isOpen_domain i).mem_nhds hx))
  exact mem_map.2 (mem_of_superset ((A.isOpen_image i W hWo fun r hr => (hW hr).2).mem_nhds
    ⟨x, hxW, rfl⟩) (image_subset_iff.2 fun r hr => (hW hr).1))

variable [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

section Chosen

variable {P : BifoldBundle A} {i j : A.Index} {x y : Coord n}

/-- The change of frames from the chosen point. -/
private def fromChosen (P : BifoldBundle A) (i : A.Index) (x : Coord n) : End3 :=
  P.transition (chosen i x).index i (chosen i x).coord x

private theorem isRotation_fromChosen (hx : A.IsRegularPoint i x) : IsRotation (fromChosen P i x) :=
  P.isRotation _ _ _ _ (isRegularPoint_chosen hx) hx (chart_chosen i x)

private theorem transition_mul_fromChosen (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (e : A.chart i x = A.chart j y) :
    P.transition i j x y * fromChosen P i x = fromChosen P j y := by
  have h1 : chosen j y = chosen i x := congrArg (lift (X := Bifold A)) e.symm
  rw [fromChosen, fromChosen, h1]
  exact P.transition_comp _ _ _ _ _ _ (isRegularPoint_chosen hx) hx hy (chart_chosen i x) e

private theorem rotation_base_eq {z : Over A} (hz : z ∈ (regular : Set (Over A))) :
    rotation P (base z) (lift (proj z)) = fromChosen P z.index z.coord := by
  rw [rotation_base P hz, fromChosen, chosen, chart_coord]

/-- A lift of the bundle is one of the changes of frames from the chosen points. -/
private theorem exists_lifts_fromChosen {R : Set M} (L : SpinLift P R) :
    ∃ s : A.Index × Set (Coord n) → Coord n → ℍ[ℝ],
      (∀ {p x}, p ∈ L.pieces → x ∈ p.2 → LiftsRotation (s p x) (fromChosen P p.1 x)) ∧
        ∀ {p q x y}, p ∈ L.pieces → q ∈ L.pieces → x ∈ p.2 → y ∈ q.2 →
          A.chart p.1 x = A.chart q.1 y → L.lift p q x y * s p x = s q y := by
  have hr {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) := (L.isOpen_piece p hp).2 x hx
  have h1 (m : M) : ∃ v : A.Index × Set (Coord n) → Coord n → ℍ[ℝ], ∀ p ∈ L.pieces, ∀ x ∈ p.2,
      A.chart p.1 x = m → LiftsRotation (v p x) (fromChosen P p.1 x) ∧
        ∀ q ∈ L.pieces, ∀ y ∈ q.2, A.chart q.1 y = m → L.lift p q x y * v p x = v q y := by
    by_cases hm : m ∈ R
    · obtain ⟨o, ho, z, hz, rfl⟩ := L.exists_piece m hm
      obtain ⟨u, hu⟩ := exists_lifts (isRotation_fromChosen (P := P) (hr ho hz).1)
      refine ⟨fun p x => L.lift o p z x * u, fun p hp x hx e => ⟨?_, fun q hq y hy e' => ?_⟩⟩
      · rw [← transition_mul_fromChosen (hr ho hz).1 (hr hp hx).1 e.symm]
        exact lifts_mul (L.liftsRotation o ho p hp z hz x hx e.symm) hu
      · beta_reduce
        rw [← mul_assoc, L.lift_comp o ho p hp q hq z hz x hx y hy e.symm (e.trans e'.symm)]
    · exact ⟨fun _ _ => 1, fun p hp x hx e => (hm (e ▸ (hr hp hx).2)).elim⟩
  choose v hv using h1
  refine ⟨fun p x => v (A.chart p.1 x) p x, fun hp hx => (hv _ _ hp _ hx rfl).1,
    fun hp hq hx hy e => ?_⟩
  beta_reduce
  rw [← e, (hv _ _ hp _ hx rfl).2 _ hq _ hy e.symm]

end Chosen

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- **The frames of the charts** of a bifold bundle are smooth frames of its bundle of quaternion
algebras. -/
theorem exists_isChartFrame_transition {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) : ∃ W : FrameZeroForm A,
      (∀ i, IsChartFrame (quaternionBundle g ho hA hB) i (W i)) ∧
        ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
          P.transition i j x y = W j y * star (W i x) := by
  classical
  let W (i : A.Index) (x : Coord n) : End3 :=
    if A.IsRegularPoint i x then fromChosen P i x else 1
  have hW {i x} (hx : A.IsRegularPoint i x) : W i x = fromChosen P i x := if_pos hx
  refine ⟨W, fun i => ⟨fun x => ?_, fun {j V ψ x k} h hx hk => ?_⟩, fun i j x y hx hy e => ?_⟩
  · by_cases hx : A.IsRegularPoint i x
    · exact hW hx ▸ isRotation_fromChosen hx
    · rw [show W i x = 1 from if_neg hx]
      exact FlatModel.isRotation_one
  · obtain ⟨c, hc⟩ := exists_isFrameChange P h
    let a (y : Coord n) : Over A := Over.mk j (ψ y)
    have ha : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ a V :=
      (Over.contMDiffOn_mk _).comp h.2.2.2.1.contMDiffOn h.2.2.1
    have hl := (overFrame g hA).mem_source_index (a x)
    set l := (overFrame g hA).index (a x)
    let F := quaternionBundle g ho hA hB
    -- the change from the gauge `k` to the frames of the charts
    have hR := isCovered_cover g ho hA hB l k
    set R := F.cover.readMap (overQuaternions g hA hB).toMetricBundle
      (.refl _) (fun y => quaternionTurn (rotation P (base y) (lift (proj y)))) l k
    have hRk (z : Over A) : imTurn (R z) * imTurn (F.cover.turn k z) =
        rotation P (base z) (lift (proj z)) := by
      rw [← imTurn_quaternionTurn (isRotation_rotation_base P z)]
      refine (imTurn_trans (F.turn_mul k z)).symm.trans (congrArg _ (ContinuousLinearMap.ext
        fun p => (congrArg (fun T : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => T _)
          (turn_overQuaternions g hA hB l z)).trans ?_))
      exact congrArg (quaternionTurn _) ((F.cover.turn k z).symm_apply_apply p)
    refine ⟨V ∩ a ⁻¹' ((overFrame g hA).source l ∩ (metricFrame g ho hA).cover.source k),
      fun y => star (c y) * imTurn (R (a y)), ha.continuousOn.isOpen_inter_preimage h.1
        (((overFrame g hA).isOpen_source l).inter ((metricFrame g ho hA).cover.isOpen_source k)),
      ⟨hx, hl, hk⟩, fun y hy => ?_, fun y hy => ?_⟩
    · have h1 := (hR (a y) (mem_univ _) hy.2.1 hy.2.2).comp y (ha.contMDiffAt (h.1.mem_nhds hy.1))
      exact ((contDiff_star.contDiffAt.comp y (hc.contDiffOn.contDiffAt
        (h.1.mem_nhds hy.1))).clm_comp
          (contDiff_imTurn.contDiffAt.comp y h1.contDiffAt)).contDiffWithinAt
    · have h1 : A.IsRegularPoint i y := ⟨h.2.1 hy.1.1, hy.2⟩
      have h2 : A.IsRegularPoint j (ψ y) :=
        ⟨h.2.2.1 hy.1.1, (isFree_iff_of_isLift h hy.1.1).2 hy.2⟩
      have h3 : A.chart i y = A.chart j (ψ y) := (h.2.2.2.2 y hy.1.1).symm
      have h4 := rotation_base_eq (P := P) (z := a y) (mem_regular_iff.2 (by
        rw [Over.index_mk, Over.coord_mk h2.1]
        exact h2.2))
      rw [Over.index_mk, Over.coord_mk h2.1, ← transition_mul_fromChosen h1 h2 h3] at h4
      show star (c y) * _ * imTurn (F.cover.turn k (a y)) = W i y
      rw [hc.apply_eq hy.1.1 hy.2, mul_assoc, hRk, h4, hW h1, ← mul_assoc,
        (P.isRotation _ _ _ _ h1 h2 h3).1, one_mul]
  · rw [hW hx, hW hy, ← transition_mul_fromChosen hx hy e, mul_assoc,
      mul_star_of_isRotation (isRotation_fromChosen hx), mul_one]

section Sections

variable {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)

/-- A section is smooth at the regular points near which its values in a chart are. -/
private theorem isSmoothAt_of_contDiffOn {f : Bifold A → ℍ[ℝ]} {i : A.Index} {D : Set (Coord n)}
    (hD : IsOpen D) (hr : ∀ x ∈ D, A.IsRegularPoint i x)
    (hf : ContDiffOn ℝ ∞ (sectionValue P f i) D) {x : Coord n} (hx : x ∈ D) :
    (quaternionBundle g ho hA hB).IsSmoothAt f (A.chart i x) := by
  have hV : IsOpen (A.chart i '' D) := A.isOpen_image i D hD fun x hx => (hr x hx).1
  obtain ⟨F, hF⟩ := exists_isSmoothAt_of_sectionValue g ho hA hB (f := f)
    (D := {p : Bifold A | (lift p : Over A) ∈ regular}) (V := A.chart i '' D)
    (dense_regular.mono fun y hy => lift_mem_regular_iff.2 hy)
    (fun y hy => lift_mem_regular_iff.1 hy) hV (by
      rintro _ ⟨x, hx, rfl⟩
      set z := chosen i x
      obtain ⟨U, ψ, t, H, hz, hψ⟩ :=
        exists_isFrameChange_point P z.coord_mem (hr x hx).1 (chart_chosen i x)
      obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
      have hU := H.isLift.1.mem_nhds hz
      have h1 : ContDiffAt ℝ ∞ (fun r => Λ (star (t r)) (sectionValue P f i (ψ r))) z.coord :=
        (hΛ.contDiffAt.comp _ (contDiff_star.contDiffAt.comp _
          (H.contDiffOn.contDiffAt hU))).clm_apply
            ((hψ ▸ hf.contDiffAt (hD.mem_nhds hx)).comp _ (H.contDiffAt hz))
      refine ⟨_, h1.contMDiffAt.comp z Over.contMDiff_coord.contMDiffAt, ?_⟩
      filter_upwards [(Over.isOpen_index_eq z.index).mem_nhds rfl,
        Over.contMDiff_coord.continuous.continuousAt.preimage_mem_nhds (inter_mem hU
          ((H.contDiffAt hz).continuousAt.preimage_mem_nhds (hψ ▸ hD.mem_nhds hx)))]
        with y (hy : y.index = z.index) ⟨(hyU : y.coord ∈ U), (hyD : ψ y.coord ∈ D)⟩ hr'
      have h2 : A.IsRegularPoint y.index y.coord :=
        ⟨y.coord_mem, mem_regular_iff.1 (lift_mem_regular_iff.1 hr')⟩
      have h3 := H.apply_eq hyU (hy ▸ h2.2)
      rw [← hy] at h3
      have h4 : A.chart y.index y.coord = A.chart i (ψ y.coord) :=
        hy ▸ (H.isLift.2.2.2.2 _ hyU).symm
      rw [Function.comp_apply, ← turn_sectionValue h2 (hr _ hyD) h4, ← h3,
        hΛ' _ (isRotation_star (H.isRotation hyU)), quaternionTurn_star (H.isRotation hyU)]
      exact LinearIsometryEquiv.symm_apply_apply _ _)
  refine (hF _ ⟨x, hx, rfl⟩).1.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds ⟨x, hx, rfl⟩] with p hp
  refine ((hF p hp).2 ?_).symm
  obtain ⟨y, hy, rfl⟩ := hp
  exact mem_regular_iff.2 (isRegularPoint_chosen (hr y hy)).2

/-- **Frames by unit quaternions** are frames of the bifold bundle. -/
private theorem isFrameOver_conjTurn {N : Set (Bifold A)} {p : Bifold A → ℍ[ℝ]}
    (hp : (quaternionBundle g ho hA hB).IsUnitFrame N p) :
    IsFrameOver P N fun i x => fromChosen P i x * conjTurn (p (A.chart i x)) := by
  refine ⟨fun {i x} hx _ => isRotation_mul (isRotation_fromChosen hx) (isRotation_of_lifts
    (liftsRotation_conjTurn (hp.1 _))), fun {i j x y} hx hy e _ => ?_, fun i x hx => ?_⟩
  · rw [← mul_assoc, transition_mul_fromChosen hx hy e, e]
  · refine ContinuousAt.continuousWithinAt (continuousAt_clm_apply.2 fun v => ?_)
    obtain ⟨G, hG, he⟩ := exists_contDiffAt_sectionValue g ho hA hB hx.1.1
      (hp.2 _ hx.2 (imQuaternion v))
    refine (vecPartCLM.continuous.continuousAt.comp hG.continuousAt).congr ?_
    filter_upwards [he, (GaugeAnalysis.isOpen_isRegularPoint A i).mem_nhds hx.1] with r h1 h2
    obtain ⟨u, hu⟩ := exists_lifts (isRotation_fromChosen (P := P) h2)
    have h3 := liftsRotation_conjTurn (hp.1 (A.chart i r))
    have h4 : G r = imQuaternion (fromChosen P i r (conjTurn (p (A.chart i r)) v)) := by
      rw [← h1 h2.2, hu.2, h3.2, ← inv_eq_of_mul_eq_one_right (unit_mul_star h3.1).1]
      exact quaternionTurn_of_lifts (isRotation_fromChosen h2) hu _
    exact imQuaternion_injective ((imQuaternion_vecPart (h4 ▸ rfl)).trans h4)

end Sections

/-- **The lift of a marked connection** over the orbifold. -/
theorem exists_isUnitLift (hU : IsOpen U) (hS : IsClosed S) (c : MarkedConnection A U w) :
    ∃ (κ : Type) (O : κ → Set (Bifold A)) (p : κ → Bifold A → ℍ[ℝ]),
      (quaternionBundle g ho hA c.isConnection).IsUnitLift (U \ (S ∪ w) : Set M) O p ∧
        ∀ m ∈ (w ∩ U) \ S, (quaternionBundle g ho hA c.isConnection).IsOddAt O p m := by
  classical
  set L := c.spin
  obtain ⟨s, hs, hss⟩ := exists_lifts_fromChosen L
  have hr {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) := (L.isOpen_piece p hp).2 x hx
  -- the parts of the pieces on which the charts are injective
  let κ := {k : (A.Index × Set (Coord n)) × Set (Coord n) //
    k.1 ∈ L.pieces ∧ IsOpen k.2 ∧ k.2 ⊆ k.1.2 ∧ InjOn (A.chart k.1.1) k.2}
  have hκ {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) : ∃ k : κ, k.1.1 = p ∧ x ∈ k.1.2 := by
    obtain ⟨a, ha, hxa, hap⟩ := BifoldPart.exists_piece (O := ⊤) (hr hp hx).1 (mem_univ _)
      ((L.isOpen_piece p hp).1.mem_nhds hx)
    exact ⟨⟨(p, a.domain), hp, a.isOpen_domain, hap, ha ▸ a.injOn_chart⟩, rfl, hxa⟩
  have hrk (k : κ) {x} (hx : x ∈ k.1.2) : A.IsRegularPoint k.1.1.1 x :=
    (hr k.2.1 (k.2.2.2.1 hx)).1
  have hsk (k : κ) {x} (hx : x ∈ k.1.2) := hs k.2.1 (k.2.2.2.1 hx)
  let O (k : κ) : Set (Bifold A) := A.chart k.1.1.1 '' k.1.2
  have hO (k : κ) : IsOpen (O k) := A.isOpen_image _ _ k.2.2.1 fun x hx => (hrk k hx).1
  let p (k : κ) (m : Bifold A) : ℍ[ℝ] := if m ∈ O k then
    star (s k.1.1 (Function.invFunOn (A.chart k.1.1.1) k.1.2 m)) else 1
  have hp (k : κ) {x} (hx : x ∈ k.1.2) : p k (A.chart k.1.1.1 x) = star (s k.1.1 x) :=
    (if_pos ⟨x, hx, rfl⟩).trans
      (congrArg (fun x => star (s k.1.1 x)) (k.2.2.2.2.leftInvOn_invFunOn hx))
  have hp' (k : κ) {x} (hx : x ∈ k.1.2) : (p k (A.chart k.1.1.1 x))⁻¹ = s k.1.1 x := by
    rw [hp k hx, inv_eq_of_mul_eq_one_right (unit_mul_star (hsk k hx).1).2]
  refine ⟨κ, O, p, ⟨hO, ?_, fun k => ⟨fun m => ?_, ?_⟩, fun k l => ?_⟩,
    fun m hm N hN hmN p' hp'' => ?_⟩
  · refine subset_antisymm (iUnion_subset fun k => ?_) fun m hm => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hr k.2.1 (k.2.2.2.1 hx)).2
    · obtain ⟨q, hq, x, hx, rfl⟩ := L.exists_piece m hm
      obtain ⟨k, rfl, hk⟩ := hκ hq hx
      exact mem_iUnion.2 ⟨k, x, hk, rfl⟩
  · by_cases hm : m ∈ O k
    · obtain ⟨x, hx, rfl⟩ := hm
      rw [hp k hx, norm_star, (hsk k hx).1]
    · rw [show p k m = 1 from if_neg hm, norm_one]
  · rintro _ ⟨x, hx, rfl⟩ q
    refine isSmoothAt_of_contDiffOn g ho hA c.isConnection k.2.2.1 (fun y hy => hrk k hy)
      (contDiffOn_const (c := q) |>.congr fun y hy => ?_) hx
    have h1 := (unit_mul_star (hsk k hy).1).1
    refine (quaternionTurn_of_lifts (isRotation_fromChosen (hrk k hy)) (hsk k hy) _).trans ?_
    beta_reduce
    rw [hp' k hy, hp k hy, mul_assoc, mul_assoc, h1, mul_one, ← mul_assoc, h1, one_mul]
  · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    refine (continuousAt_of_comp_chart (hrk k hx).1 ?_).continuousWithinAt
    obtain ⟨V, ψ, hV, hxV, hVd, hψ, hm, hψs, hc⟩ :=
      A.exists_lift k.1.1.1 l.1.1.1 x (hrk k hx).1 y (hrk l hy).1 e.symm
    have h1 : ∀ᶠ r in 𝓝 x, r ∈ V ∧ r ∈ k.1.2 ∧ ψ r ∈ l.1.2 := by
      filter_upwards [hV.mem_nhds hxV, k.2.2.1.mem_nhds hx,
        (hψs.continuousOn.continuousAt (hV.mem_nhds hxV)).preimage_mem_nhds
          (hψ ▸ l.2.2.1.mem_nhds hy)] with r h1 h2 h3 using ⟨h1, h2, h3⟩
    have h2 := ((L.continuousOn_lift k.1.1 k.2.1 l.1.1 l.2.1 V ψ ⟨hV, hVd, hm, hψs, hc⟩ x
      ⟨⟨hxV, k.2.2.2.1 hx⟩, hψ ▸ l.2.2.2.1 hy⟩).continuousAt (h1.mono fun r hr =>
        ⟨⟨hr.1, k.2.2.2.1 hr.2.1⟩, l.2.2.2.1 hr.2.2⟩)).star
    refine h2.congr (h1.mono fun r ⟨h3, h4, h5⟩ => ?_)
    beta_reduce
    rw [hp' k h4, ← hc r h3, hp l h5, ← hss k.2.1 l.2.1 (k.2.2.2.1 h4) (l.2.2.2.1 h5)
      (hc r h3).symm, star_mul, ← mul_assoc, (unit_mul_star (hsk k h4).1).1, one_mul]
  · by_contra! hc
    refine ((isFrameOver_conjTurn g ho hA c.isConnection hp'').mono
      inter_subset_left).not_isLiftedFrame c.isMarking hm (hN.inter (hU.sdiff hS))
        ⟨hmN, hm.1.2, hm.2⟩ inter_subset_right (s := fun q x => s q x * p' (A.chart q.1 x))
      ⟨fun {q x} hq hx _ => lifts_mul (hs hq hx) (liftsRotation_conjTurn (hp''.1 _)),
        fun {q q' x y} hq hq' hx hy e _ => ?_, fun {q} hq x hx => ?_⟩
    · rw [← mul_assoc, hss hq hq' hx hy e, e]
    · obtain ⟨k, rfl, hxk⟩ := hκ hq hx.1
      have h1 := ((hc k).continuousAt (((hO k).inter hN).mem_nhds
        ⟨⟨x, hxk, rfl⟩, hx.2.1.1⟩)).comp ((A.continuousOn_chart k.1.1.1).continuousAt
          ((A.isOpen_domain _).mem_nhds (hrk k hxk).1))
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [k.2.2.1.mem_nhds hxk] with r hr using congrArg (· * _) (hp' k hr)

end FurtherProofs.Orbifold.Official
