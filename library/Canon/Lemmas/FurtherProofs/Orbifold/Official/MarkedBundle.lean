/-
Marked connections from lifts over the orbifold of a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameSections
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OfBundle

/-!
# Marked connections from lifts over the orbifold

A bundle of quaternion algebras over the orbifold of a bifold, with a lift to the unit quaternions
off the singular set and a marking curve, is the bundle of a marked connection.  Its frames and its
lift may be prescribed in some of the charts.

## Main definition

* `FurtherProofs.Orbifold.Official.IsFramedBy c F O p W s`: the marked connection in frames.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isFramedBy`: the marked connection.
-/

open scoped Manifold Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.Marking (exists_continuousOn_lifts)
open FurtherProofs.InstantonKnot.Official (imTurn_quaternionTurn isRotation_of_lifts
  quaternionTurn_mul_apply quaternionTurn_of_lifts)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} {κ : Type*}

/-- The bundle of the marked connection `c` has the frames `W` in the charts, in which the fibres of
the bundle `F` over the orbifold are read, and the frames `s` of its lift are continuous multiples
of those of the lift `p` of `F`. -/
structure IsFramedBy (c : MarkedConnection A U w) (F : QuaternionBundle T)
    (O : κ → Set (Bifold A)) (p : κ → Bifold A → ℍ[ℝ]) (W : FrameZeroForm A)
    (s : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]) : Prop where
  isChartFrame (i : A.Index) : IsChartFrame F i (W i)
  transition_eq : c.bundle.transition = fun i j x y => W j y * star (W i x)
  liftsRotation {P} : P ∈ c.spin.pieces → ∀ x ∈ P.2, LiftsRotation (s P x) (W P.1 x)
  lift_eq {P Q} : P ∈ c.spin.pieces → Q ∈ c.spin.pieces → ∀ x ∈ P.2, ∀ y ∈ Q.2,
    A.chart P.1 x = A.chart Q.1 y → c.spin.lift P Q x y = s Q y * star (s P x)
  continuousOn {P} : P ∈ c.spin.pieces → ∀ k,
    ContinuousOn (fun x => s P x * p k (A.chart P.1 x)) {x ∈ P.2 | A.chart P.1 x ∈ O k}

variable {F : QuaternionBundle T} {O : κ → Set (Bifold A)} {p : κ → Bifold A → ℍ[ℝ]}
  {W : FrameZeroForm A} {V : Set M}

/-- The quaternions `σ` over the frame `W` on a piece of a chart are continuous multiples of the
frames `p` of a lift. -/
private structure IsFrameLift (O : κ → Set (Bifold A)) (p : κ → Bifold A → ℍ[ℝ])
    (W : FrameZeroForm A) (V : Set M) (P : A.Index × Set (Coord n)) (σ : Coord n → ℍ[ℝ]) :
    Prop where
  isOpen : IsOpen P.2
  isRegularPoint {x} : x ∈ P.2 → A.IsRegularPoint P.1 x
  mem {x} : x ∈ P.2 → A.chart P.1 x ∈ V
  liftsRotation {x} : x ∈ P.2 → LiftsRotation (σ x) (W P.1 x)
  continuousOn (k : κ) :
    ContinuousOn (fun x => σ x * p k (A.chart P.1 x)) {x ∈ P.2 | A.chart P.1 x ∈ O k}

private theorem inv_eq_star {q : ℍ[ℝ]} (h : ‖q‖ = 1) : q⁻¹ = star q :=
  inv_eq_of_mul_eq_one_left (unit_mul_star h).2

private theorem mul_mul_star_mul {a b c : ℍ[ℝ]} (h : ‖c‖ = 1) :
    a * c * star (b * c) = a * star b := by
  rw [star_mul, mul_assoc, ← mul_assoc c, (unit_mul_star h).1, one_mul]

/-- The points of a chart over a member of the cover are open. -/
private theorem isOpen_over (hF : F.IsUnitLift V O p) (i : A.Index) (k : κ) :
    IsOpen {y | A.IsRegularPoint i y ∧ A.chart i y ∈ O k} :=
  ((A.continuousOn_chart i).mono fun _ h => h.1).isOpen_inter_preimage
    (GaugeAnalysis.isOpen_isRegularPoint A i) (hF.isOpen k)

/-- Near each regular point there are such quaternions. -/
private theorem exists_isFrameLift (hW : ∀ i, IsChartFrame F i (W i)) (hF : F.IsUnitLift V O p)
    {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ V) :
    ∃ D σ, x ∈ D ∧ IsFrameLift O p W V (i, D) σ := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hF.iUnion_eq.symm ▸ hm : A.chart i x ∈ ⋃ k, O k)
  have hn (m : Bifold A) : ‖p k m‖ = 1 := (hF.isUnitFrame k).1 m
  have hu (m : Bifold A) : LiftsRotation (p k m) (conjTurn (p k m)) := liftsRotation_conjTurn (hn m)
  have hr (y : Coord n) : IsRotation (W i y * conjTurn (p k (A.chart i y))) :=
    isRotation_mul ((hW i).isRotation y) (isRotation_of_lifts (hu _))
  have hG : ContinuousOn (fun y => W i y * conjTurn (p k (A.chart i y)))
      {y | A.IsRegularPoint i y ∧ A.chart i y ∈ O k} := by
    refine continuousOn_clm_apply.2 fun v y hy => ContinuousAt.continuousWithinAt ?_
    refine (vecPartCLM.continuous.continuousAt.comp (((hW i).isSmoothAt_iff hy.1).1
      ((hF.isUnitFrame k).2 _ hy.2 (imQuaternion v))).continuousAt).congr (.of_forall fun z => ?_)
    refine .trans (congrArg vecPart ?_) (congrArg (· v) (imTurn_quaternionTurn (hr z)))
    refine .trans (congrArg _ ?_) (quaternionTurn_mul_apply ((hW i).isRotation z)
      (isRotation_of_lifts (hu _)) _).symm
    exact (congrArg _ (inv_eq_star (hn _))).trans
      (quaternionTurn_of_lifts (isRotation_of_lifts (hu _)) (hu _) _).symm
  obtain ⟨N, c, hN, hxN, hNO, hc, hc'⟩ :=
    exists_continuousOn_lifts (isOpen_over hF i k) hG (fun y _ => hr y) ⟨hx, hk⟩
  refine ⟨N, fun y => c y * star (p k (A.chart i y)), hxN, hN, fun hy => (hNO hy).1,
    fun hy => hF.iUnion_eq ▸ mem_iUnion.2 ⟨k, (hNO hy).2⟩, fun {y} hy => ?_, fun l => ?_⟩
  · have h1 := lifts_star (hu (A.chart i y))
    have h2 := lifts_mul (hc' y hy) h1.1
    rwa [mul_assoc, h1.2, mul_one] at h2
  · have h1 := (hF.continuousOn k l).comp ((A.continuousOn_chart i).mono fun y hy => (hNO hy.1).1.1)
      fun y (hy : y ∈ N ∩ A.chart i ⁻¹' O l) => ⟨(hNO hy.1).2, hy.2⟩
    exact ((hc.mono inter_subset_left).mul h1).congr fun y hy => (mul_assoc _ _ _).trans
      (congrArg (fun q => c y * (q * _)) (inv_eq_star (hn _)).symm)

variable {P : BifoldBundle A}

/-- **The lift** of the bundle in the frames, with given quaternions over some pieces. -/
private theorem exists_spinLift (hW : ∀ i, IsChartFrame F i (W i)) (hF : F.IsUnitLift V O p)
    (hVS : V ⊆ Sᶜ) (hP : P.transition = fun i j x y => W j y * star (W i x))
    {𝒬 : Set (A.Index × Set (Coord n))} {s₀ : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}
    (hQ : ∀ Q ∈ 𝒬, IsFrameLift O p W V Q (s₀ Q)) :
    ∃ (L : SpinLift P V) (s : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]),
      (∀ Q ∈ L.pieces, IsFrameLift O p W V Q (s Q)) ∧
        (L.lift = fun Q Q' x y => s Q' y * star (s Q x)) ∧ 𝒬 ⊆ L.pieces ∧ ∀ Q ∈ 𝒬, s Q = s₀ Q := by
  choose! s hs hs₀ using fun Q (h : ∃ σ, IsFrameLift O p W V Q σ) =>
    (show ∃ σ, IsFrameLift O p W V Q σ ∧ (Q ∈ 𝒬 → σ = s₀ Q) by
      by_cases h' : Q ∈ 𝒬
      · exact ⟨s₀ Q, hQ Q h', fun _ => rfl⟩
      · exact h.imp fun σ hσ => ⟨hσ, fun h'' => (h' h'').elim⟩)
  refine ⟨⟨{Q | ∃ σ, IsFrameLift O p W V Q σ}, fun Q ⟨σ, h⟩ => ⟨h.isOpen, fun x hx =>
    ⟨h.isRegularPoint hx, h.mem hx⟩⟩, fun m hm => ?_, fun Q Q' x y => s Q' y * star (s Q x),
    fun Q hQ Q' hQ' x hx y hy e => ?_, fun Q hQ Q' hQ' Q'' hQ'' x hx y hy z hz e e' => ?_,
    fun Q hQ Q' hQ' U ψ hψ r hr => ?_⟩, s, hs, rfl, fun Q hQ' => ⟨_, hQ Q hQ'⟩,
    fun Q hQ' => hs₀ Q ⟨_, hQ Q hQ'⟩ hQ'⟩
  · obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A (hVS hm)
    obtain ⟨D, σ, hxD, h⟩ := exists_isFrameLift hW hF hx hm
    exact ⟨(i, D), ⟨σ, h⟩, x, hxD, rfl⟩
  · rw [hP]
    exact lifts_mul ((hs Q' hQ').liftsRotation hy) (lifts_star ((hs Q hQ).liftsRotation hx)).1
  · rw [mul_assoc, ← mul_assoc (star _),
      (unit_mul_star ((hs Q' hQ').liftsRotation hy).1).2, one_mul]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hF.iUnion_eq.symm ▸ (hs Q hQ).mem hr.1.2 :
      A.chart Q.1 r ∈ ⋃ k, O k)
    set Z := {r ∈ U ∩ Q.2 | ψ r ∈ Q'.2} ∩ {y | A.IsRegularPoint Q.1 y ∧ A.chart Q.1 y ∈ O k}
    have h1 : ContinuousOn (fun r => s Q' (ψ r) * p k (A.chart Q'.1 (ψ r))) Z :=
      ((hs Q' hQ').continuousOn k).comp (hψ.2.2.2.1.continuousOn.mono fun y hy => hy.1.1.1)
        fun y hy => ⟨hy.1.2, (hψ.2.2.2.2 y hy.1.1.1).symm ▸ hy.2.2⟩
    have h2 : ContinuousOn (fun r => s Q r * p k (A.chart Q.1 r)) Z :=
      ((hs Q hQ).continuousOn k).mono fun y hy => ⟨hy.1.1.2, hy.2.2⟩
    have h3 : ContinuousOn (fun r => s Q' (ψ r) * star (s Q r)) Z :=
      (h1.mul h2.star).congr fun y hy => (mul_mul_star_mul ((hF.isUnitFrame k).1 _)).symm.trans
        (congrArg (fun q => s Q' (ψ y) * q * _) (congrArg (p k) (hψ.2.2.2.2 y hy.1.1.1).symm))
    exact (h3 r ⟨hr, (hs Q hQ).isRegularPoint hr.1.2, hk⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_over hF Q.1 k).mem_nhds
        ⟨(hs Q hQ).isRegularPoint hr.1.2, hk⟩))

omit [LindelofSpace M] [T2Space M] in
/-- Charts are open. -/
private theorem nhds_le_map_chart {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    𝓝 (A.chart i x) ≤ map (A.chart i) (𝓝 x) := by
  refine le_map fun U hU => ?_
  obtain ⟨T, hT, hTo, hxT⟩ := mem_nhds_iff.1 (inter_mem hU ((A.isOpen_domain i).mem_nhds hx))
  exact mem_of_superset ((A.isOpen_image i T hTo fun y hy => (hT hy).2).mem_nhds ⟨x, hxT, rfl⟩)
    (image_mono fun y hy => (hT hy).1)

/-- **The marking.**  A lift which extends over a point comes from a frame there. -/
private theorem not_isCompatible (hW : ∀ i, IsChartFrame F i (W i)) (hF : F.IsUnitLift V O p)
    (hP : P.transition = fun i j x y => W j y * star (W i x)) {L : SpinLift P V}
    {s : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}
    (hs : ∀ Q ∈ L.pieces, IsFrameLift O p W V Q (s Q))
    (hL : L.lift = fun Q Q' x y => s Q' y * star (s Q x)) (hVw : Disjoint V w) {m : M}
    (hm : F.IsOddAt O p m) {N : Set M} (hmN : m ∈ N) (L' : SpinLift P N) :
    ¬L.IsCompatible L' (N \ w) fun _ _ => 1 := by
  intro h
  obtain ⟨u, hu⟩ := isCompatible_iff.1 h
  obtain ⟨⟨i, D'⟩, hq, x, hx, rfl⟩ := L'.exists_piece m hmN
  have hqr := (L'.isOpen_piece _ hq).2
  obtain ⟨D, rfl, hxD, hDq⟩ := BifoldPart.exists_piece (O := ⊤) (hqr x hx).1 trivial
    ((L'.isOpen_piece _ hq).1.mem_nhds hx)
  let σ : M → Coord n := Function.invFunOn (A.chart D.index) D.domain
  have hσ {y} (hy : y ∈ D.domain) : σ (A.chart D.index y) = y :=
    D.injOn_chart.leftInvOn_invFunOn hy
  have key (m : M) : ∃ κ, LiftsRotation κ (W D.index (σ m)) ∧ ∀ Q ∈ L.pieces, ∀ y ∈ Q.2,
      A.chart Q.1 y = m → m ∈ A.chart D.index '' D.domain →
        u Q (D.index, D') y (σ m) * s Q y = κ := by
    by_cases h : m ∈ A.chart D.index '' D.domain ∩ V
    · obtain ⟨⟨x', hx', rfl⟩, hm'⟩ := h
      obtain ⟨Q, hQ, y, hy, e⟩ := L.exists_piece _ hm'
      rw [hσ hx']
      have h1 {Q} (hQ : Q ∈ L.pieces) {y} (hy : y ∈ Q.2) (e : A.chart Q.1 y = A.chart D.index x') :
          A.chart Q.1 y ∈ N \ w :=
        ⟨e ▸ (hqr _ (hDq hx')).2, hVw.notMem_of_mem_left ((hs Q hQ).mem hy)⟩
      refine ⟨u Q (D.index, D') y x' * s Q y, ?_, fun Q' hQ' y' hy' e' _ => ?_⟩
      · have h2 := lifts_mul (hu.liftsRotation hQ hq hy (hDq hx') e (h1 hQ hy e))
          ((hs Q hQ).liftsRotation hy)
        rwa [hP, mul_one, mul_assoc, ((hW Q.1).isRotation y).1, mul_one] at h2
      · have h2 := hu.mul_eq hQ hQ' hq hq hy hy' (hDq hx') (hDq hx') (e.trans e'.symm) e e
          (h1 hQ hy e)
        rw [lift_self L' hq (hDq hx'), one_mul, hL] at h2
        rw [← h2, mul_assoc, mul_assoc, (unit_mul_star ((hs Q hQ).liftsRotation hy).1).2, mul_one]
    · obtain ⟨κ, hκ⟩ := exists_lifts ((hW D.index).isRotation (σ m))
      exact ⟨κ, hκ, fun Q hQ y hy e hm' => (h ⟨hm', e ▸ (hs Q hQ).mem hy⟩).elim⟩
  choose κ hκ hκ' using key
  have hg : F.IsUnitFrame (A.chart D.index '' D.domain) fun m => star (κ m) := by
    refine ⟨fun m => (norm_star _).trans (hκ m).1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ q
    refine ((hW D.index).isSmoothAt_iff (D.isRegularPoint hy)).2
      ((contDiffAt_const (c := q)).congr_of_eventuallyEq ?_)
    filter_upwards [D.isOpen_domain.mem_nhds hy] with z hz
    have h1 := hκ (A.chart D.index z)
    rw [hσ hz] at h1
    have h2 := unit_mul_star h1.1
    rw [quaternionTurn_of_lifts ((hW D.index).isRotation z) h1, mul_assoc (star _),
      ← mul_assoc (κ _), h2.1, one_mul, mul_assoc,
      inv_mul_cancel₀ (right_ne_zero_of_mul_eq_one h2.1), mul_one]
  obtain ⟨k, hk⟩ := hm (A.chart D.index '' D.domain) (A.isOpen_image _ _ D.isOpen_domain fun y hy =>
    (D.isRegularPoint hy).1) (mem_image_of_mem _ hxD) (fun m => star (κ m)) hg
  refine hk fun m' hm' => ContinuousAt.continuousWithinAt ?_
  obtain ⟨hm', x', hx', rfl⟩ := hm'
  obtain ⟨Q, hQ, y, hy, e⟩ := L.exists_piece _ (hF.iUnion_eq ▸ mem_iUnion.2 ⟨k, hm'⟩ :
    A.chart D.index x' ∈ V)
  have hyr := (hs Q hQ).isRegularPoint hy
  obtain ⟨U, ψ, hU, hyU, hUd, hψy, hψm, hψ, hψc⟩ :=
    A.exists_lift Q.1 D.index y hyr.1 x' (D.isRegularPoint hx').1 e
  rw [← e] at hm' ⊢
  have h1 : ∀ᶠ z in 𝓝 y, z ∈ U ∧ z ∈ Q.2 ∧ ψ z ∈ D.domain ∧ A.chart Q.1 z ∈ O k := by
    filter_upwards [hU.mem_nhds hyU, (hs Q hQ).isOpen.mem_nhds hy,
      (hψ.continuousOn.continuousAt (hU.mem_nhds hyU)).eventually
        (D.isOpen_domain.mem_nhds (hψy ▸ hx')), (isOpen_over hF Q.1 k).mem_nhds ⟨hyr, hm'⟩]
      with z h1 h2 h3 h4 using ⟨h1, h2, h3, h4.2⟩
  have h2 := (hu.continuousOn hQ hq ⟨hU, hUd, hψm, hψ, hψc⟩).continuousAt (h1.mono fun z hz =>
    ⟨⟨hz.1, hz.2.1⟩, hDq hz.2.2.1, hψc z hz.1 ▸ (hqr _ (hDq hz.2.2.1)).2,
      hVw.notMem_of_mem_left ((hs Q hQ).mem hz.2.1)⟩)
  have h3 := ((hs Q hQ).continuousOn k).continuousAt (h1.mono fun z hz => ⟨hz.2.1, hz.2.2.2⟩)
  have h5 := nhds_le_map_chart hyr.1
  refine (tendsto_map'_iff.2 ((h2.mul h3).star.congr ?_)).mono_left h5
  filter_upwards [h1] with z hz
  have h4 := hκ' (A.chart Q.1 z) Q hQ z hz.2.1 rfl ⟨ψ z, hz.2.2.1, hψc z hz.1⟩
  rw [← hψc z hz.1, hσ hz.2.2.1, hψc z hz.1] at h4
  exact (congrArg star (mul_assoc _ _ _).symm).trans ((star_mul _ _).trans
    (congrArg₂ (fun a b => a * star b) (inv_eq_star ((hF.isUnitFrame k).1 _)).symm h4))

/-- **Marked connections** from lifts over the orbifold, with given frames in some charts. -/
theorem exists_isFramedBy {F : QuaternionBundle T} {O : κ → Set (Bifold A)}
    {p : κ → Bifold A → ℍ[ℝ]} (hA : ∀ i, Convex ℝ (A.domain i)) (ht : ∀ m ∈ S, F.IsTwistedAt m)
    (hF : F.IsUnitLift (U \ (S ∪ w) : Set M) O p) (hw : ∀ m ∈ (w ∩ U) \ S, F.IsOddAt O p m)
    (hd : ∀ m ∈ (w ∩ U) \ S, IsCodimTwoAt n (U \ S) w m) {J : Set A.Index} {W₀ : FrameZeroForm A}
    (hW₀ : ∀ i ∈ J, IsChartFrame F i (W₀ i))
    {𝒬 : Set (A.Index × Set (Coord n))} {s₀ : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}
    (hQ : ∀ P ∈ 𝒬, P.1 ∈ J ∧ IsOpen P.2 ∧
      (∀ x ∈ P.2, A.IsRegularPoint P.1 x ∧ A.chart P.1 x ∈ U \ (S ∪ w)) ∧
      (∀ x ∈ P.2, LiftsRotation (s₀ P x) (W₀ P.1 x)) ∧
      ∀ k, ContinuousOn (fun x => s₀ P x * p k (A.chart P.1 x)) {x ∈ P.2 | A.chart P.1 x ∈ O k}) :
    ∃ (c : MarkedConnection A U w) (W : FrameZeroForm A)
      (s : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]), IsFramedBy c F O p W s ∧
        (∀ i ∈ J, W i = W₀ i) ∧ 𝒬 ⊆ c.spin.pieces ∧ ∀ P ∈ 𝒬, ∀ x ∈ P.2, s P x = s₀ P x := by
  choose W hW hWJ using fun i => (show ∃ V, IsChartFrame F i V ∧ (i ∈ J → V = W₀ i) by
    by_cases h : i ∈ J
    · exact ⟨W₀ i, hW₀ i h, fun _ => rfl⟩
    · exact (exists_isChartFrame F (hA i)).imp fun V hV => ⟨hV, fun h' => (h h').elim⟩)
  obtain ⟨P, hP⟩ := exists_bifoldBundle_of_isChartFrame hW fun i x hx s hs hs1 hsx _ =>
    ht _ ((A.chart_mem_iff i x hx).2 fun h => hs1 (h s hs hsx))
  obtain ⟨B, hB⟩ := exists_isConnection_of_isChartFrame hW hP
  obtain ⟨L, s, hs, hL, hLQ, hsQ⟩ := exists_spinLift hW hF (fun m hm h => hm.2 (.inl h)) hP
    (𝒬 := 𝒬) (s₀ := s₀) fun Q hQ' => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hQ Q hQ'
      exact ⟨h2, fun hx => (h3 _ hx).1, fun hx => (h3 _ hx).2, fun {x} hx => hWJ _ h1 ▸ h4 x hx, h5⟩
  refine ⟨⟨P, B, hB, L, rfl, fun m hm => ⟨hd m hm, fun N _ hmN _ L' => not_isCompatible hW hF hP hs
    hL (disjoint_left.2 fun m hm h => hm.2 (.inr h)) (hw m hm) hmN L'⟩⟩, W, s,
    ⟨hW, hP, fun hQ x hx => (hs _ hQ).liftsRotation hx, fun {Q Q'} _ _ x _ y _ _ =>
      congrFun (congrFun (congrFun (congrFun hL Q) Q') x) y, fun hQ => (hs _ hQ).continuousOn⟩,
    hWJ, hLQ, fun Q hQ' x _ => congrFun (hsQ Q hQ') x⟩

end FurtherProofs.Orbifold.Official
