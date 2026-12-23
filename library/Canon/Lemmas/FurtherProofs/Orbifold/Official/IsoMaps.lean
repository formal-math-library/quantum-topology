/-
Isomorphisms of bifold bundles over open sets and of their bundles of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ImTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BundleIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoOver

/-!
# Isomorphisms over open sets

Over an open set of a bifold the isomorphisms of two bifold bundles are those of the bundles of
quaternion algebras.  At the singular points they are smooth in the frames of the charts.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isIsoOver_of_isFree`: isomorphisms which are given at
  the regular points.
* `FurtherProofs.Orbifold.Official.isCovered_over_iff`: isomorphisms over the charts.
* `FurtherProofs.Orbifold.Official.exists_isIsoOver`: isomorphisms of the bundles of quaternion
  algebras are given by rotations of the frames.
* `FurtherProofs.Orbifold.Official.exists_isBundleIso`: isomorphisms over the whole bifold.
* `FurtherProofs.Orbifold.Official.IsIsoOver.exists_isCoveredLift`: rotations of the frames give
  isomorphisms of the bundles of quaternion algebras.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (contDiff_imTurn exists_contDiff_quaternionTurn imTurn
  imTurn_quaternionTurn imTurn_trans isRotation_imTurn quaternionTurn quaternionTurn_imTurn
  quaternionTurn_mul quaternionTurn_mul_apply quaternionTurn_star)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- A map which is smooth up to the singular points near each point is smooth. -/
private theorem exists_contDiffOn_of_isFree {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : Finset (Fin n)} {D : Set (Coord n)} (f : Coord n → F)
    (h : ∀ x ∈ D, ∃ g, ContDiffAt ℝ ∞ g x ∧ ∀ᶠ y in 𝓝 x, IsFree T y → f y = g y) :
    ∃ F, ContDiffOn ℝ ∞ F D ∧ ∀ x ∈ D, IsFree T x → F x = f x := by
  have h1 {x : Coord n} {g : Coord n → F} (hg : ContinuousAt g x)
      (h : ∀ᶠ y in 𝓝 x, IsFree T y → f y = g y) : limUnder (𝓝[{y | IsFree T y}] x) f = g x := by
    have := neBot_isFree T x
    refine ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).limUnder_eq
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with y hy hy' using (hy' hy).symm
  refine ⟨fun x => limUnder (𝓝[{y | IsFree T y}] x) f, fun x hx => ?_, fun x hx hf => ?_⟩
  · obtain ⟨g, hg, hfg⟩ := h x hx
    refine (hg.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hfg.eventually_nhds, (hg.of_le (m := 1) (by simp)).eventually (by simp)]
      with y hy hgy using h1 hgy.continuousAt hy
  · obtain ⟨g, hg, hfg⟩ := h x hx
    exact (h1 hg.continuousAt hfg).trans (hfg.self_of_nhds hf).symm

/-- The rotation of an automorphism in other frames. -/
private theorem imTurn_frames {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q)
    {a b : End3} (ha : IsRotation a) (hb : IsRotation b) :
    imTurn (((quaternionTurn b).symm.trans U).trans (quaternionTurn a)) =
      a * imTurn U * star b := by
  have h1 := Marking.isRotation_iff_isRot.2 (Marking.isRotation_iff_isRot.1 hb).star_isRot
  rw [← quaternionTurn_star hb, imTurn_trans fun p q => ?_, imTurn_trans (quaternionTurn_mul _),
    imTurn_quaternionTurn ha, imTurn_quaternionTurn h1, mul_assoc]
  exact (congrArg U (quaternionTurn_mul _ p q)).trans (hU _ _)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

omit [LindelofSpace M] [T2Space M] in
/-- **Rotations of the frames at the regular points** over an open set are an isomorphism if they
are smooth up to the singular points and commute with the changes of frames. -/
theorem exists_isIsoOver_of_isFree {P Q : BifoldBundle A} {O : Set M} (hO : IsOpen O)
    {θ : FrameZeroForm A} (hs : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O →
      ∃ g, ContDiffAt ℝ ∞ g x ∧ ∀ᶠ y in 𝓝 x, IsFree (A.axes i) y → θ i y = g y)
    (hr : ∀ {i x}, A.IsRegularPoint i x → A.chart i x ∈ O → IsRotation (θ i x))
    (he : ∀ {i l x y}, A.IsRegularPoint i x → A.IsRegularPoint l y → A.chart i x = A.chart l y →
      A.chart i x ∈ O → Q.transition i l x y * θ i x = θ l y * P.transition i l x y) :
    ∃ τ, IsIsoOver P Q O τ ∧ ∀ {i x}, A.IsRegularPoint i x → A.chart i x ∈ O → τ i x = θ i x := by
  have h1 (i : A.Index) := exists_contDiffOn_of_isFree (T := A.axes i)
    (D := A.domain i ∩ A.chart i ⁻¹' O) (θ i) fun x hx => hs i x hx.1 hx.2
  choose τ hτ hτf using h1
  have h2 (i : A.Index) := isOpen_inter_preimage_chart A i hO
  have h3 {i x} (hx : A.IsRegularPoint i x) (hxO : A.chart i x ∈ O) : τ i x = θ i x :=
    hτf i x ⟨hx.1, hxO⟩ hx.2
  refine ⟨τ, ⟨hτ, fun {i x} hx hxO => ?_, fun {i l x y} hx hy e hxO => ?_⟩, h3⟩
  · have h4 := (hτ i).continuousOn
    have h5 {r} (hr' : r ∈ A.domain i ∩ A.chart i ⁻¹' O) (hf : IsFree (A.axes i) r) :
        IsRotation (τ i r) := h3 ⟨hr'.1, hf⟩ hr'.2 ▸ hr ⟨hr'.1, hf⟩ hr'.2
    exact ⟨eqOn_of_isFree (h2 i) ((contDiff_star.continuous.comp_continuousOn h4).mul h4)
      continuousOn_const (fun r hr hf => (h5 hr hf).1) ⟨hx, hxO⟩,
        eqOn_of_isFree (h2 i) (ContinuousLinearMap.continuous_det.comp_continuousOn h4)
          continuousOn_const (fun r hr hf => (h5 hr hf).2) ⟨hx, hxO⟩⟩
  · rw [h3 hx hxO, h3 hy (e ▸ hxO), he hx hy e hxO]

/-- A smooth map to the manifold over the bifold, over a chart, is a change of charts with a change
of frames. -/
private theorem exists_isFrameChange_over (P : BifoldBundle A) {i : A.Index} {U : Set (Coord n)}
    (hU : IsOpen U) (hUd : U ⊆ A.domain i) {a : Coord n → Over A}
    (ha : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ a U)
    (hp : ∀ x ∈ U, (proj (a x) : Bifold A) = A.chart i x) {x : Coord n} (hx : x ∈ U) :
    ∃ V h, IsFrameChange P i (a x).index V (fun y => (a y).coord) h ∧ x ∈ V ∧
      ∀ y ∈ V, (a y).index = (a x).index := by
  have hl : A.IsLift i (a x).index (U ∩ a ⁻¹' {z : Over A | z.index = (a x).index})
      fun y => (a y).coord := by
    refine ⟨ha.continuousOn.isOpen_inter_preimage hU (Over.isOpen_index_eq _),
      inter_subset_left.trans hUd, fun y hy => ?_, (Over.contMDiff_coord.comp_contMDiffOn
        (ha.mono inter_subset_left)).contDiffOn, fun y hy => ?_⟩
    · exact (show (a y).index = (a x).index from hy.2) ▸ (a y).coord_mem
    · rw [← hp y hy.1, ← chart_coord, show (a y).index = (a x).index from hy.2]
  obtain ⟨h, H⟩ := exists_isFrameChange P hl
  exact ⟨_, h, H, ⟨hx, rfl⟩, fun y hy => hy.2⟩

/-- The change of frames from the chosen point. -/
theorem rotation_base (P : BifoldBundle A) {y : Over A}
    (hy : y ∈ (regular : Set (Over A))) : rotation P (base y) (lift (proj y)) =
      P.transition (Over.index (lift (proj y) : Over A)) y.index
        (Over.coord (lift (proj y) : Over A)) y.coord := by
  obtain ⟨U, ψ, h, H, hU, hψ, hr, -⟩ :=
    exists_isFrameChange_move P (lift_mem_source y) (move_base y)
  rw [← hr, ← hψ]
  exact H.apply_eq hU (mem_regular_iff.1 (lift_mem_regular_iff.2 hy))

section Fibres

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {P Q : BifoldBundle A} {B B' : FrameOneForm A} (hB : P.IsConnection B) (hB' : Q.IsConnection B')

/-- On the manifolds over the bifold isomorphisms of bundles are smooth maps, also for two
atlases. -/
theorem isCovered_over_iff {A' : BifoldAtlas n I M S} (g' : BifoldMetric A')
    (hA' : ∀ i, Convex ℝ (A'.domain i)) {Q : BifoldBundle A'} {B' : FrameOneForm A'}
    (hB' : Q.IsConnection B') {e : OpenPartialHomeomorph (Over A) (Over A')}
    {W : Over A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} :
    (overQuaternions g hA hB).IsCovered (overQuaternions g' hA' hB').toMetricBundle e W ↔
      ∀ y ∈ e.source, ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
        (fun y => (W y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) y := by
  have h1 (k : (overFrame g' hA').Index) (l : (overFrame g hA).Index) :
      (overQuaternions g hA hB).readMap (overQuaternions g' hA' hB').toMetricBundle e W k l =
        fun y => (W y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := by
    funext y
    unfold InstantonKnot.MetricBundle.readMap
    rw [turn_overQuaternions, turn_overQuaternions]
    rfl
  refine ⟨fun h y hy => ?_, fun h k l y hy _ _ => (h1 k l).symm ▸ h y hy⟩
  rw [← h1 ((overFrame g' hA').index (e y)) ((overFrame g hA).index y)]
  exact h _ _ y hy ((overFrame g' hA').mem_source_index _) ((overFrame g hA).mem_source_index y)

/-- The change of frames from the fibre of the bundle over the orbifold. -/
private def fromBase (P : BifoldBundle A) (y : Over A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (rotation P (base y) (lift (proj y)))

/-- Isomorphisms of the bundles over the orbifold in the frames of the charts. -/
private theorem contMDiffAt_fromBase {e : OpenPartialHomeomorph (Over A) (Over A)}
    (he : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ e e.source) {W : Over A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hW : (quaternionBundle g ho hA hB).cover.IsCovered (quaternionBundle g ho hA hB').cover e W)
    {y : Over A} (hy : y ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun y =>
      (((fromBase P y).symm.trans (W y)).trans (fromBase Q (e y)) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) y := by
  have h1 := (isInvariant_overQuaternions g ho hA hB).isBundleMap fun _ _ => quaternionTurn_mul _
  have h2 := (isInvariant_overQuaternions g ho hA hB').isBundleMap fun _ _ => quaternionTurn_mul _
  have h3 := ((h1.isCovered.symm h1.contMDiffOn_symm).trans hW h1.contMDiffOn_symm).trans
    h2.isCovered ?_
  · exact (isCovered_over_iff g hA hB g hA hB').1 h3 y ⟨⟨mem_univ y, hy⟩, mem_univ _⟩
  · exact he.comp contMDiffOn_id fun z hz => hz.2

/-- The rotations between the frames of two bundles which belong to isomorphisms of the fibres. -/
private def frameTurn (P Q : BifoldBundle A) (V : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : FrameZeroForm A :=
  fun i x => Q.transition (chosen i x).index i (chosen i x).coord x *
    imTurn (V (A.chart i x)) * P.transition i (chosen i x).index x (chosen i x).coord

theorem isRegularPoint_chosen {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) :
    A.IsRegularPoint (chosen i x).index (chosen i x).coord :=
  ⟨(chosen i x).coord_mem, by_contra fun h => (A.chart_mem_iff i x hx.1).1
    (chart_chosen i x ▸ (A.chart_mem_iff _ _ (chosen i x).coord_mem).2 h) hx.2⟩

/-- These rotations are smooth up to the singular points. -/
private theorem exists_contDiffAt {V : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ p q q', V p (q * q') = V p q * V p q')
    {j : OpenPartialHomeomorph (Bifold A) (Bifold A)} (hj : ∀ p ∈ j.source, j p = p)
    {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) {e : OpenPartialHomeomorph (Over A) (Over A)}
    {W : Over A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : (quaternionBundle g ho hA hB).toMetricBundle.IsCoveredLift
      (quaternionBundle g ho hA hB').toMetricBundle j V (A.chart i x) e W) :
    ∃ f, ContDiffAt ℝ ∞ f x ∧ ∀ᶠ y in 𝓝 x, IsFree (A.axes i) y → frameTurn P Q V i y = f y := by
  obtain ⟨U, φ, hl, hxU, hφ, -⟩ := exists_toChosen hx
  -- a map to the manifold over the bifold, and its image under the lift
  let a (y : Coord n) : Over A := Over.mk (chosen i x).index (φ y)
  have ha : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ a U :=
    (Over.contMDiffOn_mk _).comp hl.2.2.2.1.contMDiffOn hl.2.2.1
  have hpa (y) (hy : y ∈ U) : (proj (a y) : Bifold A) = A.chart i y := proj_mk_of_isLift hl hy
  have hax : a x = chosen i x := by
    show Over.mk (chosen i x).index (φ x) = _
    rw [hφ]
    exact Over.mk_coord _
  have hU := ha.continuousOn.isOpen_inter_preimage hl.1 e.open_source
  have hxU' : x ∈ U ∩ a ⁻¹' e.source := ⟨hxU, by
    rw [mem_preimage, hax]
    exact h.lift_mem_source⟩
  have hb : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (fun y => e (a y)) (U ∩ a ⁻¹' e.source) :=
    h.contMDiffOn.comp (ha.mono inter_subset_left) fun y hy => hy.2
  have hpb (y) (hy : y ∈ U ∩ a ⁻¹' e.source) : (proj (e (a y)) : Bifold A) = A.chart i y := by
    rw [h.proj_apply hy.2, hj _ (h.proj_mem_source hy.2), hpa y hy.1]
  obtain ⟨V₁, h₁, H₁, hx₁, hi₁⟩ := exists_isFrameChange_over P hl.1 hl.2.1 ha hpa hxU
  obtain ⟨V₂, h₂, H₂, hx₂, hi₂⟩ := exists_isFrameChange_over Q hU
    (inter_subset_left.trans hl.2.1) hb hpb hxU'
  let S (y : Over A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    ((fromBase P y).symm.trans (W y)).trans (fromBase Q (e y))
  have hS := contMDiffAt_fromBase g ho hA hB hB' h.contMDiffOn h.isCovered hxU'.2
  refine ⟨fun y => star (h₂ y) * imTurn (S (a y)) * h₁ y, ?_, ?_⟩
  · have h3 : ContDiffAt ℝ ∞ (fun y => imTurn (S (a y))) x :=
      contDiff_imTurn.contDiffAt.comp x
        (hS.comp x (ha.contMDiffAt (hl.1.mem_nhds hxU))).contDiffAt
    exact ((contDiff_star.contDiffAt.comp x (H₂.contDiffOn.contDiffAt
      (H₂.isLift.1.mem_nhds hx₂))).clm_comp h3).clm_comp
        (H₁.contDiffOn.contDiffAt (H₁.isLift.1.mem_nhds hx₁))
  · filter_upwards [hU.mem_nhds hxU', H₁.isLift.1.mem_nhds hx₁, H₂.isLift.1.mem_nhds hx₂]
      with y hy hy₁ hy₂ hf
    have hi : A.IsRegularPoint i y := ⟨hl.2.1 hy.1, hf⟩
    have hc := isRegularPoint_chosen hi
    have hr : a y ∈ (regular : Set (Over A)) := mem_regular_iff.2
      (hi₁ y hy₁ ▸ (isFree_iff_of_isLift H₁.isLift hy₁).2 hf)
    have hr' : e (a y) ∈ (regular : Set (Over A)) := (h.mem_regular_iff hy.2).2 hr
    have h3 := H₁.apply_eq hy₁ hf
    have h4 := H₂.apply_eq hy₂ hf
    rw [← hi₁ y hy₁] at h3
    rw [← hi₂ y hy₂] at h4
    have h5 := rotation_base P hr
    have h6 := rotation_base Q hr'
    have h7 := h.apply_eq hy.2 (.inr hr)
    rw [hpa y hy.1] at h5 h7
    rw [hpb y hy] at h6
    have ha' : A.IsRegularPoint (a y).index (a y).coord := ⟨(a y).coord_mem, mem_regular_iff.1 hr⟩
    have hb' : A.IsRegularPoint (e (a y)).index (e (a y)).coord :=
      ⟨(e (a y)).coord_mem, mem_regular_iff.1 hr'⟩
    have hca := (chart_chosen i y).trans ((hpa y hy.1).symm.trans (chart_coord (a y)).symm)
    have hcb := (chart_chosen i y).trans ((hpb y hy).symm.trans (chart_coord (e (a y))).symm)
    have hP := P.isRotation _ _ _ _ hc ha' hca
    have hQ := Q.isRotation _ _ _ _ hc hb' hcb
    have hR := isRotation_imTurn (hV (A.chart i y))
    have h8 : S (a y) = ((quaternionTurn (P.transition (chosen i y).index (a y).index
        (chosen i y).coord (a y).coord)).symm.trans (V (A.chart i y))).trans
          (quaternionTurn (Q.transition (chosen i y).index (Over.index (e (a y)))
            (chosen i y).coord (Over.coord (e (a y))))) := by
      show ((fromBase P (a y)).symm.trans (W (a y))).trans (fromBase Q (e (a y))) = _
      rw [fromBase, fromBase, hpa y hy.1, hpb y hy, h5, h6, h7]
      rfl
    have h9 := P.transition_comp _ _ _ _ _ _ hi hc ha' (chart_chosen i y).symm hca
    have h10 := Q.transition_comp _ _ _ _ _ _ hc hi hb' (chart_chosen i y)
      ((chart_chosen i y).symm.trans hcb)
    have h11 := Q.isRotation _ _ _ _ hi hb' ((chart_chosen i y).symm.trans hcb)
    have h12 {T X : End3} (hT : IsRotation T) : star T * (T * X) = X := by
      rw [← mul_assoc, hT.1, one_mul]
    rw [h8, imTurn_frames (hV (A.chart i y)) hQ hP, h3, h4, ← h9, ← h10]
    simp only [mul_assoc]
    rw [h12 h11, h12 hP]
    exact mul_assoc _ _ _

/-- **Isomorphisms of the bundles of quaternion algebras** over an open set are isomorphisms of the
bifold bundles. -/
theorem exists_isIsoOver {V : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ p q q', V p (q * q') = V p q * V p q')
    {j : OpenPartialHomeomorph (Bifold A) (Bifold A)} (hj : ∀ p ∈ j.source, j p = p)
    (h : (quaternionBundle g ho hA hB).toMetricBundle.IsCovered
      (quaternionBundle g ho hA hB').toMetricBundle j V) {O : Set M} (hO : IsOpen O)
    (hOj : ∀ p ∈ O, p ∈ j.source) : ∃ τ, IsIsoOver P Q O τ ∧
      ∀ p : Bifold A, p ∈ O → (lift p : Over A) ∈ regular → turn τ p = V p := by
  obtain ⟨τ, hτ, hτf⟩ := exists_isIsoOver_of_isFree (P := P) (Q := Q) hO (θ := frameTurn P Q V)
    (fun i x hx hxO => by
      obtain ⟨e, W, he⟩ := h _ (hOj _ hxO)
      exact exists_contDiffAt g ho hA hB hB' hV hj hx he) (fun {i x} hx _ => by
      have h4 := isRegularPoint_chosen hx
      exact isRotation_mul (isRotation_mul (Q.isRotation _ _ _ _ h4 hx (chart_chosen i x))
        (isRotation_imTurn (hV _))) (P.isRotation _ _ _ _ hx h4 (chart_chosen i x).symm))
    fun {i l x y} hx hy e hxO => by
      have hc : chosen l y = chosen i x := congrArg (lift (X := Bifold A)) e.symm
      have h4 := isRegularPoint_chosen hx
      rw [frameTurn, frameTurn, hc, ← e,
        ← Q.transition_comp _ _ _ _ _ _ h4 hx hy (chart_chosen i x) e,
        ← P.transition_comp _ _ _ _ _ _ hx hy h4 e (e.symm.trans (chart_chosen i x).symm)]
      simp only [mul_assoc]
  refine ⟨τ, hτ, fun p hp hr => ?_⟩
  have h4 : A.chart (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) = p :=
    (chart_coord _).trans (proj_lift p)
  have h5 : A.IsRegularPoint (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) :=
    ⟨Over.coord_mem _, mem_regular_iff.1 hr⟩
  rw [turn, hτf h5 (show A.chart _ _ ∈ O from h4.symm ▸ hp), frameTurn, chosen_index_coord,
    Q.transition_self _ _ h5, P.transition_self _ _ h5, one_mul, mul_one, h4]
  exact LinearIsometryEquiv.ext (quaternionTurn_imTurn (hV p))

/-- **Isomorphisms of the bundles of quaternion algebras** come from isomorphisms of the bifold
bundles. -/
theorem exists_isBundleIso {V : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (h : (quaternionBundle g ho hA hB).cover.IsCovered (quaternionBundle g ho hA hB').cover
      (.refl (Cover 𝓘(ℝ, Coord n) (Bifold A))) fun y => V (proj y)) :
    ∃ τ, P.IsBundleIso Q τ := by
  obtain ⟨τ, hτ, -⟩ := exists_isIsoOver g ho hA hB hB' hV (j := .refl (Bifold A)) (fun _ _ => rfl)
    (fun p _ => ⟨.refl _, _, ⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl, fun _ => mem_univ _,
      fun _ => rfl, fun _ => Iff.rfl⟩, h, fun _ _ => rfl⟩) isOpen_univ fun _ _ => mem_univ _
  exact ⟨τ, fun i => (hτ.contDiffOn i).mono fun _ hx => ⟨hx, mem_univ _⟩,
    fun i x hx => hτ.isRotation hx (mem_univ _),
    fun i j x y hx hy e => hτ.transition_mul hx hy e (mem_univ _)⟩

/-- At a regular point an isomorphism of bifold bundles is the same in all frames. -/
private theorem IsIsoOver.turn_fromBase {O : Set (Bifold A)} {τ : FrameZeroForm A}
    (hτ : IsIsoOver P Q O τ) {y : Over A} (hr : y ∈ (regular : Set (Over A)))
    (hy : A.chart y.index y.coord ∈ O) (v : ℍ[ℝ]) :
    quaternionTurn (τ y.index y.coord) (fromBase P y v) = fromBase Q y (turn τ (proj y) v) := by
  set c : Over A := lift (proj y) with hc
  have h1 : A.chart c.index c.coord = A.chart y.index y.coord :=
    (chart_coord c).trans ((proj_lift (proj y : Bifold A)).trans (chart_coord y).symm)
  have hc' : A.IsRegularPoint c.index c.coord :=
    ⟨c.coord_mem, mem_regular_iff.1 (lift_mem_regular_iff.2 hr)⟩
  have hy' : A.IsRegularPoint y.index y.coord := ⟨y.coord_mem, mem_regular_iff.1 hr⟩
  rw [fromBase, fromBase, rotation_base P hr, rotation_base Q hr, turn, ← hc,
    ← quaternionTurn_mul_apply (hτ.isRotation hy'.1 hy) (P.isRotation _ _ _ _ hc' hy' h1),
    ← quaternionTurn_mul_apply (Q.isRotation _ _ _ _ hc' hy' h1)
      (hτ.isRotation hc'.1 (h1 ▸ hy)), hτ.transition_mul hc' hy' h1 (h1 ▸ hy)]

/-- **Isomorphisms of bifold bundles over an open set** are given on the manifold over it. -/
theorem IsIsoOver.exists_isCoveredLift {O : Set (Bifold A)} {τ : FrameZeroForm A}
    (hτ : IsIsoOver P Q O τ) (hO : IsOpen O) {p : Bifold A} (hp : p ∈ O) :
    ∃ (s : Set (Over A)) (hs : IsOpen s) (W : Over A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (quaternionBundle g ho hA hB).toMetricBundle.IsCoveredLift
        (quaternionBundle g ho hA hB').toMetricBundle (.ofSet O hO) (turn τ) p (.ofSet s hs) W := by
  have hs : IsOpen ((proj : Over A → Bifold A) ⁻¹' O) := hO.preimage continuous_proj
  let S (y : Over A) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := quaternionTurn (τ y.index y.coord)
  have h1 := (isInvariant_overQuaternions g ho hA hB).isBundleMap fun _ _ => quaternionTurn_mul _
  have h2 := (isInvariant_overQuaternions g ho hA hB').isBundleMap fun _ _ => quaternionTurn_mul _
  have h3 : (overQuaternions g hA hB).IsCovered (overQuaternions g hA hB').toMetricBundle
      (.ofSet _ hs) S := (isCovered_over_iff g hA hB g hA hB').2 fun y hy => by
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    refine ((hΛ.contDiffAt.comp _ ((hτ.contDiffOn y.index).contDiffAt
      ((isOpen_inter_preimage_chart A y.index hO).mem_nhds ⟨y.coord_mem, hy⟩))).contMDiffAt.comp y
        Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl, hs.mem_nhds hy] with z hz hzO
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Function.comp_apply, Function.comp_apply, ← show z.index = y.index from hz,
      hΛ' _ (hτ.isRotation z.coord_mem hzO)]
    rfl
  have h4 := (h1.isCovered.trans h3 h1.contMDiffOn).trans (h2.isCovered.symm h2.contMDiffOn_symm) ?_
  · refine ⟨_, hs, fun y => ((fromBase P y).trans (S y)).trans (fromBase Q y).symm, {
      contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      lift_mem_source := ?_
      apply_lift := rfl
      proj_mem_source := id
      proj_apply := fun _ => rfl
      mem_regular_iff := fun _ => Iff.rfl
      isCovered := fun k l y hy hk hl => h4 k l y ⟨⟨mem_univ _, hy⟩, mem_univ _⟩ hk hl
      apply_eq := fun {y} hy hy' => ?_ }⟩
    · show (proj (lift p : Over A) : Bifold A) ∈ O
      rwa [proj_lift]
    · refine LinearIsometryEquiv.ext fun v => (LinearIsometryEquiv.symm_apply_eq _).2 ?_
      show S y (fromBase P y v) = fromBase Q y (turn τ (proj y) v)
      refine hy'.elim (fun h5 => ?_) fun hr => ?_
      · have h6 {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) (v : ℍ[ℝ]) :
            fromBase P (lift p) v = v := by
          rw [fromBase, proj_lift]
          exact (isInvariant_overQuaternions g ho hA hB).apply_lift p v
        rw [h5, h6 hB, h6 hB', proj_lift]
        rfl
      · exact hτ.turn_fromBase hr hy v
  · exact contMDiffOn_id

end Fibres

end FurtherProofs.Orbifold.Official
