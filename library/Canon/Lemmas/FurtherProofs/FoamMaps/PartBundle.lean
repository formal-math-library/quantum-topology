/-
Bundles on parts of bifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceBundle

/-!
# Bundles on parts of bifolds

Let a bundle on a bifold restrict to a bundle on a part of it.  Then the fibres of the bundle of
quaternion algebras over the part are turned into those over the bifold.

## Main definitions

* `FurtherProofs.FoamMaps.partTurn P k`: the isomorphisms of the fibres.

## Main results

* `FurtherProofs.FoamMaps.IsPart.toSection_eq`: sections.
* `FurtherProofs.FoamMaps.IsPart.isCovered`: the isomorphism of the bundles.
-/

open scoped Manifold Quaternion
open Set InstantonWeb
open GaugeAnalysis (isRegularPoint_of_chart_eq)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn quaternionTurn
  quaternionTurn_mul_apply quaternionTurn_spinValue_of_mul)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.FoamMaps

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [LindelofSpace W] [T2Space W] {S : Set W} {A : BifoldAtlas n I W S}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [LindelofSpace W'] [T2Space W'] {S' : Set W'} {A' : BifoldAtlas n I' W' S'}

/-- The isomorphisms of the fibres of the bundle on a part and those of the bundle `P`. -/
def partTurn (P : BifoldBundle A) (k : A'.Index → A.Index) (x : Bifold A') :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (turnChosen P (k (Over.index (lift x : Over A'))) (Over.coord (lift x : Over A')))

namespace IsPart

variable {j : W' → W} {k : A'.Index → A.Index} (h : IsPart A' A j k) {P : BifoldBundle A}
  {Q : BifoldBundle A'}
include h

omit [LindelofSpace W] [T2Space W] in
private theorem chart_coord [Nonempty W'] (y : Over A') :
    A.chart (k y.index) y.coord = h.map (proj y) :=
  (h.chart_eq _ y.coord_mem).trans (congrArg j (Official.chart_coord y))

/-- **Sections** on a part. -/
theorem toSection_eq [Nonempty W'] {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) (x : Bifold A') :
    toSection γ (h.map x) = partTurn P k x (toSection (fun i => γ (k i)) x) := by
  obtain ⟨U, t, ht, hU, hx, hr⟩ := exists_isFrameChange_toChosen P
    (h.domain_eq _ ▸ Over.coord_mem (lift x : Over A'))
  have h1 := ht.mul_zeroForm hγ hU
  have h2 := h.chart_coord (lift x)
  rw [proj_lift] at h2
  rw [hx, hr, chosen, h2] at h1
  exact (quaternionTurn_spinValue_of_mul (hr ▸ ht.isRotation hU) (hγ.2.2.1 _ _) h1).symm

variable (hPQ : ∀ i l {x y : Coord n}, A'.IsRegularPoint i x → A'.IsRegularPoint l y →
  A'.chart i x = A'.chart l y → P.transition (k i) (k l) x y = Q.transition i l x y)
include hPQ

omit [LindelofSpace W] [T2Space W] [LindelofSpace W'] [T2Space W'] in
/-- Sections of the bundle are sections on a part. -/
theorem isZeroForm {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    Q.IsZeroForm fun i => γ (k i) := by
  refine ⟨fun i => h.domain_eq i ▸ hγ.1 (k i), fun i x hx => hγ.2.1 _ _ (h.domain_eq i ▸ hx),
    fun i x => hγ.2.2.1 _ _, fun i l U ψ hψ r hr hf => ?_⟩
  rw [← hPQ i l ⟨hψ.2.1 hr, hf⟩ (isRegularPoint_of_chart_eq ⟨hψ.2.1 hr, hf⟩
      (hψ.2.2.1 hr) (hψ.2.2.2.2 r hr).symm) (hψ.2.2.2.2 r hr).symm]
  exact hγ.2.2.2 _ _ _ _ (h.isLift hψ) r hr (h.axes_eq i ▸ hf)

omit hPQ [LindelofSpace W] [T2Space W] in
private theorem isRegularPoint {y : Over A'} (hy : y ∈ regular) :
    A.IsRegularPoint (k y.index) y.coord :=
  ⟨h.domain_eq _ ▸ y.coord_mem, h.axes_eq _ ▸ mem_regular_iff.1 hy⟩

/-- At regular points the changes of frames of the two bundles fit together. -/
private theorem transition_mul [Nonempty W'] {y : Over A'} (hy : y ∈ regular) {u : Over A}
    (hu : proj u = h.map (proj y)) :
    P.transition (k y.index) u.index y.coord u.coord * rotation Q (base y) (lift (proj y)) =
      rotation P (base u) (lift (proj u)) *
        turnChosen P (k (Over.index (lift (proj y) : Over A')))
          (Over.coord (lift (proj y) : Over A')) := by
  obtain ⟨z, hz⟩ : ∃ z : Over A', lift (proj y) = z := ⟨_, rfl⟩
  have h1 : proj z = proj y := hz ▸ proj_lift _
  have h2 : z ∈ regular := hz ▸ lift_mem_regular_iff.2 hy
  have h3 := h.isRegularPoint h2
  have h4 := h.isRegularPoint hy
  have h5 : A.chart (k z.index) z.coord = h.map (proj y) := h1 ▸ h.chart_coord z
  have h6 := h.chart_coord y
  have h7 : A.chart (k y.index) y.coord = A.chart u.index u.coord :=
    h6.trans (hu.symm.trans (Official.chart_coord u).symm)
  have h8 : A.IsRegularPoint u.index u.coord := isRegularPoint_of_chart_eq h4 u.coord_mem h7
  -- the bundle over the part
  have h9 : A'.IsRegularPoint z.index z.coord := ⟨z.coord_mem, mem_regular_iff.1 h2⟩
  have h10 := transition_eq (P := Q) (y := y) h9 ((Official.chart_coord z).trans h1).symm
  have h11 : turnChosen Q z.index z.coord = 1 := hz ▸ turnChosen_index_coord Q (proj y)
  rw [h11, mul_one, ← hPQ _ _ h9 ⟨y.coord_mem, mem_regular_iff.1 hy⟩
    ((Official.chart_coord z).trans (h1.trans (Official.chart_coord y).symm))] at h10
  rw [← h10, hz, ← transition_eq h3 (hu.trans h5.symm)]
  exact P.transition_comp _ _ _ _ _ _ h3 h4 h8 (h5.trans h6.symm) h7

/-- **The isomorphism of the bundles** on a part. -/
theorem isCovered [Nonempty W'] {g : BifoldMetric A} (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {g' : BifoldMetric A'} (ho' : A'.IsOriented)
    (hA' : ∀ i, Convex ℝ (A'.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)
    {B' : FrameOneForm A'} (hB' : Q.IsConnection B') :
    (quaternionBundle g' ho' hA' hB').toMetricBundle.IsCovered
      (quaternionBundle g ho hA hB).toMetricBundle h.map (partTurn P k) := by
  intro m hm
  obtain ⟨i, p, e, hi, hp, he, U, hU, hq⟩ := h.exists_isLift m
  obtain ⟨r, hr⟩ := exists_isFrameChange P hU
  have h1 : (overQuaternions g' hA' hB').toMetricBundle.IsCovered
      (overQuaternions g hA hB).toMetricBundle e
      fun q => quaternionTurn (r (Over.coord q)) := by
    intro a b q hqe _ _
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    refine ((hΛ.contDiffAt.comp _ (hr.contDiffOn.contDiffAt
      (hU.1.mem_nhds (hq q hqe).2.1))).contMDiffAt.comp q
        Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hqe] with z hz
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 (b : (overFrame g' hA').Index) (y : Over A') :
        ((overQuaternions g' hA' hB').turn b y).symm v = v := by
      rw [turn_overQuaternions]
      rfl
    refine (congrArg (fun d : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => d _) (turn_overQuaternions g hA hB a (e z))).trans
      ((congrArg (quaternionTurn (r (Over.coord z))) (h3 b z)).trans
        (hΛ' _ (hr.isRotation (hq z hz).2.1) v).symm)
  have h2 := ((isCovered_cover g' ho' hA' hB').trans
    (h1.trans ((isCovered_cover g ho hA hB).symm contMDiffOn_id) he.contMDiffOn) contMDiffOn_id)
  have h3 (q : Over A') (hqe : q ∈ e.source) (hq' : q = lift m ∨ q ∈ regular)
      (v : ℍ[ℝ]) : quaternionTurn (r (Over.coord q))
        (quaternionTurn (rotation Q (base q) (lift (proj q))) v) =
          quaternionTurn (rotation P (base (e q)) (lift (proj (e q))))
            (partTurn P k (proj q) v) := by
    obtain ⟨hqi, hqU, hqe'⟩ := hq q hqe
    rcases hq' with rfl | hq'
    · have h3 : e (lift m) = lift (h.map m) := he.apply_lift
      have := neBot_isFree (A.axes (k i)) p
      have h4 := (hr.tendsto (hp ▸ hqU)).limUnder_eq
      rw [h3, proj_lift, proj_lift, (isInvariant_overQuaternions g ho hA hB).apply_lift,
        (isInvariant_overQuaternions g' ho' hA' hB').apply_lift, partTurn, ← hi, ← hp, ← h4]
      rfl
    · have h3 : r (Over.coord q) = P.transition (k (Over.index q))
          (Over.index (e q)) (Over.coord q) (Over.coord (e q)) := by
        rw [hqe', Over.index_mk, Over.coord_mk (hU.2.2.1 hqU), hqi]
        exact hr.apply_eq hqU (hqi ▸ (h.isRegularPoint hq').2)
      obtain ⟨V, w, hw, hV, -, hwz⟩ := exists_isFrameChange_toChosen P
        (h.domain_eq _ ▸ Over.coord_mem (lift (proj q) : Over A'))
      rw [partTurn,
        ← quaternionTurn_mul_apply (hr.isRotation hqU) (isRotation_rotation_base Q q),
        ← quaternionTurn_mul_apply (isRotation_rotation_base P (e q)) (hwz ▸ hw.isRotation hV), h3,
        h.transition_mul hPQ hq' (he.proj_apply hqe)]
  exact ⟨e, _, he, fun a b q hqe => h2 a b q ⟨mem_univ _, hqe, mem_univ _⟩,
    fun hqe hq' => LinearIsometryEquiv.ext fun v => (LinearIsometryEquiv.symm_apply_eq _).2
      (h3 _ hqe hq' v)⟩

end IsPart

end FurtherProofs.FoamMaps
