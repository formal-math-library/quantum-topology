/-
The bundle of quaternion algebras of the bifold bundle of smooth frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ByFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps

/-!
# The bifold bundle of smooth frames

Smooth frames of a bundle of quaternion algebras in all charts of a bifold are a bifold bundle.  Its
bundle of quaternion algebras is the given one.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isCovered_of_isChartFrame`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star)
open GaugeAnalysis.BifoldConnection (contDiff_star dense_setOf_isFree)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn imTurn isRotation_imTurn
  quaternionTurn quaternionTurn_imTurn quaternionTurn_mul quaternionTurn_mul_apply)
open FurtherProofs.Orbifold.OrbifoldSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} {F : QuaternionBundle T} {W : FrameZeroForm A}
  {P : BifoldBundle A}

/-- **The bundle of the bifold bundle** is the given one, by the frames at the regular points. -/
theorem exists_isCovered_of_isChartFrame (hW : ∀ i, IsChartFrame F i (W i))
    (hP : P.transition = fun i j x y => W j y * star (W i x)) (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
    (hB : P.IsConnection B) :
    ∃ U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (quaternionBundle g ho hA hB).IsCovered F.toMetricBundle (.refl _) U ∧
        ∀ p : Bifold A, (lift p : Over A) ∈ regular → U p = quaternionTurn
          (star (W (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)))) := by
  -- the frames at the chosen points
  let w (p : Bifold A) : End3 :=
    star (W (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)))
  have hw (p : Bifold A) : IsRotation (w p) := isRotation_star ((hW _).isRotation _)
  have hD : Dense (proj ⁻¹' {p : Bifold A | (lift p : Over A) ∈ regular} : Set (Over A)) :=
    dense_regular.mono fun y hy => lift_mem_regular_iff.2 hy
  have key (p : Bifold A) : ∃ e V, OrbifoldSpace.IsLift (.refl (Bifold A)) p e ∧
      (quaternionBundle g ho hA hB).cover.IsCovered F.cover e V ∧
        ∀ y ∈ e.source, proj y ∈ {p : Bifold A | (lift p : Over A) ∈ regular} →
          V y = quaternionTurn (w (proj y)) := by
    let i := Over.index (lift p : Over A)
    let k := T.cover.index (lift p)
    have hO : IsOpen (A.domain i ∩ Over.mk i ⁻¹' T.cover.source k) :=
      (Over.contMDiffOn_mk i).continuousOn.isOpen_inter_preimage (A.isOpen_domain i)
        (T.cover.isOpen_source k)
    obtain ⟨c, hc, hcr, hcW⟩ := exists_smoothFactor (isRotation_gaugeAlong F k i id)
      (hW i).isRotation (dense_setOf_isFree (A.axes i)) hO fun x hx =>
        (hW i).isSmoothChange (j := i) (ψ := id) ⟨A.isOpen_domain i, Subset.rfl, fun _ h => h,
          contDiffOn_id, fun _ _ => rfl⟩ hx.1 hx.2
    have hs : IsOpen ({y : Over A | y.index = i} ∩ T.cover.source k) :=
      (Over.isOpen_index_eq i).inter (T.cover.isOpen_source k)
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    have hmk {y : Over A} (hy : y.index = i) : Over.mk i y.coord = y := hy ▸ y.mk_coord
    have hmem {y : Over A} (hy : y.index = i) (hk : y ∈ T.cover.source k) :
        y.coord ∈ A.domain i ∩ Over.mk i ⁻¹' T.cover.source k :=
      ⟨hy ▸ y.coord_mem, show Over.mk i y.coord ∈ _ from (hmk hy).symm ▸ hk⟩
    have h1 : (quaternionBundle g ho hA hB).cover.IsCovered F.cover (.ofSet _ hs) fun y : Over A =>
        (quaternionTurn (rotation P (base y) (lift (proj y)))).symm.symm.trans
          ((quaternionTurn (star (c y.coord))).trans (F.cover.turn k y).symm) := by
      refine InstantonKnot.MetricBundle.isCovered_of_frames
        (Q := fun y => (F.cover.turn k y).symm) contMDiffOn_id (fun q y _ => ?_)
        (fun q y hy => ?_) fun q y hy => ?_
      · refine (isInvariant_overQuaternions g ho hA hB).isSmoothAt_cover.2
          ((InstantonKnot.MetricBundle.isSmoothAt_iff ((overFrame g hA).mem_source_index y)).2 ?_)
        refine (contMDiffAt_const (c := q)).congr_of_eventuallyEq (.of_forall fun z => ?_)
        rw [InstantonKnot.MetricBundle.read, turn_overQuaternions]
        rfl
      · exact (InstantonKnot.MetricBundle.isSmoothAt_iff hy.2).2 ((contMDiffAt_const
          (c := q)).congr_of_eventuallyEq (.of_forall fun z =>
            (F.cover.turn k z).apply_symm_apply q))
      · have h1 : ContDiffAt ℝ ∞ (fun x => Λ (star (c x)) q) (Over.coord y) :=
          (hΛ.contDiffAt.comp _ (contDiff_star.contDiffAt.comp _ (hc.contDiffAt (hO.mem_nhds
            (hmem hy.1 hy.2))))).clm_apply contDiffAt_const
        exact (h1.contMDiffAt.comp y Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq
          (.of_forall fun z => (hΛ' _ (isRotation_star (hcr (Over.coord z))) q).symm)
    refine ⟨.ofSet _ hs, _, ⟨contMDiffOn_id, contMDiffOn_id, ⟨rfl, T.cover.mem_source_index _⟩, rfl,
      fun _ => mem_univ _, fun _ => rfl, fun _ => Iff.rfl⟩, h1, fun (y : Over A) hy hy' => ?_⟩
    have hreg : y ∈ (regular : Set (Over A)) := lift_mem_regular_iff.1 hy'
    have h2 : c y.coord * imTurn (F.cover.turn k y) = W y.index y.coord := by
      have h3 := hcW y.coord ⟨hmem hy.1 hy.2, (hy.1 : y.index = i) ▸ mem_regular_iff.1 hreg⟩
      rwa [gaugeAlong, id, hmk hy.1, ← (hy.1 : y.index = i)] at h3
    have h3 : rotation P (base y) (lift (proj y)) = c y.coord * imTurn (F.cover.turn k y) *
        w (proj y) := by
      rw [rotation_base P hreg, hP, h2]
    refine LinearIsometryEquiv.ext fun v => (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    rw [← quaternionTurn_imTurn (F.turn_mul k y), h3, LinearIsometryEquiv.symm_symm]
    have h3 := isRotation_imTurn (F.turn_mul k y)
    have h4 := isRotation_mul (isRotation_mul (hcr y.coord) h3) (hw (proj y))
    refine (quaternionTurn_mul_apply (isRotation_star (hcr _)) h4 v).symm.trans
      (Eq.trans ?_ (quaternionTurn_mul_apply h3 (hw _) v))
    rw [← mul_assoc, ← mul_assoc, (hcr _).1, one_mul]
  obtain ⟨V, hV, h1⟩ := MetricBundle.exists_isCovered_of_dense (U := fun p => quaternionTurn (w p))
    hD fun p _ => key p
  exact ⟨V, fun p => QuaternionBundle.map_mul_of_dense hD h1 (fun p _ hp q q' => by
    rw [hV p (mem_univ p) hp, quaternionTurn_mul]) (mem_univ p), h1, fun p => hV p (mem_univ p)⟩

end FurtherProofs.Orbifold.Official
