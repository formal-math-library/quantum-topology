/-
Product pieces of a bifold after a change of the frames and of the fibres.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame

/-!
# Product pieces after a change of the frames

The frames and the fibres over a bifold of dimension four may be changed such that they are those of
the slices on a product piece.  Then sections and forms are paths of sections and of forms on the
slice, also at singular points, and a connection which does not depend on the time is that of the
cylinder.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.apply_toSection`: sections.
* `FurtherProofs.Orbifold.Official.IsPiece.formMap_toForm_regauge`: one-forms.
* `FurtherProofs.Orbifold.Official.IsPiece.shift_eq_zero`: connections.
-/

open scoped Manifold ContDiff Topology Quaternion MeasureTheory
open Set Filter InstantonWeb
open FurtherProofs.InstantonKnot (consForm formMap)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {K : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W K} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {K' : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M K'} {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ}
  {c : ℝ × M → W} {k : A'.Index → A.Index} {P : BifoldBundle A} {Q : BifoldBundle A'}
  (h : IsPiece g g' T c k) (hPQ : IsPullBack P Q T k) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (ho' : A'.IsOriented) (hA' : ∀ i, Convex ℝ (A'.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B) {B' : FrameOneForm A'} (hB' : Q.IsConnection B')
  {S : Bifold A → Matrix (Fin 4) (Fin 4) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hm : ∀ i l, Measurable[borel (Bifold A)] fun x => S x i l) {R : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hR : ∀ k p, @Measurable (Over A) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
    (quaternionBundle g ho hA hB).cover.turn k y ((R (proj y)).symm p))
  (hRm : ∀ x p q, R x (p * q) = R x p * R x q) {b : ℝ × Bifold A' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  (hb : (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap
    ((quaternionBundle g ho hA hB).regauge hS hm R hR hRm) h.map (fun _ => .refl ℝ ℍ[ℝ])
      (fun _ => 1) b)
  (hU : ∀ q : ℝ × Bifold A', q.1 ∈ T → q.2 ∉ K' → R (h.map q) = (pieceTurn P k q).symm)

namespace IsPiece

include hPQ in
/-- The piece as a map of bundles. -/
theorem exists_isBundleMap : ∃ C s, (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap
    (quaternionBundle g ho hA hB) h.map (pieceTurn P k) C s := by
  obtain ⟨C, s, h1, -⟩ := QuaternionBundle.exists_isBundleMap (F := quaternionBundle g ho hA hB)
    (F' := (quaternionBundle g' ho' hA' hB').cylinder) (h.isIsometry ho hA ho' hA').isPositive
    (U := pieceTurn P k) (fun _ _ _ => InstantonKnot.Official.quaternionTurn_mul _ _ _)
      (h.isCovered hPQ ho hA ho' hA' hB hB')
  exact ⟨C, s, h1⟩

include hb hU

/-- At regular points the change of the frames is that of the piece. -/
theorem eq_of_notMem {C : ℝ × Bifold A' → Matrix (Fin 4) (Fin 4) ℝ}
    {s : ℝ × Bifold A' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hC : (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap (quaternionBundle g ho hA hB) h.map
      (pieceTurn P k) C s) {q : ℝ × Bifold A'} (hq : q.1 ∈ T) (hK : q.2 ∉ K') :
    S (h.map q) = C q ∧ b q = s q := by
  have hr (y : Bifold A') : lift y ∈ (regular : Set (Over A')) ↔ y ∉ K' :=
    lift_mem_regular_iff_notMem y
  obtain ⟨h1, h2⟩ := hb.eq_of_regular (x := q) ⟨hq, mem_univ _⟩ (hC.regauge hS hm hR hRm)
    ⟨mem_univ _, (hr q.2).2 hK⟩ fun y hy hy' => by
      rw [hU y hy.1 ((hr y.2).1 hy'.2), LinearIsometryEquiv.self_trans_symm]
  refine ⟨?_, h2⟩
  have h3 := congrArg (· * S (h.map q)) h1
  rwa [one_mul, Matrix.mul_assoc, InstantonKnot.transpose_mul_of_mem (hS _), mul_one] at h3

include hPQ

/-- **Connections** which do not depend on the time are those of the cylinder. -/
theorem shift_eq_zero {O : Set ℝ} (hO : IsOpen O) (hOT : O ⊆ T)
    (hO' : ∀ t ∈ O, timePart k B t = 0 ∧ slicePart k B t = B') {q : ℝ × Bifold A'} (hq : q.1 ∈ O) :
    b q = 0 := by
  obtain ⟨C, s, hC⟩ := h.exists_isBundleMap hPQ ho hA ho' hA' hB hB'
  refine hb.shift_eq_zero ⟨hOT hq, mem_univ _⟩ ?_
  filter_upwards [(hO.preimage continuous_fst).mem_nhds hq] with y hy hy'
  have hK : y.2 ∉ K' := (lift_mem_regular_iff_notMem y.2).1 hy'.2
  rw [(h.eq_of_notMem ho hA ho' hA' hB hB' hS hm hR hRm hb hU hC (hOT hy) hK).2,
    h.shift_eq ho hA ho' hA' hB hB' hC hPQ (hOT hy) hK, (hO' _ hy).1, (hO' _ hy).2, toForm_sub,
    sub_self]
  exact (congrArg (fun a => consForm 3 ℍ[ℝ] (WithLp.toLp 2 (a, 0)))
    (map_zero FarTopology.Excision.ParallelFrame.spinCLM)).trans (map_zero (consForm 3 ℍ[ℝ]))

/-- **Sections** are paths of sections on the slice. -/
theorem apply_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) {q : ℝ × Bifold A'}
    (hq : q.1 ∈ T) : R (h.map q) (toSection γ (h.map q)) =
      toSection (fun i x => γ (k i) (timeCons q.1 x)) q.2 := by
  have h1 (y : Bifold A') : (quaternionBundle g' ho' hA' hB').cylinder.IsSmoothAt
      (fun p => R (h.map p) (toSection γ (h.map p))) (q.1, y) :=
    hb.isSmoothAt_comp (x := (q.1, y)) ⟨hq, mem_univ _⟩ (((quaternionBundle g ho hA
      hB).toMetricBundle.isSmooth_regauge hS hm R hR).2 (isSmooth_toSection g ho hA hB hγ)
        |>.isSmoothAt _)
  have h2 := MetricBundle.isSmooth_slice_of_isSmoothAt
    (F := (quaternionBundle g' ho' hA' hB').toMetricBundle) h1
  have h3 := isSmooth_toSection g' ho' hA' hB' (h.isZeroForm_slice hPQ hq hγ)
  have h4 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense h2 h3 dense_regular fun y hy => ?_
  · have h5 := congrFun h4 (lift q.2)
    simp only [Function.comp_apply, proj_lift] at h5
    exact h5
  · have hK : proj y ∉ K' := (lift_mem_regular_iff_notMem (proj y)).1 (lift_mem_regular_iff.2 hy)
    show R (h.map (q.1, proj y)) (toSection γ (h.map (q.1, proj y))) = _
    rw [hU (q.1, proj y) hq hK, h.toSection_eq (q := (q.1, proj y)) hγ hq]
    exact (pieceTurn P k (q.1, proj y)).symm_apply_apply _

/-- **One-forms** are paths of sections and of one-forms on the slice. -/
theorem formMap_toForm_regauge {a : FrameOneForm A} (ha : P.IsOneForm a) {q : ℝ × Bifold A'}
    (hq : q.1 ∈ T) : formMap (S (h.map q)) (R (h.map q)) (toForm g hA a (h.map q)) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (timePart k a q.1) q.2,
        toForm g' hA' (slicePart k a q.1) q.2)) := by
  set F := quaternionBundle g ho hA hB
  set F' := quaternionBundle g' ho' hA' hB'
  have h1 (y : Bifold A') : F'.cylinder.forms.IsSmoothAt
      (fun p => formMap (S (h.map p)) (R (h.map p)) (toForm g hA a (h.map p))) (q.1, y) := by
    have h2 := hb.isSmoothAt_form (x := (q.1, y)) ⟨hq, mem_univ _⟩
      ((F.isBundleMap_regauge hS hm hR hRm).isSmoothAt_form (mem_univ _)
        ((isSmooth_toForm g ho hA hB ha).isSmoothAt _))
    refine h2.congr_of_eventuallyEq (.of_forall fun p => ?_)
    exact (DFunLike.congr_fun (InstantonKnot.formMap_one_id (n := 4) (V := ℍ[ℝ])) _).symm
  have h2 := MetricBundle.isSmooth_slice_of_isSmoothAt (F := F'.prod F'.forms)
    fun y => F'.isParallel_consForm.symm.isSmoothAt (h1 y)
  have h3 : (F'.prod F'.forms).IsSmooth fun y => WithLp.toLp 2
      (toSection (timePart k a q.1) y, toForm g' hA' (slicePart k a q.1) y) := by
    have h4 := h.isOneForm_slicePart hPQ hq ha
    exact MetricBundle.isSmooth_prod.2
      ⟨isSmooth_toSection g' ho' hA' hB' h4.1, isSmooth_toForm g' ho' hA' hB' h4.2⟩
  have h4 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense h2 h3 dense_regular fun y hy => ?_
  · have h5 := congrFun h4 (lift q.2)
    simp only [Function.comp_apply, proj_lift] at h5
    exact (LinearEquiv.eq_symm_apply _).1 h5.symm |>.symm
  · have hK : proj y ∉ K' := (lift_mem_regular_iff_notMem (proj y)).1 (lift_mem_regular_iff.2 hy)
    obtain ⟨C, s, hC⟩ := h.exists_isBundleMap hPQ ho hA ho' hA' hB hB'
    have h4 := h.formMap_toForm ho hA ho' hA' hB hB' hC (q := (q.1, proj y)) ha hq hK
    have h5 := h.eq_of_notMem ho hA ho' hA' hB hB' hS hm hR hRm hb hU hC (q := (q.1, proj y)) hq hK
    rw [← h5.1, ← hU (q.1, proj y) hq hK] at h4
    exact (congrArg (consForm 3 ℍ[ℝ]).symm h4).trans ((consForm 3 ℍ[ℝ]).symm_apply_apply _)


end IsPiece

end FurtherProofs.Orbifold.Official
