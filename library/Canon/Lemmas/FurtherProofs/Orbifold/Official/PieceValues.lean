/-
Self-dual two-forms on the product pieces of a bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Values

/-!
# Self-dual two-forms on product pieces

On a product piece a section and a self-dual two-form are given by the section and by the values of
the two-form on the direction of time, after the change of the frames and of the fibres.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.isOneForm_timeContraction`: they are one-forms.
* `FurtherProofs.Orbifold.Official.IsPiece.formMap_toValue`: sections and two-forms at regular
  points.
* `FurtherProofs.Orbifold.Official.IsPiece.formMap_toValue_regauge`: at all points.
-/

open scoped Manifold ContDiff Quaternion MeasureTheory Matrix Topology
open Set InstantonWeb
open FarTopology.Excision (selfDual)
open FarTopology.Excision.ParallelFrame (spinCLM)
open GaugeAnalysis.BifoldCone (jacobian_mulVec)
open FurtherProofs.InstantonKnot (consForm formMap formMap_apply_eq formMap_one_id valueTurn_one)
open FurtherProofs.InstantonKnot.Official (column coordinates coordinates_chartFrame
  quaternionTurn_spinValue_of_mul)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (FormSpace formTurn_valueTurn_succ formTurn_valueTurn_zero rotated
  rotated_eq_sum_minor rotated_rotated selfDualTurn valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- The sum over the self-dual parts which gives those of a self-dual two-form in a turned frame. -/
private theorem sum_selfDualTurn {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Matrix (Fin 4) (Fin 4) ℝ) {F : Fin 4 → Fin 4 → V} (hF : ∀ i j, F i j = -F j i)
    (h : ∀ j, PropertyP.selfDual F j = (2 : ℝ) • F 0 j.succ) (a : Fin 3) :
    ∑ j, selfDualTurn C a j • PropertyP.selfDual F j = (2 : ℝ) • rotated C F 0 a.succ := by
  rw [rotated_eq_sum_minor C hF, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := h j
  rw [PropertyP.selfDual, two_smul] at h1
  rw [h, add_left_cancel h1, selfDualTurn, Matrix.of_apply, ← add_smul, smul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {K : Set W}
  {A : BifoldAtlas 4 I W K}

/-- The values of a two-form on the vectors of the frame, in the coordinates of a chart. -/
private theorem toTwoForm_eq_rotated [LindelofSpace W] [T2Space W] (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (β : FrameTwoForm A) (p : Bifold A)
    (l m : Fin 4) : toTwoForm g hA β l m p = rotated (.of fun l μ => coordinates (overAtlas A)
      (liftIndex p) (lift p : Over A) ((metricFrame g ho hA).cover.frame l (lift p)) μ)
        (fun μ ν => spinValue (β (liftIndex p) (liftCoord p) μ ν)) l m := by
  have h1 (l : Fin 4) : column (overMetric g) (liftIndex p) l (liftCoord p) =
      coordinates (overAtlas A) (liftIndex p) (lift p : Over A)
        ((metricFrame g ho hA).cover.frame l (lift p)) := by
    have h2 := InvariantMetric.frame_carried (isIsometry_move g ho hA) l (lift p)
    have h3 : move (base (lift p : Over A)) =ᶠ[𝓝 (lift p)] id := base_lift p
    rw [proj_lift, h3.mfderiv_eq, mfderiv_id] at h2
    have h4 := coordinates_chartFrame (I := 𝓘(ℝ, Coord 4)) (overMetric g) (hA (liftIndex p).1)
      (mem_image_chart (lift p : Over A)) l
    rw [inv_index] at h4
    refine h4.symm.trans (congrArg (coordinates (overAtlas A) (liftIndex p) (lift p : Over A))
      (Eq.trans ?_ h2.symm))
    show _ = InstantonKnot.Official.chartFrame (overMetric g)
      (InstantonKnot.Official.baseChart _ _ _ _) l _
    rw [baseChart_over g hA]
  simp only [rotated, Matrix.of_apply, ← h1]
  unfold toTwoForm InstantonKnot.Official.toTwoForm
  rw [baseChart_over g hA, inv_index]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {K' : Set M}
  {A' : BifoldAtlas 3 J M K'}

/-- The values of a two-form on the direction of time and a direction of space. -/
def timeContraction (k : A'.Index → A.Index) (β : FrameTwoForm A) (t : ℝ) : FrameOneForm A' :=
  fun i x μ => β (k i) (timeCons t x) 0 μ.succ

variable {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} {P : BifoldBundle A} {Q : BifoldBundle A'}

namespace IsPiece

variable (h : IsPiece g g' T c k) (hPQ : IsPullBack P Q T k)
include h

include hPQ in
/-- These values are a one-form on the slice. -/
theorem isOneForm_timeContraction {β : FrameTwoForm A} (hβ : P.IsTwoForm β) {t : ℝ} (ht : t ∈ T) :
    Q.IsOneForm (timeContraction k β t) := by
  refine ⟨fun i μ => (hβ.1 (k i) 0 μ.succ).comp (timeEquiv.contDiff.comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn fun _ hx => h.timeCons_mem ht hx,
    fun i x hx => funext fun μ => congrFun (congrFun (hβ.2.1 _ _ fun h1 =>
      hx (h.domain_eq i ▸ h1).2) 0) μ.succ, fun i x μ => hβ.2.2.1 _ _ _ _,
        fun i j U ψ hψ r hr hf μ => ?_⟩
  obtain ⟨f, hf'⟩ := exists_isFrameChange Q hψ
  have h1 := sum_jacobian ((hf'.contDiffAt hr).differentiableAt (by simp))
  rw [← hf'.apply_eq hr hf]
  refine Eq.trans (congrArg (· * f r) ?_)
    ((h.isFrameChange hPQ hf').mul_twoForm hβ (r := timeCons t r) ⟨ht, hr⟩ 0 μ.succ)
  simp only [mul_smul, ← Finset.smul_sum]
  refine (((h1 _ t).2 μ).symm.trans ?_).trans (h1 _ t).1.symm
  rfl

variable [LindelofSpace W] [T2Space W] [LindelofSpace M] [T2Space M] [Nonempty M]
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ho' : A'.IsOriented)
  (hA' : ∀ i, Convex ℝ (A'.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)
  {B' : FrameOneForm A'} (hB' : Q.IsConnection B')

section Regular

variable {C : ℝ × Bifold A' → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ × Bifold A' → FormSpace}
  (hC : (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap (quaternionBundle g ho hA hB) h.map
    (pieceTurn P k) C s) {q : ℝ × Bifold A'} (hq : q.1 ∈ T) (hK : q.2 ∉ K')
include hC hq hK

/-- The values of a two-form on the direction of time and on the frame of the slice. -/
private theorem symm_rotated_toTwoForm {β : FrameTwoForm A} (hβ : P.IsTwoForm β) (a : Fin 3) :
    (pieceTurn P k q).symm (rotated (C q) (fun l m => toTwoForm g hA β l m (h.map q)) 0 a.succ) =
      toForm g' hA' (timeContraction k β q.1) q.2 a := by
  obtain ⟨U, t, ht, hU, htx, htr⟩ := exists_isFrameChange_toChosen P
    (h.timeCons_mem (i := liftIndex q.2) hq (Over.coord_mem _))
  set z := timeCons q.1 (liftCoord q.2)
  let D : Matrix (Fin 4) (Fin 4) ℝ := .of fun i μ =>
    let v : ℝ × Coord 3 := (metricFrame g' ho' hA').cylinder.cover.frame i (q.1, lift q.2)
    timeCons v.1 (coordinates (overAtlas A') (liftIndex q.2) (lift q.2) v.2) μ
  have h1 : C q * .of (fun l μ => coordinates (overAtlas A) (liftIndex (h.map q))
      (lift (h.map q) : Over A) ((metricFrame g ho hA).cover.frame l (lift (h.map q))) μ) =
        D * (jacobian (toChosen (k (liftIndex q.2)) z) z)ᵀ := by
    ext i μ
    refine Eq.trans ?_ ((congrArg (fun v : Coord 4 => v μ)
      (h.coordinates_sum ho hA ho' hA' hB hB' hC hq hK i rfl)).trans
        ((congrFun (jacobian_mulVec (toChosen (k (liftIndex q.2)) z) z
          (WithLp.toLp 2 (D i))) μ).symm.trans ?_))
    · rw [map_sum]
      simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have h2 (μ ν : Fin 4) : rotated (jacobian (toChosen (k (liftIndex q.2)) z) z)ᵀ (fun μ ν =>
      spinValue (β (liftIndex (h.map q)) (liftCoord (h.map q)) μ ν)) μ ν =
        pieceTurn P k q (spinValue (β (k (liftIndex q.2)) z μ ν)) := by
    have h3 := quaternionTurn_spinValue_of_mul (ht.isRotation hU) (hβ.2.2.1 _ _ μ ν)
      (ht.mul_twoForm hβ hU μ ν)
    rw [htr, htx, ← h.lift_map hq] at h3
    refine Eq.trans ?_ h3.symm
    show _ = spinCLM _
    simp only [map_sum, map_smul]
    rfl
  have h3 (f : Fin 4 → Fin 4 → ℍ[ℝ]) : rotated D f 0 a.succ = ∑ μ : Fin 3, coordinates
      (overAtlas A') (liftIndex q.2) (lift q.2 : Over A')
        ((metricFrame g' ho' hA').cover.frame a (lift q.2)) μ • f 0 μ.succ := by
    have h4 : D 0 = Pi.single 0 1 := by
      have h5 : coordinates (overAtlas A') (liftIndex q.2) (lift q.2 : Over A') 0 = 0 := map_zero _
      funext μ
      refine (congrArg (fun v : Coord 3 => timeCons 1 v μ) h5).trans ?_
      refine Fin.cases ?_ (fun μ => ?_) μ <;> simp [timeCons]
    have h5 : D a.succ = Fin.cons 0 (coordinates (overAtlas A') (liftIndex q.2)
        (lift q.2 : Over A') ((metricFrame g' ho' hA').cover.frame a (lift q.2))) :=
      funext fun μ => Fin.cases rfl (fun _ => rfl) μ
    simp [rotated, h4, h5, Fin.sum_univ_succ, Pi.single_apply]
  simp only [toTwoForm_eq_rotated g ho hA]
  rw [rotated_rotated, h1, ← rotated_rotated, LinearIsometryEquiv.symm_apply_eq, h3,
    toForm_apply g' ho' hA']
  simp only [h2]
  show _ = pieceTurn P k q (spinCLM _)
  simp only [map_sum, map_smul]
  rfl

/-- **Sections and self-dual two-forms at regular points** of the piece are read by each map of
bundles. -/
theorem formMap_toValue {v : FrameZeroForm A × FrameTwoForm A} (h₁ : P.IsZeroForm v.1)
    (h₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) :
    formMap (valueTurn (C q)) (pieceTurn P k q).symm (toValue g hA v (h.map q)) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (fun i x => v.1 (k i) (timeCons q.1 x)) q.2,
        toForm g' hA' ((2 : ℝ) • timeContraction k v.2 q.1) q.2)) := by
  refine PiLp.ext fun i => (formMap_apply_eq _ _ _ _).trans ?_
  refine Fin.cases ?_ (fun a => ?_) i
  · exact (congrArg (pieceTurn P k q).symm (formTurn_valueTurn_zero (C q) _)).trans
      ((LinearIsometryEquiv.symm_apply_eq _).2 (h.toSection_eq h₁ hq))
  · have h1 (β : FrameTwoForm A) (l m : Fin 4) := toTwoForm_eq_rotated g ho hA β (h.map q) l m
    have h2 := sum_selfDualTurn (C q) (F := fun l m => toTwoForm g hA v.2 l m (h.map q))
      (fun l m => ?_) (fun j => ?_) a
    · refine (congrArg (pieceTurn P k q).symm
        ((formTurn_valueTurn_succ (C q) _ a).trans h2)).trans ?_
      rw [map_smul, h.symm_rotated_toTwoForm ho hA ho' hA' hB hB' hC hq hK h₂, toForm_smul]
      rfl
    · rw [h1, h1, rotated, rotated, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [h₂.2.2.2.1, mul_comm, ← smul_neg]
      exact congrArg (_ • ·) (map_neg spinCLM _)
    · rw [selfDual_toTwoForm g hA fun i x _ => h₂.2.2.2.1 i x, h1, h1]
      simp only [hv _ _ (Over.coord_mem _)]

end Regular

variable {S : Bifold A → Matrix (Fin 4) (Fin 4) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hm : ∀ i l, Measurable[borel (Bifold A)] fun x => S x i l) {R : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hR : ∀ k p, @Measurable (Over A) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
    (quaternionBundle g ho hA hB).cover.turn k y ((R (proj y)).symm p))
  (hRm : ∀ x p q, R x (p * q) = R x p * R x q) {b : ℝ × Bifold A' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  (hb : (quaternionBundle g' ho' hA' hB').cylinder.IsBundleMap
    ((quaternionBundle g ho hA hB).regauge hS hm R hR hRm) h.map (fun _ => .refl ℝ ℍ[ℝ])
      (fun _ => 1) b)
  (hU : ∀ q : ℝ × Bifold A', q.1 ∈ T → q.2 ∉ K' → R (h.map q) = (pieceTurn P k q).symm)
include hPQ hb hU

/-- **Sections and self-dual two-forms** are paths of sections and of one-forms on the slice. -/
theorem formMap_toValue_regauge {v : FrameZeroForm A × FrameTwoForm A} (h₁ : P.IsZeroForm v.1)
    (h₂ : P.IsTwoForm v.2) (hv : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν)
    {q : ℝ × Bifold A'} (hq : q.1 ∈ T) :
    formMap (valueTurn (S (h.map q))) (R (h.map q)) (toValue g hA v (h.map q)) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (fun i x => v.1 (k i) (timeCons q.1 x)) q.2,
        toForm g' hA' ((2 : ℝ) • timeContraction k v.2 q.1) q.2)) := by
  set F := quaternionBundle g ho hA hB
  set F' := quaternionBundle g' ho' hA' hB'
  have h1 (y : Bifold A') : F'.cylinder.values.IsSmoothAt (fun p => formMap (valueTurn
      (S (h.map p))) (R (h.map p)) (toValue g hA v (h.map p))) (q.1, y) := by
    have h2 := (hb.isFibreMap_values fun _ _ => one_mem _).isSmoothAt (x := (q.1, y))
      ⟨hq, mem_univ _⟩ (((F.isBundleMap_regauge hS hm hR hRm).isFibreMap_values
        fun x _ => hS x).isSmoothAt (mem_univ _) ((isSmooth_toValue g ho hA hB h₁ h₂).isSmoothAt _))
    refine h2.congr_of_eventuallyEq (.of_forall fun p => ?_)
    rw [valueTurn_one]
    exact (DFunLike.congr_fun (formMap_one_id (n := 4) (V := ℍ[ℝ])) _).symm
  have h2 := MetricBundle.isSmooth_slice_of_isSmoothAt (F := F'.prod F'.forms)
    fun y => F'.isParallel_consForm.symm.isSmoothAt (F'.toMetricBundle.cylinder_values ▸ h1 y)
  have h3 : (F'.prod F'.forms).IsSmooth fun y => WithLp.toLp 2
      (toSection (fun i x => v.1 (k i) (timeCons q.1 x)) y,
        toForm g' hA' ((2 : ℝ) • timeContraction k v.2 q.1) y) :=
    MetricBundle.isSmooth_prod.2
      ⟨isSmooth_toSection g' ho' hA' hB' (h.isZeroForm_slice hPQ hq h₁), isSmooth_toForm g' ho' hA'
        hB' (GaugeAnalysis.isOneForm_smul 2 (h.isOneForm_timeContraction hPQ h₂ hq))⟩
  have h4 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense h2 h3 dense_regular fun y hy => ?_
  · have h5 := congrFun h4 (lift q.2)
    simp only [Function.comp_apply, proj_lift] at h5
    exact (LinearEquiv.eq_symm_apply _).1 h5.symm |>.symm
  · have hK : proj y ∉ K' := (lift_mem_regular_iff_notMem (proj y)).1 (lift_mem_regular_iff.2 hy)
    obtain ⟨C, s, hC⟩ := h.exists_isBundleMap hPQ ho hA ho' hA' hB hB'
    have h4 := h.formMap_toValue ho hA ho' hA' hB hB' hC (q := (q.1, proj y)) hq hK h₁ h₂ hv
    have h5 := h.eq_of_notMem ho hA ho' hA' hB hB' hS hm hR hRm hb hU hC (q := (q.1, proj y)) hq hK
    rw [← h5.1, ← hU (q.1, proj y) hq hK] at h4
    exact (congrArg (consForm 3 ℍ[ℝ]).symm h4).trans ((consForm 3 ℍ[ℝ]).symm_apply_apply _)

end IsPiece

end FurtherProofs.Orbifold.Official
