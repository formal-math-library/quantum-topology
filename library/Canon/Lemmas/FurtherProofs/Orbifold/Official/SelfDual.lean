/-
Self-dual two-forms over a bifold of dimension four.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexField
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Calculus
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.CoordinateDuality

/-!
# Self-duality over a bifold

The self-dual part of a two-form over a bifold of dimension four is given by a formula with the Gram
matrices of the charts.  On the vectors of an orthonormal frame it is the usual one.

## Main definition

* `FurtherProofs.Orbifold.Official.frameMatrix`: the vectors of the frame in a chart.

## Main results

* `FurtherProofs.Orbifold.Official.selfDual_toTwoForm`: the self-dual part.
* `FurtherProofs.Orbifold.Official.selfDual_eq_self`: self-dual two-forms.
* `FurtherProofs.Orbifold.Official.selfDual_eq_zero_iff`: anti-self-dual two-forms.
* `FurtherProofs.Orbifold.Official.selfDualCurvature_toForm`: the self-dual part of the curvature.
-/

open scoped Matrix
open InstantonWeb GaugeAnalysis
open FarTopology.Excision (selfDual)
open GaugeAnalysis.FourComplex (IsAdapted hodge hodge_apply hodge_one stdJ)
open GaugeAnalysis.ComplexField (end3_ext)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (spinCLM)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (rotated rotated_one rotated_rotated)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Values

variable {P : Matrix (Fin 4) (Fin 4) ℝ} {β : Fin 4 → Fin 4 → End3}

/-- Changes of frames commute with multiplications. -/
theorem rotated_mul (R : Matrix (Fin 4) (Fin 4) ℝ) (β : Fin 4 → Fin 4 → End3) (h : End3) :
    rotated R (fun μ ν => β μ ν * h) = fun j k => rotated R β j k * h := by
  funext j k
  simp only [rotated, Finset.sum_mul, smul_mul_end3]

theorem rotated_mul_left (R : Matrix (Fin 4) (Fin 4) ℝ) (h : End3) (β : Fin 4 → Fin 4 → End3) :
    rotated R (fun μ ν => h * β μ ν) = fun j k => h * rotated R β j k := by
  funext j k
  simp only [rotated, Finset.mul_sum, mul_smul_end3]

/-- Changes of frames keep two-forms. -/
theorem rotated_swap {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Fin 4 → Fin 4 → V}
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hF : ∀ μ ν, F ν μ = -F μ ν) (j k : Fin 4) :
    rotated R F k j = -rotated R F j k := by
  rw [rotated, Finset.sum_comm, rotated, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ => by rw [hF μ ν, smul_neg, mul_comm]

/-- A real functional of the values of a two-form. -/
private def component (c : End3 →ₗ[ℝ] ℝ) (β : Fin 4 → Fin 4 → End3) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun μ ν => c (β μ ν)

private theorem component_rotated (c : End3 →ₗ[ℝ] ℝ) :
    component c (rotated Pᵀ β) = Pᵀ * component c β * P := by
  ext j k
  simp only [component, rotated, map_sum, map_smul, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

private theorem transpose_component_rotated (hβ : ∀ μ ν, β ν μ = -β μ ν) (c : End3 →ₗ[ℝ] ℝ) :
    (component c (rotated Pᵀ β))ᵀ = -component c (rotated Pᵀ β) := by
  have h1 : (component c β)ᵀ = -component c β :=
    Matrix.ext fun μ ν => (congrArg c (hβ μ ν)).trans (map_neg c _)
  rw [component_rotated, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- The star operator on self-dual and anti-self-dual matrices. -/
private theorem hodge_eq_smul {γ : Matrix (Fin 4) (Fin 4) ℝ} (hγ : γᵀ = -γ) {ε : ℝ}
    (hε : ε * ε = 1) (h : ∀ a : Fin 3, γ (a + 1).succ (a + 2).succ = ε * γ 0 a.succ) :
    hodge 1 γ = ε • γ := by
  have h0 (k) : γ k k = 0 := self_eq_neg.1 (congrFun (congrFun hγ k) k)
  have h1 (k l) : γ l k = -γ k l := congrFun (congrFun hγ k) l
  have h2 : γ 2 3 = ε * γ 0 1 := h 0
  have h3 : γ 3 1 = ε * γ 0 2 := h 1
  have h4 : γ 1 2 = ε * γ 0 3 := h 2
  rw [hodge_one _ hγ]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [h0, h1 0 1, h1 0 2, h1 0 3, h1 1 2, h1 3 1, h1 2 3, h2, h3,
    h4, ← mul_assoc, hε]

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 4 I M S} (g : BifoldMetric A)

section Pointwise

variable {g} {β : FrameTwoForm A} {i : A.Index} {x : Coord 4}
  (hβ : ∀ μ ν, β i x ν μ = -β i x μ ν) {P : Matrix (Fin 4) (Fin 4) ℝ}
  (hP : Pᵀ * g.gram i x * P = 1) (hd : 0 < P.det)
include hP hd

/-- The self-dual part on a positive orthonormal frame. -/
private theorem component_selfDual (c : End3 →ₗ[ℝ] ℝ) :
    component c (rotated Pᵀ (selfDual g β i x)) = (2 : ℝ)⁻¹ •
      (component c (rotated Pᵀ (β i x)) + hodge 1 (component c (rotated Pᵀ (β i x)))) := by
  have h1 : IsAdapted (g.gram i x) (P * stdJ * P⁻¹) P :=
    ⟨hP, Matrix.nonsing_inv_mul_cancel_right _ _ hd.ne'.isUnit, hd⟩
  have h2 : component c (selfDual g β i x) =
      (2 : ℝ)⁻¹ • (component c (β i x) + hodge (g.gram i x) (component c (β i x))) := by
    ext μ ν
    simp [component, selfDual, hodge_apply]
    ring
  rw [component_rotated, component_rotated, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, h1.transpose_hodge]

include hβ

/-- The self-dual part of a two-form on the vectors of a positive orthonormal frame. -/
theorem selfDual_rotated (a : Fin 3) : PropertyP.selfDual (rotated Pᵀ (β i x)) a =
    (2 : ℝ) • rotated Pᵀ (selfDual g β i x) 0 a.succ := by
  refine end3_ext fun c => ?_
  have h1 := congrFun (congrFun (component_selfDual hP hd (β := β) c) 0) a.succ
  rw [hodge_one _ (transpose_component_rotated hβ c)] at h1
  have h2 : c (rotated Pᵀ (selfDual g β i x) 0 a.succ) = (2 : ℝ)⁻¹ *
      (c (rotated Pᵀ (β i x) 0 a.succ) + c (rotated Pᵀ (β i x) (a + 1).succ (a + 2).succ)) := by
    refine h1.trans ?_
    fin_cases a <;> rfl
  rw [map_smul, h2, smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]
  exact map_add c _ _

/-- Self-dual and anti-self-dual two-forms are eigenvectors. -/
private theorem selfDual_eq_smul_of_rotated {ε : ℝ} (hε : ε * ε = 1) (h : ∀ a : Fin 3,
    rotated Pᵀ (β i x) (a + 1).succ (a + 2).succ = ε • rotated Pᵀ (β i x) 0 a.succ) :
    selfDual g β i x = ((1 + ε) / 2) • β i x := by
  have h1 : rotated Pᵀ (selfDual g β i x) = rotated Pᵀ (((1 + ε) / 2) • β i x) := by
    refine funext₂ fun j k => end3_ext fun c => ?_
    have h2 := component_selfDual hP hd (β := β) c
    rw [hodge_eq_smul (transpose_component_rotated hβ c) hε fun a =>
      (congrArg c (h a)).trans (map_smul c _ _)] at h2
    rw [PropertyP.rotated_smul]
    refine (congrFun (congrFun h2 j) k).trans ?_
    show (2 : ℝ)⁻¹ * (c _ + ε * c _) = c _
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_eq_mul]
    ring
  have h2 := congrArg (rotated Pᵀ⁻¹) h1
  rwa [rotated_rotated, rotated_rotated, Matrix.nonsing_inv_mul _ (by
    rw [Matrix.det_transpose]; exact hd.ne'.isUnit), rotated_one, rotated_one] at h2

end Pointwise

variable [LindelofSpace M] [T2Space M]

/-- The matrix whose columns are the coordinates of the vectors of the frame. -/
def frameMatrix (y : Over A) : Matrix (Fin 4) (Fin 4) ℝ :=
  InstantonKnot.Official.root (overMetric g) y.index y.coord

theorem det_frameMatrix_pos (y : Over A) : 0 < (frameMatrix g y).det :=
  InstantonKnot.Official.det_root_pos (overMetric g) y.coord_mem

theorem transpose_frameMatrix_mul (y : Over A) :
    (frameMatrix g y)ᵀ * g.gram y.index y.coord * frameMatrix g y = 1 := by
  rw [frameMatrix, InstantonKnot.Official.transpose_root (overMetric g) y.coord_mem,
    mul_eq_one_comm, ← Matrix.mul_assoc,
    InstantonKnot.Official.root_mul_root (overMetric g) y.coord_mem]
  exact Matrix.nonsing_inv_mul _ (g.posDef_gram _ _ y.coord_mem).det_pos.ne'.isUnit

variable (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- **A two-form on the vectors of the frame** in a chart. -/
theorem toTwoForm_eq (β : FrameTwoForm A) (j k : Fin 4) (p : Bifold A) :
    toTwoForm g hA β j k p = spinCLM (rotated (frameMatrix g (lift p))ᵀ
      (β (Over.index (lift p : Over A)) (Over.coord (lift p : Over A))) j k) := by
  unfold toTwoForm InstantonKnot.Official.toTwoForm
  rw [baseChart_over g hA, inv_index]
  simp only [rotated, map_sum, map_smul]
  rfl

/-- **The self-dual part of a two-form** on the vectors of the frame. -/
theorem selfDual_toTwoForm {β : FrameTwoForm A}
    (hβ : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, β i x ν μ = -β i x μ ν) (a : Fin 3) (p : Bifold A) :
    PropertyP.selfDual (fun j k => toTwoForm g hA β j k p) a =
      (2 : ℝ) • toTwoForm g hA (selfDual g β) 0 a.succ p := by
  have h1 := congrArg spinCLM (selfDual_rotated (hβ _ _ (Over.coord_mem (lift p : Over A)))
    (transpose_frameMatrix_mul g _) (det_frameMatrix_pos g _) a)
  rw [map_smul, ← toTwoForm_eq g hA] at h1
  refine Eq.trans ?_ h1
  rw [PropertyP.selfDual, PropertyP.selfDual, map_add, toTwoForm_eq, toTwoForm_eq]

variable {P : BifoldBundle A} {β : FrameTwoForm A} {i : A.Index} {x : Coord 4}

omit [LindelofSpace M] [T2Space M] in
/-- **The law of a two-form.** -/
theorem IsFrameChange.mul_twoForm {i j : A.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    {h : Coord 4 → End3} (H : IsFrameChange P i j U ψ h) (hβ : P.IsTwoForm β) {r : Coord 4}
    (hr : r ∈ U) (μ ν : Fin 4) : (∑ α, ∑ γ, (jacobian ψ r α μ * jacobian ψ r γ ν) • β j (ψ r) α γ) *
      h r = h r * β i r μ ν := by
  refine eqOn_of_isFree (T := A.axes i) H.isLift.1
    (f := fun x => rotated (jacobian ψ x)ᵀ (β j (ψ x)) μ ν * h x) ?_
    (H.contDiffOn.continuousOn.mul ((hβ.1 i μ ν).continuousOn.mono H.isLift.2.1))
      (fun x hx hf => ?_) hr
  · have h1 (α μ : Fin 4) : ContinuousOn (fun x => jacobian ψ x α μ) U := fun _ hx =>
      (contDiffAt_jacobian (H.contDiffAt hx) α μ).continuousAt.continuousWithinAt
    exact (continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun γ _ =>
      ((h1 α μ).mul (h1 γ ν)).smul ((hβ.1 j α γ).continuousOn.comp H.isLift.2.2.2.1.continuousOn
        H.isLift.2.2.1)).mul H.contDiffOn.continuousOn
  · show _ = h x * β i x μ ν
    rw [H.apply_eq hx hf]
    exact hβ.2.2.2.2 i j U ψ H.isLift x hx hf μ ν

include ho in
/-- A two-form in a chart and on the vectors of the frame. -/
private theorem exists_rotated_eq (hβ : P.IsTwoForm β) (hx : x ∈ A.domain i) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Qᵀ * g.gram i x * Q = 1 ∧ 0 < Q.det ∧
      ∃ (t : End3) (w : Fin 4 → Fin 4 → End3), IsRotation t ∧ (∀ j k, star (w j k) = -w j k) ∧
        (∀ j k, toTwoForm g hA β j k (A.chart i x) = spinCLM (w j k)) ∧
          rotated Qᵀ (β i x) = fun j k => star t * w j k * t := by
  obtain ⟨U, t, H, hxU, hx', -⟩ := exists_isFrameChange_toChosen P hx
  have hJ := ho i _ U _ H.isLift x hxU
  have hR := H.isRotation hxU
  set J := jacobian (toChosen i x) x
  set Q := frameMatrix g (chosen i x)
  have h1 : J * (J⁻¹ * Q) = Q := Matrix.mul_nonsing_inv_cancel_left _ _ hJ.ne'.isUnit
  refine ⟨J⁻¹ * Q, ?_, ?_, t x, rotated Qᵀ (β (chosen i x).index (chosen i x).coord), hR,
    fun j k => ?_, fun j k => toTwoForm_eq g hA β j k _, ?_⟩
  · calc (J⁻¹ * Q)ᵀ * g.gram i x * (J⁻¹ * Q)
        = (J * (J⁻¹ * Q))ᵀ * g.gram (chosen i x).index (toChosen i x x) * (J * (J⁻¹ * Q)) := by
          rw [← g.gram_lift i _ U _ H.isLift x hxU, Matrix.transpose_mul J]
          simp only [Matrix.mul_assoc, J]
      _ = 1 := by rw [h1, hx', transpose_frameMatrix_mul]
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.2 hJ) (det_frameMatrix_pos g _)
  · simp only [rotated, star_sum_end3, star_smul_end3, hβ.2.2.1, smul_neg, Finset.sum_neg_distrib]
  · have h2 : β i x = fun μ ν => star (t x) *
        rotated Jᵀ (β (chosen i x).index (chosen i x).coord) μ ν * t x := funext₂ fun μ ν => by
      have h3 : rotated Jᵀ (β (chosen i x).index (toChosen i x x)) μ ν * t x = t x * β i x μ ν :=
        H.mul_twoForm hβ hxU μ ν
      rw [mul_assoc, ← hx', h3, ← mul_assoc, hR.1, one_mul]
    rw [h2, rotated_mul, rotated_mul_left, rotated_rotated, ← Matrix.transpose_mul, h1]

include ho

/-- Two-forms which are self-dual or anti-self-dual on the vectors of the frame. -/
private theorem selfDual_eq_smul (hβ : P.IsTwoForm β) (hx : x ∈ A.domain i) {ε : ℝ}
    (hε : ε * ε = 1) (h : ∀ a : Fin 3, toTwoForm g hA β (a + 1).succ (a + 2).succ (A.chart i x) =
      ε • toTwoForm g hA β 0 a.succ (A.chart i x)) :
    selfDual g β i x = ((1 + ε) / 2) • β i x := by
  obtain ⟨Q, hQ, hd, t, w, -, hw, h1, h2⟩ := exists_rotated_eq g ho hA hβ hx
  refine selfDual_eq_smul_of_rotated (hβ.2.2.2.1 i x) hQ hd hε fun a => ?_
  have h3 := h a
  rw [h1, h1, ← map_smul, ← sub_eq_zero, ← map_sub] at h3
  have h4 := sub_eq_zero.1 (spinValue_eq_zero (by
    rw [star_sub_end3, star_smul_end3, hw, hw, smul_neg, neg_sub_neg, neg_sub]) h3)
  rw [h2]
  beta_reduce
  rw [h4, mul_smul_end3, smul_mul_end3]

/-- **A two-form is self-dual** at a point if it is on the vectors of the frame. -/
theorem selfDual_eq_self (hβ : P.IsTwoForm β) (hx : x ∈ A.domain i)
    (h : ∀ a : Fin 3, toTwoForm g hA β (a + 1).succ (a + 2).succ (A.chart i x) =
      toTwoForm g hA β 0 a.succ (A.chart i x)) : selfDual g β i x = β i x := by
  rw [selfDual_eq_smul g ho hA hβ hx (one_mul 1) fun a => (h a).trans (one_smul ℝ _).symm]
  norm_num

/-- A two-form is anti-self-dual at a point if and only if it is on the vectors of the frame. -/
theorem selfDual_eq_zero_iff (hβ : P.IsTwoForm β) (hx : x ∈ A.domain i) :
    (∀ μ ν, selfDual g β i x μ ν = 0) ↔
      ∀ a, PropertyP.selfDual (fun j k => toTwoForm g hA β j k (A.chart i x)) a = 0 := by
  refine ⟨fun h a => ?_, fun h μ ν => ?_⟩
  · obtain ⟨Q, hQ, hd, t, w, ht, -, h1, h2⟩ := exists_rotated_eq g ho hA hβ hx
    have h3 : star t * PropertyP.selfDual w a * t = 0 := by
      refine Eq.trans ?_ ((selfDual_rotated (hβ.2.2.2.1 i x) hQ hd a).trans ?_)
      · rw [h2, PropertyP.selfDual, PropertyP.selfDual, mul_add, add_mul]
      · simp [rotated, h]
    have h4 : t * star t = 1 := mul_star_of_isRotation ht
    have h5 : PropertyP.selfDual w a = t * (star t * PropertyP.selfDual w a * t) * star t := by
      rw [mul_assoc, mul_assoc _ t, h4, mul_one, ← mul_assoc, h4, one_mul]
    rw [h3, mul_zero, zero_mul] at h5
    rw [PropertyP.selfDual, h1, h1, ← map_add]
    exact (congrArg spinCLM h5).trans (map_zero _)
  · rw [selfDual_eq_smul g ho hA hβ hx (ε := -1) (by norm_num) fun a =>
      (eq_neg_of_add_eq_zero_right (h a)).trans (neg_one_smul ℝ _).symm, add_neg_cancel, zero_div]
    exact zero_smul ℝ (β i x μ ν)

/-- **The self-dual part of the curvature.** -/
theorem selfDualCurvature_toForm {B B' : FrameOneForm A} (hB : P.IsConnection B)
    (hB' : P.IsConnection B') (a : Fin 3) (p : Bifold A) :
    (quaternionBundle g ho hA hB).selfDualCurvature (toForm g hA (B' - B)) a p =
      (2 : ℝ) • toTwoForm g hA (selfDual g (curvature B')) 0 a.succ p := by
  rw [← selfDual_toTwoForm g hA fun i x _ μ ν => ?_]
  · exact congrArg (PropertyP.selfDual · a)
      (funext₂ fun j k => curvature_toForm g ho hA hB hB' j k p)
  · rw [curvature, curvature]
    abel

end FurtherProofs.Orbifold.Official
