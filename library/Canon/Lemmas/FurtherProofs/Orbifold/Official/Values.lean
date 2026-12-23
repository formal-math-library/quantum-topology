/-
Self-dual two-forms over a bifold of dimension four as values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwoForms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedLeft

/-!
# Self-dual two-forms as values of the deformation operator

The linearised equation of anti-self-duality with gauge fixing has a section and a self-dual
two-form on the right.  Over the orbifold of a bifold these are the smooth sections of the bundle of
values with imaginary values.

## Main definition

* `FurtherProofs.Orbifold.Official.toValue`: a section and a two-form as a function.

## Main results

* `FurtherProofs.Orbifold.Official.isSmooth_toValue`: it is smooth.
* `FurtherProofs.Orbifold.Official.exists_toValue_eq`: all smooth sections.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision (selfDual)
open FarTopology.Excision.ParallelFrame (imQuaternion_vecPart spinCLM)
open FurtherProofs.InstantonKnot (formMap formMap_apply symbolMatrix)
open FurtherProofs.InstantonKnot.Official (quaternionTurn quaternionTurn_spinValue_of_mul
  skewOf_quaternionTurn)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (FormSpace formTurn formTurn_apply formTurn_mul rotated
  rotated_rotated rotated_one selfDualPart selfDualPart_apply_succ selfDualPart_apply_zero
  selfDualTurn valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  [LindelofSpace M] [T2Space M] {A : BifoldAtlas 4 I M S} {P : BifoldBundle A} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- A section of the adjoint bundle and a two-form as a function: the section and the self-dual part
of the two-form on the vectors of the frame. -/
def toValue (v : FrameZeroForm A × FrameTwoForm A) (p : Bifold A) : FormSpace :=
  WithLp.toLp 2 (Fin.cons (toSection v.1 p)
    (PropertyP.selfDual fun j k => toTwoForm g hA v.2 j k p))

/-- Changes of frames commute with linear maps. -/
private theorem rotated_map {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → V) :
    rotated R (fun j k => L (F j k)) = fun j k => L (rotated R F j k) := by
  funext j k
  simp only [rotated, map_sum, map_smul]

/-- Values over the bifold on the manifold over it. -/
private def pullValue (P : BifoldBundle A) (y : Bifold A → FormSpace) (z : Over A) : FormSpace :=
  formMap (valueTurn (InvariantMetric.spin (isIsometry_move g ho hA) (base z) z)⁻¹)
    (quaternionTurn (rotation P (base z) (lift (proj z))) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (y (proj z))

variable {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The gauges of the values over the manifold over the bifold. -/
private theorem read_values (q : Over A → FormSpace) {k : (overFrame g hA).Index} {y : Over A}
    (hy : y ∈ (overFrame g hA).source k) : (overQuaternions g hA hB).values.read k q y = q y := by
  have h1 : k = (InstantonKnot.Official.frameCover (I := 𝓘(ℝ, Coord 4)) (overMetric g)
      (isOriented_overAtlas A) fun i => hA i.1).first y := by
    refine Subtype.ext (Eq.trans ?_ (baseChart_over g hA y).symm)
    obtain ⟨x, -, rfl⟩ := hy
    exact (Over.index_mk k.1 x).symm
  have h2 : (overFrame g hA).turn k y = 1 := h1 ▸ InstantonKnot.Official.turn_first _ _ _ y
  refine PiLp.ext fun i => ((overQuaternions g hA hB).values_turn_apply k y (q y) i).trans ?_
  rw [h2, turn_overQuaternions, InstantonKnot.valueTurn_eq_sum (one_mem _)]
  simp [Matrix.one_apply, symbolMatrix]

/-- Smooth values are smooth in the charts. -/
private theorem isSmooth_iff {y : Bifold A → FormSpace} :
    (quaternionBundle g ho hA hB).values.IsSmooth y ↔ ∀ j : charts A,
      ContDiffOn ℝ ∞ (fun x => pullValue g ho hA P y (Over.mk j x)) (A.domain j) := by
  refine ((isInvariant_overQuaternions g ho hA hB).isSmooth_values_quaternionBundle
    fun _ _ => InstantonKnot.Official.quaternionTurn_mul _).trans ⟨fun h j => ?_, fun h k => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, Coord 4) 𝓘(ℝ, FormSpace) ∞ (pullValue g ho hA P y) := fun z => by
      have hz := ((overFrame g hA).isOpen_source _).mem_nhds ((overFrame g hA).mem_source_index z)
      exact ((h _).contMDiffAt hz).congr_of_eventuallyEq (eventually_of_mem hz fun z hz =>
        (read_values g hA hB _ hz).symm)
    exact (h1.comp_contMDiffOn (Over.contMDiffOn_mk j)).contDiffOn
  · refine ContMDiffOn.congr (f := pullValue g ho hA P y)
      (fun z _ => ContMDiffAt.contMDiffWithinAt ?_) fun z hz => read_values g hA hB _ hz
    refine (((h z.index).contDiffAt ((A.isOpen_domain _).mem_nhds z.coord_mem)).contMDiffAt.comp z
      Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(Over.isOpen_index_eq z.index).mem_nhds rfl] with w hw
    rw [Function.comp_apply, ← show w.index = z.index from hw, Over.mk_coord]

/-- The values of a section and a two-form at a point on the vectors of a frame, whose coordinates
are the columns of the matrix `R`. -/
def frameValue (R : Matrix (Fin 4) (Fin 4) ℝ) (w : End3 × (Fin 4 → Fin 4 → End3)) : FormSpace :=
  WithLp.toLp 2 (Fin.cons (spinCLM w.1) (PropertyP.selfDual fun j k =>
    spinCLM (rotated Rᵀ w.2 j k)))

/-- The function on the manifold over the bifold which belongs to a section and a two-form. -/
private def overValue (v : FrameZeroForm A × FrameTwoForm A) (z : Over A) : FormSpace :=
  frameValue (frameMatrix g z) (v.1 z.index z.coord, v.2 z.index z.coord)

/-- The frame at a point is the image of that at the chosen point. -/
private theorem rotated_frameMatrix (z : Over A) (w : Fin 4 → Fin 4 → End3) :
    rotated (InvariantMetric.spin (isIsometry_move g ho hA) (base z) z)⁻¹
      (rotated (frameMatrix g (lift (proj z)))ᵀ (rotated (moveMatrix z)ᵀ w)) =
        rotated (frameMatrix g z)ᵀ w := by
  have h1 := InstantonKnot.transpose_mul_of_mem
    (InvariantMetric.spin_mem (isIsometry_move g ho hA) (base z) z)
  rw [Matrix.inv_eq_left_inv h1, rotated_rotated, rotated_rotated, ← Matrix.transpose_mul,
    ← Matrix.transpose_mul, ← Matrix.mul_assoc, moveMatrix_mul_frameMatrix g ho hA,
    Matrix.mul_assoc, h1, mul_one]

private theorem isRotation_rotation (P : BifoldBundle A) (z : Over A) :
    IsRotation (rotation P (base z) (lift (proj z))) := by
  obtain ⟨U, ψ, h, H, hU, -, hr, -⟩ :=
    exists_isFrameChange_move P (lift_mem_source z) (move_base z)
  exact hr ▸ H.isRotation hU

private theorem pullValue_toValue {v : FrameZeroForm A × FrameTwoForm A} (h₁ : P.IsZeroForm v.1)
    (h₂ : P.IsTwoForm v.2) (z : Over A) :
    pullValue g ho hA P (toValue g hA v) z = overValue g v z := by
  refine PiLp.ext fun i => (formMap_apply _ _ _ i).trans ?_
  set U := quaternionTurn (rotation P (base z) (lift (proj z)))
  set Q := InvariantMetric.spin (isIsometry_move g ho hA) (base z) z
  have hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := InvariantMetric.spin_mem _ _ _
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Eq.trans ?_ (pullSection_toSection h₁ z)
    simp [valueTurn, Pi.single_apply, toValue, pullSection, U]
  · set Z := rotated (frameMatrix g (lift (proj z)))ᵀ
      (rotated (moveMatrix z)ᵀ (v.2 z.index z.coord))
    have h2 (R : Matrix (Fin 4) (Fin 4) ℝ) (i : A.Index) (x : Coord 4) (j k : Fin 4) :
        star (rotated R (v.2 i x) j k) = -rotated R (v.2 i x) j k := by
      simp only [rotated, star_sum_end3, star_smul_end3, h₂.2.2.1, smul_neg, Finset.sum_neg_distrib]
    have h3 (j k : Fin 4) : U (toTwoForm g hA v.2 j k (proj z)) = spinCLM (Z j k) := by
      rw [toTwoForm_eq]
      refine quaternionTurn_spinValue_of_mul (isRotation_rotation P z) (h2 _ _ _ j k) ?_
      have h4 := congrArg (rotated (frameMatrix g (lift (proj z)))ᵀ)
        (funext₂ (rotated_moveMatrix_mul h₂ z))
      rw [rotated_mul, rotated_mul_left] at h4
      exact congrFun₂ h4 j k
    have h4 (b : Fin 3) : U (PropertyP.selfDual (fun j k => toTwoForm g hA v.2 j k (proj z)) b) =
        PropertyP.selfDual (fun j k => spinCLM (Z j k)) b := by
      rw [PropertyP.selfDual, PropertyP.selfDual, map_add, h3, h3]
    have h5 : ∑ b, selfDualTurn Q⁻¹ a b • PropertyP.selfDual (fun j k => spinCLM (Z j k)) b =
        overValue g v z a.succ := by
      have h6 : rotated Q⁻¹ (fun j k => spinCLM (Z j k)) =
          fun j k => spinCLM (rotated (frameMatrix g z)ᵀ (v.2 z.index z.coord) j k) := by
        rw [rotated_map, rotated_frameMatrix g ho hA]
      refine (PropertyP.selfDual_rotated_eq ?_ (fun j k => ?_) a).symm.trans
        (congrArg (PropertyP.selfDual · a) h6)
      · rw [Matrix.inv_eq_left_inv (InstantonKnot.transpose_mul_of_mem hQ)]
        exact InstantonKnot.transpose_mem hQ
      · exact (congrArg spinCLM (rotated_swap _ (rotated_swap _ (h₂.2.2.2.1 _ _)) k j)).trans
          (map_neg _ _)
    refine Eq.trans ?_ h5
    simp only [← h4]
    simp [valueTurn, Fin.sum_univ_succ, toValue]

/-- **Sections and two-forms** of the adjoint bundle are smooth sections. -/
theorem isSmooth_toValue {v : FrameZeroForm A × FrameTwoForm A} (h₁ : P.IsZeroForm v.1)
    (h₂ : P.IsTwoForm v.2) :
    (quaternionBundle g ho hA hB).values.IsSmooth (toValue g hA v) := by
  refine (isSmooth_iff g ho hA hB).2 fun i => ?_
  simp only [pullValue_toValue g ho hA h₁ h₂]
  have h3 (j k : Fin 4) : ContDiffOn ℝ ∞ (fun x => spinCLM (rotated (InstantonKnot.Official.root
      (overMetric g) i x)ᵀ (v.2 i x) j k)) (A.domain i) := by
    have h4 (j μ : Fin 4) := contDiffOn_euclidean.1
      (InstantonKnot.Official.contDiffOn_column (overMetric g) i j) μ
    exact spinCLM.contDiff.comp_contDiffOn (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((h4 j μ).mul (h4 k ν)).smul (h₂.1 i μ ν))
  have h4 : ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (Fin.cons (spinCLM (v.1 i x))
      (PropertyP.selfDual fun j k => spinCLM (rotated (InstantonKnot.Official.root (overMetric g) i
        x)ᵀ (v.2 i x) j k))) : FormSpace)) (A.domain i) :=
    (PiLp.contDiff_toLp (n := ∞)).comp_contDiffOn (contDiffOn_pi.2 fun k =>
      Fin.cases (spinCLM.contDiff.comp_contDiffOn (h₁.1 i)) (fun a => (h3 0 a.succ).add
        (h3 (a + 1).succ (a + 2).succ)) k)
  refine h4.congr fun x hx => ?_
  rw [overValue, frameMatrix, Over.index_mk, Over.coord_mk hx]
  rfl

/-- **In a gauge** the function of a section and a two-form is a smooth linear image of their values
on the vectors of the frame. -/
theorem exists_read_toValue {k : (metricFrame g ho hA).cover.Index} {y : Over A}
    (hy : y ∈ (metricFrame g ho hA).cover.source k) : ∃ σ : Over A → FormSpace →L[ℝ] FormSpace,
      ContMDiffAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ σ y ∧ Function.Injective (σ y) ∧
        ∀ᶠ z : Over A in nhds y, ∀ v : FrameZeroForm A × FrameTwoForm A, P.IsZeroForm v.1 →
          P.IsTwoForm v.2 → (quaternionBundle g ho hA hB).values.cover.read k
            (toValue g hA v ∘ proj) z = σ z (frameValue (frameMatrix g z)
              (v.1 z.index z.coord, v.2 z.index z.coord)) := by
  obtain ⟨σ, hσ, hi, h⟩ := (isInvariant_overQuaternions g ho hA hB).exists_read_values
    (fun _ _ => InstantonKnot.Official.quaternionTurn_mul _) hy
      ((overFrame g hA).mem_source_index y)
  refine ⟨σ, hσ, hi, ?_⟩
  filter_upwards [h, ((overFrame g hA).isOpen_source _).mem_nhds ((overFrame g hA).mem_source_index
    y)] with z hz hzy v h₁ h₂
  exact (hz _).trans (congrArg (σ z) ((read_values g hA hB (pullValue g ho hA P (toValue g hA v))
    hzy).trans (pullValue_toValue g ho hA h₁ h₂ z)))

/-- The self-dual two-form with given values on the vectors of an orthonormal frame.  The section
among the values is left out. -/
private def model (w : FormSpace) (j k : Fin 4) : ℍ[ℝ] :=
  (2 : ℝ)⁻¹ • formTurn (symbolMatrix j)ᵀ (selfDualPart w) k

private theorem model_swap (w : FormSpace) (j k : Fin 4) : model w k j = -model w j k := by
  rw [model, model, ← smul_neg]
  refine congrArg _ ?_
  fin_cases j <;> fin_cases k <;>
    simp [formTurn_apply, symbolMatrix, Fin.sum_univ_four, selfDualPart_apply_zero]

private theorem model_zero_succ (w : FormSpace) (a : Fin 3) :
    model w 0 a.succ = (2 : ℝ)⁻¹ • w a.succ := by
  simp [model, formTurn_apply, symbolMatrix, Matrix.one_apply, selfDualPart_apply_succ]

private theorem model_succ_succ (w : FormSpace) (a : Fin 3) :
    model w (a + 1).succ (a + 2).succ = (2 : ℝ)⁻¹ • w a.succ := by
  rw [← selfDualPart_apply_succ]
  fin_cases a <;> simp [model, formTurn_apply, symbolMatrix, Fin.sum_univ_four]

/-- Self-dual two-forms on the vectors of another frame. -/
private theorem rotated_model {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (w : FormSpace) :
    rotated R (model (formMap (valueTurn R⁻¹) L w)) = fun j k => L (model w j k) := by
  have h0 : selfDualPart (formMap (valueTurn R⁻¹) L w) =
      formMap (valueTurn R⁻¹) L (selfDualPart w) := PiLp.ext fun i =>
    Fin.cases (by simp [formMap_apply, valueTurn, Pi.single_apply, selfDualPart_apply_zero])
      (fun a => by simp [formMap_apply, valueTurn, Fin.sum_univ_succ, selfDualPart_apply_succ]) i
  funext l m
  have h1 := InstantonKnot.transpose_mem hR
  have h2 : (∑ k, Rᵀ k l • (symbolMatrix k * Rᵀ))ᵀ * valueTurn Rᵀ = (symbolMatrix l)ᵀ := by
    rw [← InstantonKnot.valueTurn_mul_symbolMatrix h1 l, Matrix.transpose_mul, Matrix.mul_assoc,
      mul_eq_one_comm.1 (InstantonKnot.valueTurn_mul_transpose h1), mul_one]
  have h3 : L (model w l m) = (2 : ℝ)⁻¹ • formTurn (symbolMatrix l)ᵀ
      (WithLp.toLp 2 fun i => L (selfDualPart w i)) m := by
    simp only [model, formTurn_apply, map_smul, map_sum]
  have h4 : formMap (valueTurn R⁻¹) L (selfDualPart w) =
      formTurn (valueTurn Rᵀ) (WithLp.toLp 2 fun i => L (selfDualPart w i)) := by
    rw [Matrix.inv_eq_left_inv (InstantonKnot.transpose_mul_of_mem hR)]
    exact PiLp.ext fun i => formMap_apply _ _ _ i
  rw [h3, ← h2, formTurn_mul]
  simp only [rotated, model, h0, h4]
  generalize formTurn (valueTurn Rᵀ) _ = v
  simp only [formTurn_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun n _ => congrArg (· • v b) ?_))
  ring

/-- The chosen moves and the frames of covectors. -/
private theorem transpose_moveMatrix_mul (z : Over A) :
    (moveMatrix z)ᵀ * (g.gram z.index z.coord * frameMatrix g z) =
      g.gram (Over.index (lift (proj z))) (Over.coord (lift (proj z))) *
        frameMatrix g (lift (proj z)) *
          InvariantMetric.spin (isIsometry_move g ho hA) (base z) z := by
  have h1 : IsUnit (frameMatrix g (lift (proj z)))ᵀ := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [Matrix.det_transpose]
    exact (det_frameMatrix_pos g _).ne'.isUnit)
  have h2 := transpose_frameMatrix_mul g z
  refine h1.mul_left_cancel ?_
  simp only [← Matrix.mul_assoc]
  rw [transpose_frameMatrix_mul, one_mul, ← Matrix.transpose_mul,
    moveMatrix_mul_frameMatrix g ho hA, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc] at h2 ⊢
  rw [h2, mul_one]

/-- The self-dual two-form with given values on the manifold over the bifold. -/
private def overTwoForm (P : BifoldBundle A) (y : Bifold A → FormSpace) (z : Over A)
    (μ ν : Fin 4) : End3 :=
  skewOf (rotated (g.gram z.index z.coord * frameMatrix g z) (model (pullValue g ho hA P y z)) μ ν)

variable (y : Bifold A → FormSpace)

private theorem rotated_model_pullValue (z : Over A) :
    rotated (InvariantMetric.spin (isIsometry_move g ho hA) (base z) z)
      (model (pullValue g ho hA P y z)) = fun j k =>
        quaternionTurn (rotation P (base z) (lift (proj z))) (model (y (proj z)) j k) :=
  rotated_model (InvariantMetric.spin_mem _ _ _) _ _

include hB in
private theorem overTwoForm_lift (p : Bifold A) :
    overTwoForm g ho hA P y (lift p) = fun μ ν => skewOf (rotated (g.gram (Over.index (lift p))
      (Over.coord (lift p)) * frameMatrix g (lift p)) (model (y p)) μ ν) := by
  have h1 := rotated_model_pullValue g ho hA (P := P) y (lift p)
  rw [InvariantMetric.spin_base_lift, rotated_one] at h1
  have h2 : model (pullValue g ho hA P y (lift p)) = model (y p) := h1.trans <| funext₂ fun j k =>
    (isInvariant_overQuaternions g ho hA hB).pullSection_lift (fun p => model (y p) j k) p
  funext μ ν
  rw [overTwoForm, h2]

include hB in
private theorem rotated_overTwoForm_mul (z : Over A) (μ ν : Fin 4) :
    rotated (moveMatrix z)ᵀ (overTwoForm g ho hA P y z) μ ν * rotation P (base z) (lift (proj z)) =
      rotation P (base z) (lift (proj z)) * overTwoForm g ho hA P y (lift (proj z)) μ ν := by
  have h1 : rotated (moveMatrix z)ᵀ (overTwoForm g ho hA P y z) = fun μ ν => skewOf
      (quaternionTurn (rotation P (base z) (lift (proj z))) (rotated (g.gram (Over.index
        (lift (proj z))) (Over.coord (lift (proj z))) * frameMatrix g (lift (proj z)))
          (model (y (proj z))) μ ν)) := by
    have h2 : rotated (moveMatrix z)ᵀ (overTwoForm g ho hA P y z) = fun μ ν => skewOf
        (rotated (moveMatrix z)ᵀ (rotated (g.gram z.index z.coord * frameMatrix g z)
          (model (pullValue g ho hA P y z))) μ ν) := rotated_map skewOf _ _
    rw [h2, rotated_rotated, transpose_moveMatrix_mul g ho hA, ← rotated_rotated,
      rotated_model_pullValue]
    exact congrArg (fun F μ ν => skewOf (F μ ν)) (rotated_map (quaternionTurn (rotation P (base z)
      (lift (proj z))) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) _ _)
  rw [h1, overTwoForm_lift g ho hA hB]
  exact skewOf_quaternionTurn (isRotation_rotation P z) _

variable {y}

private theorem contDiffOn_overTwoForm (hy : (quaternionBundle g ho hA hB).values.IsSmooth y)
    (j : charts A) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => overTwoForm g ho hA P y (Over.mk j x) μ ν) (A.domain j) := by
  have h1 (μ k : Fin 4) : ContDiffOn ℝ ∞ (fun x => (g.gram (Over.mk j x).index (Over.mk j x).coord *
      frameMatrix g (Over.mk j x)) μ k) (A.domain j) := by
    refine (ContDiffOn.sum (s := Finset.univ) fun m _ => (g.contDiffOn_gram j μ m).mul <|
      contDiffOn_euclidean.1 (InstantonKnot.Official.contDiffOn_column (overMetric g) j k) m).congr
        fun x hx => ?_
    rw [frameMatrix, Over.index_mk, Over.coord_mk hx]
    rfl
  have h2 (k l : Fin 4) : ContDiff ℝ ∞ fun w : FormSpace => model w k l :=
    ((2 : ℝ)⁻¹ • (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) l).comp
      ((formTurn (symbolMatrix k)ᵀ).comp selfDualPart)).contDiff
  exact skewOf.contDiff.comp_contDiffOn (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ((h1 μ k).mul (h1 ν l)).smul ((h2 k l).comp_contDiffOn ((isSmooth_iff g ho hA hB).1 hy j)))

/-- The values without the section are a self-dual two-form. -/
private theorem exists_toTwoForm_eq (hy : (quaternionBundle g ho hA hB).values.IsSmooth y)
    (hy' : ∀ p i, (y p i).re = 0) :
    ∃ β, P.IsTwoForm β ∧ ∀ p j k, toTwoForm g hA β j k p = model (y p) j k := by
  have h1 (z : Over A) (μ ν : Fin 4) :
      overTwoForm g ho hA P y z ν μ = -overTwoForm g ho hA P y z μ ν :=
    (congrArg skewOf (rotated_swap _ (model_swap _) μ ν)).trans (map_neg _ _)
  have h3 (p : Bifold A) (i : Fin 4) : (selfDualPart (y p) i).re = 0 :=
    Fin.cases rfl (fun a => hy' p a.succ) i
  obtain ⟨β, hβ, h2⟩ := exists_isTwoForm (contDiffOn_overTwoForm g ho hA hB hy)
    (fun _ _ _ => star_skewOf _) h1 (rotated_overTwoForm_mul g ho hA hB y)
  refine ⟨β, hβ, fun p j k => ?_⟩
  rw [toTwoForm_eq, h2, overTwoForm_lift g ho hA hB, rotated_map, rotated_rotated,
    ← Matrix.mul_assoc, transpose_frameMatrix_mul, rotated_one]
  refine (spinValue_skewOf _).trans (imQuaternion_vecPart ?_)
  simp [model, formTurn_apply, Fin.sum_univ_four, h3]

/-- **All smooth sections** with imaginary values belong to a section and a self-dual two-form. -/
theorem exists_toValue_eq {y : Bifold A → FormSpace}
    (hy : (quaternionBundle g ho hA hB).values.IsSmooth y) (hy' : ∀ p i, (y p i).re = 0) :
    ∃ v : FrameZeroForm A × FrameTwoForm A, (P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
      ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) ∧ toValue g hA v = y := by
  have h1 : P.IsZeroForm (ofSection P fun p => y p 0) := isZeroForm_ofSection g ho hA hB
    ((quaternionBundle g ho hA hB).isParallel_values_proj.isSmooth hy)
  obtain ⟨β, hβ, h2⟩ := exists_toTwoForm_eq g ho hA hB hy hy'
  have h3 (a : Fin 3) (p : Bifold A) : toTwoForm g hA β 0 a.succ p = (2 : ℝ)⁻¹ • y p a.succ :=
    (h2 _ _ _).trans (model_zero_succ _ a)
  have h4 (a : Fin 3) (p : Bifold A) :
      toTwoForm g hA β (a + 1).succ (a + 2).succ p = (2 : ℝ)⁻¹ • y p a.succ :=
    (h2 _ _ _).trans (model_succ_succ _ a)
  have h5 (i : A.Index) (x : Coord 4) (hx : x ∈ A.domain i) (μ ν : Fin 4) :
      selfDual g β i x μ ν = β i x μ ν :=
    congrFun₂ (selfDual_eq_self g ho hA hβ hx fun a => (h4 a _).trans (h3 a _).symm) μ ν
  refine ⟨(ofSection P fun p => y p 0, β), ⟨h1, hβ, h5⟩, funext fun p => PiLp.ext fun i => ?_⟩
  refine Fin.cases (congrFun (toSection_ofSection P fun p => hy' p 0) p) (fun a => ?_) i
  show PropertyP.selfDual (fun j k => toTwoForm g hA β j k p) a = _
  rw [PropertyP.selfDual, h3, h4, ← add_smul]
  norm_num

end FurtherProofs.Orbifold.Official
