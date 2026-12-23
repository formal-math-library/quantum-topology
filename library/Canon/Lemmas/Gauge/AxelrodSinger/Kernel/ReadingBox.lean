/-
Boxes of coordinates at two distinct points in which a kernel reads smoothly.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ChartForm
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.TestFunctions

/-!
# Reading boxes

At two distinct points of the base a kernel is read in the charts at the points and in two
parallel sections, over open sets of coordinates whose points stay distinct and on which the sign
of the second chart is constant.  Its coefficients there are smooth.

## Main definitions

* `Gauge.AxelrodSinger.IsReadingBox`, `Gauge.AxelrodSinger.kernelCoefficient`.

## Main results

* `Gauge.AxelrodSinger.exists_isReadingBox`.
* `Gauge.AxelrodSinger.IsReadingBox.extDeriv_apply`: the derivative through the coefficients.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite MeasureTheory Module Set Filter
open Jacobi.ConfigurationPartition (coordinateSign)
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.AxelrodSinger

/-- The sign of a coordinate frame is not zero. -/
theorem coordinateSign_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (c x : M) : coordinateSign o c x ≠ 0 := by
  unfold Jacobi.ConfigurationPartition.coordinateSign Manifold.frameSign
  split <;> norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- A coefficient of the kernel read in two charts. -/
def kernelCoefficient
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) (x₀ c : M) (ξ ζ : E)
    (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kernelReading L s t x₀ c w ![a, b] ξ ζ

/-- Charts and neighbourhoods at two distinct points where the kernel reads smoothly: the
coordinates `A` of the first point, `O` of the second, and the sign `σ` of the chart there. -/
structure IsReadingBox (Θ : P.flatConnections I I' hP) (o : Manifold.Orientation (𝓡 3) M)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (U W : Set M) (s t : M → P.E) (x₀ c : M) (A O : Set (EuclideanSpace ℝ (Fin 3))) (σ : ℝ) :
    Prop where
  /-- The sections are parallel. -/
  section_left : IsParallelSection Θ U s
  /-- The sections are parallel. -/
  section_right : IsParallelSection Θ W t
  /-- The coordinates of the first point form an open set. -/
  open_left : IsOpen A
  /-- The coordinates of the second point form an open set. -/
  open_right : IsOpen O
  /-- The first points lie in the chart. -/
  subset_left : A ⊆ (extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U
  /-- The second points lie in the chart. -/
  subset_right : O ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' W
  /-- The points are distinct. -/
  ne : ∀ u ∈ A, ∀ z ∈ O, (extChartAt (𝓡 3) x₀).symm u ≠ (extChartAt (𝓡 3) c).symm z
  /-- The kernel reads smoothly. -/
  smooth : ContDiffOn ℝ ∞ (kernelReading L s t x₀ c) (A ×ˢ O)
  /-- The sign of the chart at the second points. -/
  sign : ∀ z ∈ O, coordinateSign o c ((extChartAt (𝓡 3) c).symm z) = σ
  /-- The sign is not zero. -/
  sign_ne : σ ≠ 0

/-- Reading boxes exist at every pair of distinct points. -/
theorem exists_isReadingBox (hL : IsPropagatorKernel Θ g o B L) {U W : Set M} {s t : M → P.E}
    (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t) {x₀ c : M} (hx : x₀ ∈ U)
    (hc : c ∈ W) (hne : x₀ ≠ c) :
    ∃ A O σ, IsReadingBox Θ o L U W s t x₀ c A O σ ∧ extChartAt (𝓡 3) x₀ x₀ ∈ A ∧
      extChartAt (𝓡 3) c c ∈ O := by
  obtain ⟨a, b, ha, hb, hxa, hcb, hab⟩ := t2_separation hne
  have hsign := Jacobi.ConfigurationPartition.coordinateSign_eventuallyEq o
    (mem_extChartAt_source (I := 𝓡 3) c)
  obtain ⟨N, hN, hNo, hcN⟩ := eventually_nhds_iff.1 hsign
  refine ⟨(extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' (U ∩ a),
    (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' (W ∩ b ∩ N), _,
    ⟨hs, ht,
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
        (hs.1.inter ha),
      (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c)
        ((ht.1.inter hb).inter hNo),
      fun u hu => ⟨hu.1, hu.2.1⟩, fun z hz => ⟨hz.1, hz.2.1.1⟩,
      fun u hu z hz h => hab.le_bot ⟨h ▸ hu.2.2, hz.2.1.2⟩,
      (hL.2.2.1 U W s t hs ht (x₀, c)).mono ?_,
      fun z hz => hN _ hz.2.2, coordinateSign_ne_zero o c c⟩,
    ⟨mem_extChartAt_target x₀, by rw [mem_preimage, extChartAt_to_inv]; exact ⟨hx, hxa⟩⟩,
    ⟨mem_extChartAt_target c,
      by rw [mem_preimage, extChartAt_to_inv]; exact ⟨⟨hc, hcb⟩, hcN⟩⟩⟩
  rintro ⟨u, z⟩ ⟨hu, hz⟩
  rw [extChartAt_prod]
  refine ⟨⟨hu.1, hz.1⟩, hu.2.1, hz.2.1.1, fun h => ?_⟩
  have hua : (extChartAt (𝓡 3) x₀).symm u ∈ a := hu.2.2
  rw [show (extChartAt (𝓡 3) x₀).symm u = (extChartAt (𝓡 3) c).symm z from h] at hua
  exact hab.le_bot ⟨hua, hz.2.1.2⟩

variable {U W : Set M} {s t : M → P.E} {x₀ c : M} {A O : Set (EuclideanSpace ℝ (Fin 3))} {σ : ℝ}
  (hbox : IsReadingBox Θ o L U W s t x₀ c A O σ)

include hbox

omit [T2Space M] [CompactSpace M] in
/-- The coefficients are smooth in a reading box. -/
theorem IsReadingBox.contDiffOn (ξ ζ : E)
    (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (kernelCoefficient L s t x₀ c ξ ζ a b) (A ×ˢ O) :=
  ((ContinuousLinearMap.apply ℝ ℝ ζ).comp ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ).comp
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (E →L[ℝ] E →L[ℝ] ℝ) ![a, b]))).contDiff.comp_contDiffOn hbox.smooth

omit [T2Space M] [CompactSpace M] in
/-- The exterior derivative of the reading through its coefficients. -/
theorem IsReadingBox.extDeriv_apply
    {w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hw : w ∈ A ×ˢ O) (ξ ζ : E)
    (a b d : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    _root_.extDeriv (kernelReading L s t x₀ c) w ![a, b, d] ξ ζ =
      fderiv ℝ (kernelCoefficient L s t x₀ c ξ ζ b d) w a -
        fderiv ℝ (kernelCoefficient L s t x₀ c ξ ζ a d) w b +
          fderiv ℝ (kernelCoefficient L s t x₀ c ξ ζ a b) w d := by
  have hd : DifferentiableAt ℝ (kernelReading L s t x₀ c) w :=
    ((hbox.smooth.contDiffAt ((hbox.open_left.prod hbox.open_right).mem_nhds hw)).differentiableAt
      (by simp))
  have hc : ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) x,
      fderiv ℝ (fun y => kernelReading L s t x₀ c y v) w x ξ ζ =
        fderiv ℝ (kernelCoefficient L s t x₀ c ξ ζ (v 0) (v 1)) w x := by
    intro v x
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    let Λ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)
    have hdv : DifferentiableAt ℝ (fun y => kernelReading L s t x₀ c y v) w :=
      (ContinuousAlternatingMap.apply ℝ _ (E →L[ℝ] E →L[ℝ] ℝ) v).differentiableAt.comp w hd
    have h := (Λ.hasFDerivAt.comp w hdv.hasFDerivAt).fderiv
    have e : kernelCoefficient L s t x₀ c ξ ζ (v 0) (v 1) =
        Λ ∘ fun y => kernelReading L s t x₀ c y v := by
      funext y
      show kernelReading L s t x₀ c y ![v 0, v 1] ξ ζ = kernelReading L s t x₀ c y v ξ ζ
      rw [← hv]
    rw [e, h]
    rfl
  rw [_root_.extDeriv_apply hd, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, neg_one_sq, add_apply, neg_apply, hc]
  simp [Fin.removeNth, Fin.succAbove, sub_eq_add_neg]

omit [T2Space M] [CompactSpace M] in
/-- The derivative of a coefficient in the second variable. -/
theorem IsReadingBox.fderiv_right (ξ ζ : E)
    (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ A) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ O) (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z => kernelCoefficient L s t x₀ c ξ ζ a b (u, z)) z w =
      fderiv ℝ (kernelCoefficient L s t x₀ c ξ ζ a b) (u, z) (0, w) := by
  have hd := ((hbox.contDiffOn ξ ζ a b).contDiffAt
    ((hbox.open_left.prod hbox.open_right).mem_nhds (mk_mem_prod hu hz))).differentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  exact congrArg (· w) ((hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right u z)).fderiv)

omit [T2Space M] [CompactSpace M] in
/-- Integration by parts of a coefficient. -/
theorem IsReadingBox.integral_fderiv_mul {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ f) {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCO : C ⊆ O)
    (hfC : ∀ z ∉ C, f z = 0) (ξ ζ : E)
    (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ A) (w : EuclideanSpace ℝ (Fin 3)) :
    ∫ z in C, fderiv ℝ f z w * kernelCoefficient L s t x₀ c ξ ζ a b (u, z) =
      -∫ z in C, f z * fderiv ℝ (kernelCoefficient L s t x₀ c ξ ζ a b) (u, z) (0, w) := by
  rw [integral_fderiv_mul_eq_neg hbox.open_right hf hC hCO hfC
    (G := fun z => kernelCoefficient L s t x₀ c ξ ζ a b (u, z))
    (((hbox.contDiffOn ξ ζ a b).of_le (by simp)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => mk_mem_prod hu hz) w]
  exact congrArg Neg.neg (setIntegral_congr_fun hC.isClosed.measurableSet fun z hz => by
    rw [hbox.fderiv_right ξ ζ a b hu (hCO hz) w])

omit [T2Space M] [CompactSpace M] in
/-- A coefficient is continuous along the second variable. -/
theorem IsReadingBox.continuousOn_coefficient (ξ ζ : E)
    (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ A) : ContinuousOn (fun z => kernelCoefficient L s t x₀ c ξ ζ a b (u, z)) O :=
  (hbox.contDiffOn ξ ζ a b).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hz => mk_mem_prod hu hz

omit [T2Space M] [CompactSpace M] in
/-- The derivative of a coefficient is continuous along the second variable. -/
theorem IsReadingBox.continuousOn_fderiv (ξ ζ : E)
    (a b : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ A) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (fun z => fderiv ℝ (kernelCoefficient L s t x₀ c ξ ζ a b) (u, z) x) O :=
  (((hbox.contDiffOn ξ ζ a b).continuousOn_fderiv_of_isOpen
    (hbox.open_left.prod hbox.open_right) (by simp)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hz => mk_mem_prod hu hz).clm_apply
        continuousOn_const

end Gauge.AxelrodSinger

end
