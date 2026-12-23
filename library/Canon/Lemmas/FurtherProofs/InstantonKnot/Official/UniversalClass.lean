/-
The universal classes on the irreducible connections of a bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DensityForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Horizontal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TwoForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.DualForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Values

/-!
# The universal classes in the charts

The two-form of a surface and the four-form of a point on the irreducible connections of a bifold
bundle, which are given by integrals of densities in the charts, are those of the quaternion bundle.
So they have exactly one value on all tangent vectors.

## Main results

* `FurtherProofs.InstantonKnot.Official.eq_of_isDualClassValue`,
  `FurtherProofs.InstantonKnot.Official.isDualClassValue`: surfaces.
* `FurtherProofs.InstantonKnot.Official.eq_of_isPointClassValue`,
  `FurtherProofs.InstantonKnot.Official.isPointClassValue`: points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold InstantonWeb InstantonFloer.Admissible GaugeAnalysis GaugeAnalysis.Marking
  GaugeAnalysis.ConvexCharts FarTopology.Excision FarTopology.Excision.ParallelFrame
  InstantonWeb.FlatModel MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- The product of a one-form and a two-form in a frame. -/
private theorem sum_mul_frame (C : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ)
    (w : Fin 3 → Fin 3 → ℝ) (hw : ∀ i j, w j i = -w i j) :
    ∑ k, (∑ μ, C μ k * a μ) * ∑ α, ∑ β, C α (k + 1) * C β (k + 2) * w α β =
      C.det * ∑ k, a k * w (k + 1) (k + 2) := by
  have h (i : Fin 3) : w i i = 0 := by linarith [hw i i]
  simp only [Fin.sum_univ_three, Matrix.det_fin_three, h, hw 0 1, hw 1 2, hw 2 0, Fin.isValue,
    Fin.reduceAdd, zero_add]
  ring

private theorem continuous_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {T : MetricFrame I M 3}
    {F : QuaternionBundle T} {β : M → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ}
    {θ : M → ℍ[ℝ]} {B b c : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hβ : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth β) (hθ : F.IsSmooth θ)
    (hB : F.forms.IsSmooth B) (hb : F.forms.IsSmooth b) (hc : F.forms.IsSmooth c) :
    Continuous fun x => ∑ i, ∑ j, β x i j * (⟪θ x, F.curvature B i j x⟫ - 2 * ⟪b x i, c x j⟫) := by
  have h := hβ.contMDiff_inner ((F.isParallelPairing_innerForm.forms.isSmooth hθ
    (QuaternionBundle.isSmooth_curvatureForm hB)).sub
      ((F.isParallelPairing_innerForm.flip.forms.isSmooth hc hb).const_smul 2))
  simp only [inner_eq_sum_mul] at h
  exact h.continuous

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' b c : FrameOneForm A} {γ : FrameZeroForm A} {i : A.Index} {x : Coord 3}
  {η : (p : M) → TangentSpace I p [⋀^Fin 1]→L[ℝ] ℝ}

omit [I.Boundaryless] [T2Space M] in
/-- A component of a one-form in the frame. -/
private theorem formComponents_eq (hx : x ∈ A.domain i) (k : Fin 3) :
    (frameCover (I := I) g ho hA).toMetricFrame.formComponents η (A.chart i x) k =
      ∑ μ, coordinates A i (A.chart i x)
        ((frameCover (I := I) g ho hA).toMetricFrame.frame k (A.chart i x)) μ *
          chartComponent η i x μ := by
  obtain ⟨L, hL, hL'⟩ := exists_equiv_coordinates (I := I) (hA i) ⟨x, hx, rfl⟩
  rw [inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx] at hL'
  set v := (frameCover (I := I) g ho hA).toMetricFrame.frame k (A.chart i x)
  obtain ⟨l, hl⟩ : ∃ l : TangentSpace I (A.chart i x) →L[ℝ] ℝ, ∀ v,
      η (A.chart i x) (fun _ => v) = l v :=
    ⟨(ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm (η _), fun v => rfl⟩
  have h1 : v = ∑ μ, coordinates A i (A.chart i x) v μ • L.symm (EuclideanSpace.single μ 1) := by
    conv_lhs => rw [← L.symm_apply_apply v, ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (L v)]
    rw [← hL]
    simp [map_sum]
  refine (hl v).trans ?_
  conv_lhs => rw [h1, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul, ← hl]
  exact congrArg (fun w : TangentSpace I (A.chart i x) => _ * η _ fun _ => w) (hL' _)

/-- The values of the slant form in the frame. -/
private theorem sum_mul_slantTwoForm (hB : P.IsConnection B) (hB' : P.IsConnection B')
    (hb : P.IsOneForm b) (hc : P.IsOneForm c) (hγ : P.IsZeroForm γ) (hx : x ∈ A.domain i)
    (j k : Fin 3) :
    ∑ μ, ∑ ν, coordinates A i (A.chart i x)
        ((frameCover (I := I) g ho hA).toMetricFrame.frame j (A.chart i x)) μ *
      coordinates A i (A.chart i x)
        ((frameCover (I := I) g ho hA).toMetricFrame.frame k (A.chart i x)) ν *
          slantTwoForm B' b c γ i x μ ν = -(1 / (2 * Real.pi ^ 2)) *
      (⟪toSection (I := I) g ho hA γ (A.chart i x), (quaternionBundle (I := I) g ho hA hB).curvature
        (toForm (I := I) g ho hA (B' - B)) j k (A.chart i x)⟫ -
      (⟪toForm (I := I) g ho hA b (A.chart i x) j, toForm (I := I) g ho hA c (A.chart i x) k⟫ -
      ⟪toForm (I := I) g ho hA b (A.chart i x) k, toForm (I := I) g ho hA c (A.chart i x) j⟫)) := by
  set p := A.chart i x
  have hp : p ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
  have hi : inv A i p = x := inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  set C : Fin 3 → Fin 3 → ℝ := fun j μ =>
    coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) μ
  have hs {b : FrameOneForm A} (hb : P.IsOneForm b) (v : TangentSpace I p) :
      star (formValue b i p v) = -formValue b i p v := star_formValue hb.2.2.1 i p v
  have h1 (j k : Fin 3) : ⟪toForm (I := I) g ho hA b p j, toForm (I := I) g ho hA c p k⟫ =
      (∑ μ, ∑ ν, C j μ * C k ν * innerEnd (b i x μ) (c i x ν)) / 4 := by
    rw [← (chartTurn (I := I) g ho hA P i p).inner_map_map, chartTurn_toForm g ho hA hB hb hp,
      chartTurn_toForm g ho hA hB hc hp, inner_spinValue (hs hb _) (hs hc _)]
    simp only [formValue_apply, innerEnd_sum_left, innerEnd_sum_right, innerEnd_smul_left,
      innerEnd_smul_right, hi, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg (· / 4) (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring)
  have h2 : ⟪toSection (I := I) g ho hA γ p, (quaternionBundle (I := I) g ho hA hB).curvature
      (toForm (I := I) g ho hA (B' - B)) j k p⟫ =
      (∑ μ, ∑ ν, C j μ * C k ν * innerEnd (γ i x) (curvature B' i x μ ν)) / 4 := by
    have hβ := isTwoForm_curvature (I := I) g ho hA hB'
    have h3 : (quaternionBundle (I := I) g ho hA hB).curvature (toForm g ho hA (B' - B)) j k p =
        toTwoForm (I := I) g ho hA (fun i => (A.domain i).indicator (curvature B' i)) j k p := by
      rw [curvature_toForm g ho hA hB hB', toTwoForm, toTwoForm]
      simp only [indicator_of_mem (inv_spec (mem_baseChart (I := I) g ho hA p)).1]
    rw [h3, ← (chartTurn (I := I) g ho hA P i p).inner_map_map, chartTurn_toSection g ho hA hγ hp,
      chartTurn_toTwoForm g ho hA hβ hp]
    simp only [inner_sum, real_inner_smul_right, hi, indicator_of_mem hx]
    have h4 (μ ν : Fin 3) : star (curvature B' i x μ ν) = -curvature B' i x μ ν := by
      simpa only [indicator_of_mem hx] using hβ.2.2.1 i x μ ν
    simp only [inner_spinValue (hγ.2.2.1 i x) (h4 _ _), Finset.sum_div, mul_div_assoc]
    rfl
  rw [h1, h1, h2]
  have h3 : ∑ μ, ∑ ν, C k μ * C j ν * innerEnd (b i x μ) (c i x ν) =
      ∑ μ, ∑ ν, C j μ * C k ν * innerEnd (b i x ν) (c i x μ) := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [h3]
  simp only [slantTwoForm, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- The density of the surface class. -/
private theorem sum_chartComponent_mul (hB : P.IsConnection B) (hB' : P.IsConnection B')
    (hb : P.IsOneForm b) (hc : P.IsOneForm c) (hγ : P.IsZeroForm γ) (hx : x ∈ A.domain i) :
    ∑ k, chartComponent η i x k * slantTwoForm B' b c γ i x (k + 1) (k + 2) =
      Real.sqrt (g.gram i x).det * (-(1 / (4 * Real.pi ^ 2)) *
        ∑ j, ∑ k, dualForm ((frameCover (I := I) g ho hA).toMetricFrame.formComponents η
            (A.chart i x)) j k *
          (⟪toSection (I := I) g ho hA γ (A.chart i x),
            (quaternionBundle (I := I) g ho hA hB).curvature (toForm (I := I) g ho hA (B' - B)) j k
              (A.chart i x)⟫ - 2 * ⟪toForm (I := I) g ho hA b (A.chart i x) j,
                toForm (I := I) g ho hA c (A.chart i x) k⟫)) := by
  have hp : A.chart i x ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
  have hi := inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  have h1 := det_coordinates_frame (I := I) g ho hA hp
  rw [hi] at h1
  have h2 := Real.sqrt_pos.2 (g.posDef_gram i _ hx).det_pos
  have h3 := sum_mul_frame (Matrix.of fun μ j => coordinates A i (A.chart i x)
    ((frameCover (I := I) g ho hA).toMetricFrame.frame j (A.chart i x)) μ)
      (chartComponent η i x) (slantTwoForm B' b c γ i x) fun μ ν => by
        have h (a b : End3) : innerEnd a (-b) = -innerEnd a b := by
          simp [innerEnd, neg_div]
        rw [slantTwoForm, slantTwoForm, curvature_swap, h]
        ring
  simp only [Matrix.of_apply, sum_mul_slantTwoForm (I := I) g ho hA hB hB' hb hc hγ hx,
    ← formComponents_eq (I := I) g ho hA hx, h1] at h3
  rw [← inv_mul_eq_iff_eq_mul₀ h2.ne', ← h3, sum_dualForm_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [QuaternionBundle.curvature_swap _ _ (k + 2) (k + 1), inner_neg_right]
  ring

variable [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation I M}
  (hpos : IsPositiveAtlas o A) (hB : P.IsConnection B) (hB' : P.IsConnection B')
  (hη : (MetricBundle.trivial (frameCover (I := I) g ho hA).toMetricFrame ℝ).forms.forms.IsSmooth
    fun p => dualForm ((frameCover (I := I) g ho hA).toMetricFrame.formComponents η p))
include hpos hB' hη

/-- The integral of the density of the surface class. -/
private theorem integral_surface {Ω : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : HasCoefficient Ω fun i x =>
      ∑ k, chartComponent η i x k * slantTwoForm B' b c γ i x (k + 1) (k + 2))
    (hb : P.IsOneForm b) (hc : P.IsOneForm c) (hγ : P.IsZeroForm γ) :
    Manifold.integral I o Ω =
    -(1 / (4 * Real.pi ^ 2)) * ∫ p, ∑ j, ∑ k, dualForm
        ((frameCover (I := I) g ho hA).toMetricFrame.formComponents η p) j k *
      (⟪toSection (I := I) g ho hA γ p, (quaternionBundle (I := I) g ho hA hB).curvature
        (toForm (I := I) g ho hA (B' - B)) j k p⟫ - 2 * ⟪toForm (I := I) g ho hA b p j,
          toForm (I := I) g ho hA c p k⟫) ∂(frameCover (I := I) g ho hA).toMetricFrame.volume := by
  refine (integral_of_hasCoefficient g ho hA hpos hΩ (fun i x hx =>
    sum_chartComponent_mul (I := I) g ho hA (η := η) hB hB' hb hc hγ hx)
      (continuous_const.mul ?_)).trans (integral_const_mul _ _)
  exact continuous_density hη (isSmooth_toSection g ho hA hB hγ)
    (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) (isSmooth_toForm g ho hA hB hb)
    (isSmooth_toForm g ho hA hB hc)

variable
  (hirr : (quaternionBundle (I := I) g ho hA hB).IsIrreducible (toForm (I := I) g ho hA (B' - B)))
  {v : Fin 2 → FrameOneForm A} {r : ℝ}
include hirr

/-- **The class of a surface** at an irreducible connection. -/
theorem eq_of_isDualClassValue (h : IsDualClassValue g P o η B' v r) :
    r = -(1 / (4 * Real.pi ^ 2)) * (quaternionBundle (I := I) g ho hA hB).surfaceValue
      (toForm g ho hA (B' - B)) (fun p => dualForm
        ((frameCover (I := I) g ho hA).toMetricFrame.formComponents η p))
          (toForm (I := I) g ho hA (v 0)) (toForm (I := I) g ho hA (v 1)) := by
  obtain ⟨-, -, -, c, γ, Ω, hc, hγ, hΩ, rfl⟩ := h
  have h1 l := toForm_of_isHorizontalPart (I := I) g ho hA hB hB' hirr (hc l)
  have h2 := toSection_of_isVerticalCurvature (I := I) g ho hA hB hB' hirr (hc 0).1 (hc 1).1 hγ
  rw [h1, h1] at h2
  refine (integral_surface (I := I) g ho hA hpos hB hB' hη hΩ (hc 0).1 (hc 1).1 hγ.1).trans ?_
  rw [h1, h1, h2]
  rfl

/-- **The class of a surface has a value** on all tangent vectors. -/
theorem isDualClassValue (hη' : IsSmoothForm I η ∧ Manifold.extDeriv I η = 0)
    (hv : ∀ l, P.IsOneForm (v l)) : IsDualClassValue g P o η B' v
    (-(1 / (4 * Real.pi ^ 2)) * (quaternionBundle (I := I) g ho hA hB).surfaceValue
      (toForm g ho hA (B' - B)) (fun p => dualForm
        ((frameCover (I := I) g ho hA).toMetricFrame.formComponents η p))
          (toForm (I := I) g ho hA (v 0)) (toForm (I := I) g ho hA (v 1))) := by
  have hc l := isHorizontalPart_ofForm (I := I) g ho hA hB hB' hirr (hv l)
  have hγ := isVerticalCurvature_ofSection (I := I) g ho hA hB hB' hirr (hc 0).1 (hc 1).1
  obtain ⟨Ω, hΩ⟩ := exists_hasCoefficient (I := I) g ho hA (φ := fun p => _ * ∑ j, ∑ k,
    dualForm ((frameCover (I := I) g ho hA).toMetricFrame.formComponents η p) j k *
      (⟪toSection (I := I) g ho hA _ p, (quaternionBundle (I := I) g ho hA hB).curvature _ j k p⟫ -
        2 * ⟪toForm (I := I) g ho hA _ p j, toForm (I := I) g ho hA _ p k⟫)) fun i x hx =>
    sum_chartComponent_mul (I := I) g ho hA hB hB' (hc 0).1 (hc 1).1 hγ.1 hx
  obtain ⟨r, h⟩ : ∃ r, IsDualClassValue g P o η B' v r :=
    ⟨_, hη', (isIrreducible_toForm_iff g ho hA hB hB').1 hirr, hv, _, _, Ω, hc, hγ, hΩ, rfl⟩
  rwa [← eq_of_isDualClassValue (I := I) g ho hA hpos hB hB' hη hirr h]

omit hη

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] hB' hirr in
/-- The volume form of a positive atlas has the density as its coefficient. -/
private theorem volumeCoefficient_eq {x : Coord 3} (hx : x ∈ A.domain i) :
    volumeCoefficient g o i x = Real.sqrt (g.gram i x).det :=
  (congrArg (· * _) ((hpos i).2 x hx)).trans (one_mul _)

/-- The universal four-form at a point on four vectors with the vertical curvatures `γ`. -/
private def fourForm (γ : Fin 4 → Fin 4 → FrameZeroForm A) (p : M) : ℝ :=
  -(1 / (2 * Real.pi ^ 2)) *
    (⟪toSection (I := I) g ho hA (γ 0 1) p, toSection (I := I) g ho hA (γ 2 3) p⟫ -
      ⟪toSection (I := I) g ho hA (γ 0 2) p, toSection (I := I) g ho hA (γ 1 3) p⟫ +
        ⟪toSection (I := I) g ho hA (γ 0 3) p, toSection (I := I) g ho hA (γ 1 2) p⟫)

omit [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] hB' hirr in
/-- The coefficient of the class of a point. -/
private theorem volumeCoefficient_mul {γ : Fin 4 → Fin 4 → FrameZeroForm A}
    (hγ : ∀ l m, P.IsZeroForm (γ l m)) (i : A.Index) (x : Coord 3) (hx : x ∈ A.domain i) :
    volumeCoefficient g o i x * slantFunction γ i x =
      Real.sqrt (g.gram i x).det * fourForm (I := I) g ho hA γ (A.chart i x) := by
  have h3 (l m l' m' : Fin 4) :
      innerEnd (γ l m i x) (γ l' m' i x) = 4 * ⟪toSection (I := I) g ho hA (γ l m) (A.chart i x),
        toSection (I := I) g ho hA (γ l' m') (A.chart i x)⟫ := by
    have hp : A.chart i x ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
    rw [← (chartTurn (I := I) g ho hA P i (A.chart i x)).inner_map_map,
      chartTurn_toSection g ho hA (hγ l m) hp, chartTurn_toSection g ho hA (hγ l' m') hp,
      inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx,
      inner_spinValue ((hγ l m).2.2.1 i x) ((hγ l' m').2.2.1 i x)]
    ring
  rw [volumeCoefficient_eq g hpos hx]
  simp only [slantFunction, h3, fourForm]
  ring

/-- **The class of a point** at an irreducible connection. -/
theorem eq_of_isPointClassValue {v : Fin 4 → FrameOneForm A}
    (h : IsPointClassValue g P o B' v r) : r = -(1 / (2 * Real.pi ^ 2)) *
      ⨍ p, (quaternionBundle (I := I) g ho hA hB).pointValue (toForm g ho hA (B' - B))
        (fun l => toForm (I := I) g ho hA (v l)) p
          ∂(frameCover (I := I) g ho hA).toMetricFrame.volume := by
  obtain ⟨-, -, -, c, γ, V, Ω, hc, hγ, hV, hΩ, rfl⟩ := h
  have h1 l := toForm_of_isHorizontalPart (I := I) g ho hA hB hB' hirr (hc l)
  have h2 l m := toSection_of_isVerticalCurvature (I := I) g ho hA hB hB' hirr (hc l).1 (hc m).1
    (hγ l m)
  have hs l m := isSmooth_toSection (I := I) g ho hA hB (hγ l m).1
  have h4 (l m l' m' : Fin 4) : Continuous fun p => ⟪toSection (I := I) g ho hA (γ l m) p,
      toSection (I := I) g ho hA (γ l' m') p⟫ := ((hs l m).contMDiff_inner (hs l' m')).continuous
  rw [integral_of_hasCoefficient (I := I) g ho hA hpos hΩ
      (volumeCoefficient_mul g ho hA hpos fun l m => (hγ l m).1)
      (continuous_const.mul (((h4 _ _ _ _).sub (h4 _ _ _ _)).add (h4 _ _ _ _))),
    integral_of_hasCoefficient (I := I) g ho hA hpos hV (φ := fun _ => 1) (fun i x hx =>
      (volumeCoefficient_eq g hpos hx).trans (mul_one _).symm)
      continuous_const, average_eq, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
  simp only [fourForm, h2, h1]
  rw [integral_const_mul, mul_div_assoc, div_eq_inv_mul _ (Measure.real _ _)]
  rfl

/-- **The class of a point has a value** on all tangent vectors. -/
theorem isPointClassValue [ConnectedSpace M] {v : Fin 4 → FrameOneForm A}
    (hv : ∀ l, P.IsOneForm (v l)) :
    IsPointClassValue g P o B' v (-(1 / (2 * Real.pi ^ 2)) *
      ⨍ p, (quaternionBundle (I := I) g ho hA hB).pointValue (toForm g ho hA (B' - B))
        (fun l => toForm (I := I) g ho hA (v l)) p
          ∂(frameCover (I := I) g ho hA).toMetricFrame.volume) := by
  have hc l := isHorizontalPart_ofForm (I := I) g ho hA hB hB' hirr (hv l)
  have hγ l m := isVerticalCurvature_ofSection (I := I) g ho hA hB hB' hirr (hc l).1 (hc m).1
  obtain ⟨V, hV⟩ := exists_hasCoefficient (I := I) g ho hA (φ := fun _ => 1) fun i x hx =>
    (volumeCoefficient_eq g hpos hx).trans (mul_one _).symm
  obtain ⟨Ω, hΩ⟩ := exists_hasCoefficient (I := I) g ho hA
    (volumeCoefficient_mul (I := I) g ho hA hpos fun l m => (hγ l m).1)
  obtain ⟨r, h⟩ : ∃ r, IsPointClassValue g P o B' v r :=
    ⟨_, ‹_›, (isIrreducible_toForm_iff g ho hA hB hB').1 hirr, hv, _, _, V, Ω, hc, hγ, hV, hΩ,
      rfl⟩
  rwa [← eq_of_isPointClassValue (I := I) g ho hA hpos hB hB' hirr h]

end FurtherProofs.InstantonKnot.Official
