/-
The twisted odd signature operator read in a chart as a system of Dirac type.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Basic
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Lemmas.Manifold.HodgeStarTopForms
import Canon.Lemmas.Manifold.MetricChartFrame
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# The twisted signature operator in a chart

Let `q` be a smooth positively oriented orthonormal frame over a chart of a Riemannian
three-manifold. A pair of a one-form and a three-form is read in the chart as the map with values
in four copies of the coefficients given by the values of the forms on the frame. In this reading
the twisted signature operator is a first order system whose symbol is made of the three matrices
of quaternion multiplication.

## Main results

* `Gauge.chartRead_twistedSignature`: the operator in a chart.
* `Gauge.inner_chartSymbol_add_inner`: the symbol is of Dirac type.
* `Gauge.inner_chartSymbol_left`: the symbol is skew.
-/

open Module Set
open scoped RealInnerProductSpace Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

section Blocks

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The endomorphism of four copies of `W` with a given matrix of endomorphisms of `W`. -/
def blockMap (A : Matrix (Fin 4) (Fin 4) (W →L[ℝ] W)) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  ∑ i, ∑ j, (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => W)).symm :
    (Fin 4 → W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => W) i)).comp
        ((A i j).comp (PiLp.proj 2 (fun _ : Fin 4 => W) j))

/-- The components of the value of a block endomorphism. -/
theorem blockMap_apply (A : Matrix (Fin 4) (Fin 4) (W →L[ℝ] W))
    (v : PiLp 2 (fun _ : Fin 4 => W)) (i : Fin 4) : blockMap A v i = ∑ j, A i j (v j) := by
  simp [blockMap, Pi.single_apply, Finset.sum_apply]

/-- Block endomorphisms with smooth entries are smooth. -/
theorem contDiffOn_blockMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {A : E → Matrix (Fin 4) (Fin 4) (W →L[ℝ] W)}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) U) :
    ContDiffOn ℝ ∞ (fun z => blockMap (A z)) U := by
  simp only [blockMap]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    contDiffOn_const.clm_comp ((hA i j).clm_comp contDiffOn_const)

/-- The matrices of the symbol in the frame. -/
def signatureMatrix : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]]

variable (W) in
/-- The three constant parts of the symbol. -/
def signatureSymbol (k : Fin 3) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  blockMap (Matrix.of fun i j => signatureMatrix k i j • (1 : W →L[ℝ] W))

/-- The components of the value of a constant part of the symbol. -/
theorem signatureSymbol_apply (k : Fin 3) (v : PiLp 2 (fun _ : Fin 4 => W)) (i : Fin 4) :
    signatureSymbol W k v i = ∑ j, signatureMatrix k i j • v j := by
  simp [signatureSymbol, blockMap_apply]

/-- The constant parts of the symbol are skew. -/
theorem inner_signatureSymbol_left (k : Fin 3) (p r : PiLp 2 (fun _ : Fin 4 => W)) :
    ⟪signatureSymbol W k p, r⟫ = -⟪p, signatureSymbol W k r⟫ := by
  simp only [PiLp.inner_apply, signatureSymbol_apply, Fin.sum_univ_four]
  fin_cases k <;> simp [signatureMatrix] <;> ring

/-- The constant parts of the symbol satisfy the Clifford relations. -/
theorem inner_signatureSymbol_add_inner (k l : Fin 3) (p r : PiLp 2 (fun _ : Fin 4 => W)) :
    ⟪signatureSymbol W k p, signatureSymbol W l r⟫ +
      ⟪signatureSymbol W l p, signatureSymbol W k r⟫ = if k = l then 2 * ⟪p, r⟫ else 0 := by
  simp only [PiLp.inner_apply, signatureSymbol_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp [signatureMatrix] <;> ring

end Blocks

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable (W) in
/-- The coefficient of a coordinate derivative in the operator read in a chart with a frame. -/
def chartSymbol (q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3)) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  ∑ k, q k z i • signatureSymbol W k

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
  (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
  (q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- The component along `q m` of the bracket of `q j` and `q k`. -/
def frameBracket (z : EuclideanSpace ℝ (Fin 3)) (j k m : Fin 3) : ℝ :=
  Manifold.metricInChart g x₀ z (fderiv ℝ (q k) z (q j z) - fderiv ℝ (q j) z (q k z)) (q m z)

/-- The term of order zero of the operator read in a chart with a frame. -/
def chartZeroOrder (z : EuclideanSpace ℝ (Fin 3)) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  let c := fun j k m => frameBracket g x₀ q z j k m • (1 : W →L[ℝ] W)
  let φ := fun k => Manifold.formInChartB (𝓡 3) x₀ Φ z ![q k z]
  blockMap
    !![-c 1 2 0, -c 1 2 1 - φ 2, -c 1 2 2 + φ 1, -φ 0;
      -c 2 0 0 + φ 2, -c 2 0 1, -c 2 0 2 - φ 0, -φ 1;
      -c 0 1 0 - φ 1, -c 0 1 1 + φ 0, -c 0 1 2, -φ 2;
      φ 0 + ∑ j, c j 0 j, φ 1 + ∑ j, c j 1 j, φ 2 + ∑ j, c j 2 j, 0]

variable (W) in
/-- A pair of a one-form and a three-form read in a chart with a frame. -/
def chartRead :
    (((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) ×
        ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) → PiLp 2 (fun _ : Fin 4 => W)) where
  toFun p z := WithLp.toLp 2 ![Manifold.formInChartB (𝓡 3) x₀ p.1 z ![q 0 z],
    Manifold.formInChartB (𝓡 3) x₀ p.1 z ![q 1 z], Manifold.formInChartB (𝓡 3) x₀ p.1 z ![q 2 z],
    Manifold.formInChartB (𝓡 3) x₀ p.2 z ![q 0 z, q 1 z, q 2 z]]
  map_add' p r := by
    funext z
    ext i
    fin_cases i <;> simp [Manifold.formInChart_add]
  map_smul' c p := by
    funext z
    ext i
    fin_cases i <;> simp [Manifold.formInChart_smul]

variable {g o x₀ Φ q}

/-- An alternating map applied to smooth families of vectors is smooth. -/
theorem contDiffOn_alternating_apply {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    {α : E → V [⋀^Fin n]→L[ℝ] G} {v : E → Fin n → V} {U : Set E}
    (hα : ContDiffOn ℝ ∞ α U) (hv : ∀ i, ContDiffOn ℝ ∞ (fun z => v z i) U) :
    ContDiffOn ℝ ∞ (fun z => α z (v z)) U :=
  (ContinuousLinearMap.cpolynomialOn_uncurry_of_multilinear
    (f := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
      (V [⋀^Fin n]→L[ℝ] G) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => V) G))
    (s := univ)).contDiffOn.comp (hα.prodMk (contDiffOn_pi.2 hv)) fun _ _ => mem_univ _

/-- The symbol of a smooth frame is smooth. -/
theorem contDiffOn_chartSymbol {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hq : ∀ i, ContDiffOn ℝ ∞ (q i) U) (i : Fin 3) : ContDiffOn ℝ ∞ (chartSymbol W q i) U :=
  ContDiffOn.sum fun k _ => ((contDiffOn_piLp 2).1 (hq k) i).smul contDiffOn_const

/-- The symbol is skew. -/
theorem inner_chartSymbol_left (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3))
    (p r : PiLp 2 (fun _ : Fin 4 => W)) :
    ⟪chartSymbol W q i z p, r⟫ = -⟪p, chartSymbol W q i z r⟫ := by
  simp [chartSymbol, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_signatureSymbol_left, Finset.sum_neg_distrib]

/-- The symbol is of Dirac type, with Gram matrix `∑ k, q k z i * q k z j`. -/
theorem inner_chartSymbol_add_inner (i j : Fin 3) (z : EuclideanSpace ℝ (Fin 3))
    (p r : PiLp 2 (fun _ : Fin 4 => W)) :
    ⟪chartSymbol W q i z p, chartSymbol W q j z r⟫ +
      ⟪chartSymbol W q j z p, chartSymbol W q i z r⟫ =
        2 * (∑ k, q k z i * q k z j) * ⟪p, r⟫ := by
  have h := fun k l => inner_signatureSymbol_add_inner (W := W) k l p r
  simp only [chartSymbol, Fin.sum_univ_three, add_apply, smul_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  linear_combination (q 0 z i * q 0 z j) * ((h 0 0).trans (if_pos rfl)) +
    (q 1 z i * q 1 z j) * ((h 1 1).trans (if_pos rfl)) +
    (q 2 z i * q 2 z j) * ((h 2 2).trans (if_pos rfl)) +
    (q 0 z i * q 1 z j) * ((h 0 1).trans (if_neg (by decide))) +
    (q 1 z i * q 0 z j) * ((h 1 0).trans (if_neg (by decide))) +
    (q 0 z i * q 2 z j) * ((h 0 2).trans (if_neg (by decide))) +
    (q 2 z i * q 0 z j) * ((h 2 0).trans (if_neg (by decide))) +
    (q 1 z i * q 2 z j) * ((h 1 2).trans (if_neg (by decide))) +
    (q 2 z i * q 1 z j) * ((h 2 1).trans (if_neg (by decide)))

variable (hq : ∀ i, ContDiffOn ℝ ∞ (q i) (extChartAt (𝓡 3) x₀).target)

include hq in
/-- The components of the brackets of a smooth frame are smooth. -/
theorem contDiffOn_frameBracket (j k m : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => frameBracket g x₀ q z j k m) (extChartAt (𝓡 3) x₀).target := by
  have hT : IsOpen (extChartAt (𝓡 3) x₀).target := isOpen_extChartAt_target x₀
  exact Manifold.contDiffOn_metricInChart
    ((((hq k).fderiv_of_isOpen hT (by simp)).clm_apply (hq j)).sub
      (((hq j).fderiv_of_isOpen hT (by simp)).clm_apply (hq k))) (hq m)

include hq in
/-- The term of order zero is smooth. -/
theorem contDiffOn_chartZeroOrder (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) :
    ContDiffOn ℝ ∞ (chartZeroOrder g x₀ Φ q) (extChartAt (𝓡 3) x₀).target := by
  have hc : ∀ j k m, ContDiffOn ℝ ∞ (fun z => frameBracket g x₀ q z j k m • (1 : W →L[ℝ] W))
      (extChartAt (𝓡 3) x₀).target := fun j k m =>
    (contDiffOn_frameBracket hq j k m).smul contDiffOn_const
  have hφ : ∀ k, ContDiffOn ℝ ∞ (fun z => Manifold.formInChartB (𝓡 3) x₀ Φ z ![q k z])
      (extChartAt (𝓡 3) x₀).target := fun k =>
    contDiffOn_alternating_apply (hΦ x₀) fun i => by fin_cases i; exact hq k
  refine contDiffOn_blockMap fun i j => ?_
  have hs : ∀ k, ContDiffOn ℝ ∞ (fun z => ∑ j, frameBracket g x₀ q z j k j • (1 : W →L[ℝ] W))
      (extChartAt (𝓡 3) x₀).target := fun k => ContDiffOn.sum fun j _ => hc j k j
  fin_cases i <;> fin_cases j
  exacts [(hc 1 2 0).neg, (hc 1 2 1).neg.sub (hφ 2), (hc 1 2 2).neg.add (hφ 1), (hφ 0).neg,
    (hc 2 0 0).neg.add (hφ 2), (hc 2 0 1).neg, (hc 2 0 2).neg.sub (hφ 0), (hφ 1).neg,
    (hc 0 1 0).neg.sub (hφ 1), (hc 0 1 1).neg.add (hφ 0), (hc 0 1 2).neg, (hφ 2).neg,
    (hφ 0).add (hs 0), (hφ 1).add (hs 1), (hφ 2).add (hs 2), contDiffOn_const]

include hq in
/-- A pair of smooth forms is read as a smooth map. -/
theorem contDiffOn_chartRead {a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W}
    {b : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W}
    (ha : Manifold.IsSmoothForm (𝓡 3) a) (hb : Manifold.IsSmoothForm (𝓡 3) b) :
    ContDiffOn ℝ ∞ (chartRead W x₀ q (a, b)) (extChartAt (𝓡 3) x₀).target := by
  have h1 : ∀ k, ContDiffOn ℝ ∞ (fun z => Manifold.formInChartB (𝓡 3) x₀ a z ![q k z])
      (extChartAt (𝓡 3) x₀).target := fun k =>
    contDiffOn_alternating_apply (ha x₀) fun i => by fin_cases i; exact hq k
  refine contDiffOn_piLp' 2 fun r => ?_
  fin_cases r
  exacts [h1 0, h1 1, h1 2, contDiffOn_alternating_apply (hb x₀) fun i => by
    fin_cases i <;> exact hq _]

variable (hB : ∀ z ∈ (extChartAt (𝓡 3) x₀).target,
  ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z)),
    (∀ i, B i = tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      ((extChartAt (𝓡 3) x₀).symm z) (q i z)) ∧
    (∀ i j, g.inner ((extChartAt (𝓡 3) x₀).symm z) (B i) (B j) = if i = j then 1 else 0) ∧
    (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun ((extChartAt (𝓡 3) x₀).symm z))

include hB in
/-- The frame is linearly independent. -/
theorem linearIndependent_frame {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) : LinearIndependent ℝ fun k => q k z := by
  obtain ⟨B, hB1, -⟩ := hB z hz
  refine LinearIndependent.of_comp (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
    ((extChartAt (𝓡 3) x₀).symm z)).toLinearMap ?_
  have h := B.linearIndependent
  rwa [show ⇑B = fun i => tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      ((extChartAt (𝓡 3) x₀).symm z) (q i z) from funext hB1] at h

include hB in
/-- A vector is the sum of its components along the frame. -/
theorem sum_metricInChart_smul_frame {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ m, Manifold.metricInChart g x₀ z v (q m z) • q m z = v := by
  let c := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_frame hB hz)
    (by simp)
  obtain ⟨B, hB1, hB2, -⟩ := hB z hz
  have hm : ∀ m, Manifold.metricInChart g x₀ z v (q m z) = c.repr v m := fun m => by
    conv_lhs => rw [← c.sum_repr v]
    simp only [c, coe_basisOfLinearIndependentOfCardEqFinrank, Manifold.metricInChart_sum_left,
      Manifold.metricInChart_smul_left]
    have : ∀ n, Manifold.metricInChart g x₀ z (q n z) (q m z) = if n = m then 1 else 0 :=
      fun n => by rw [Manifold.metricInChart, ← hB1, ← hB1]; exact hB2 n m
    simp [this]
  simp only [hm]
  conv_rhs => rw [← c.sum_repr v]
  simp [c]

include hB in
/-- The Gram matrix of the symbol is positive definite. -/
theorem sum_gram_inner_pos {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : Fin 3 → V} (hp : p ≠ 0) :
    0 < ∑ i, ∑ j, (∑ k, q k z i * q k z j) * ⟪p i, p j⟫ := by
  have he : ∑ i, ∑ j, (∑ k, q k z i * q k z j) * ⟪p i, p j⟫ =
      ∑ k, ‖∑ i, q k z i • p i‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, Fin.sum_univ_three, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) fun h => hp ?_
  have h0 : ∀ k, ∑ i, q k z i • p i = 0 := fun k => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h.symm k
      (Finset.mem_univ k)
  funext l
  have hl := sum_metricInChart_smul_frame hB hz (EuclideanSpace.basisFun (Fin 3) ℝ l)
  set L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] V :=
    ∑ i, ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap).smulRight (p i) with hL
  have := congrArg L hl
  simp only [map_sum, map_smul] at this
  simp [hL, h0, ite_smul] at this
  exact this.symm

/-- The value of a one-form at a point on a vector given in the chart. -/
theorem formInChartB_apply_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V) (z v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.formInChartB (𝓡 3) x₀ η z ![v] = η ((extChartAt (𝓡 3) x₀).symm z)
      ![tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
        ((extChartAt (𝓡 3) x₀).symm z) v] := by
  rw [Manifold.formInChart_apply]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The value of a two-form at a point on vectors given in the chart. -/
theorem formInChartB_apply_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V) (z v w : EuclideanSpace ℝ (Fin 3)) :
    Manifold.formInChartB (𝓡 3) x₀ η z ![v, w] = η ((extChartAt (𝓡 3) x₀).symm z)
      ![tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z) v,
        tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z) w] := by
  rw [Manifold.formInChart_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The value of a three-form at a point on vectors given in the chart. -/
theorem formInChartB_apply_three {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] V)
    (z u v w : EuclideanSpace ℝ (Fin 3)) :
    Manifold.formInChartB (𝓡 3) x₀ η z ![u, v, w] = η ((extChartAt (𝓡 3) x₀).symm z)
      ![tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z) u,
        tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z) v,
        tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z) w] := by
  rw [Manifold.formInChart_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
include hq hB in
/-- **The twisted signature operator in a chart** is the first order system with coefficients
`Gauge.chartSymbol` and `Gauge.chartZeroOrder`. -/
theorem chartRead_twistedSignature (p : twistedPairs g o W) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    chartRead W x₀ q (twistedSignature Φ g o p) z =
      (∑ i, chartSymbol W q i z
        (fderiv ℝ (chartRead W x₀ q p.1) z (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
        chartZeroOrder g x₀ Φ q z (chartRead W x₀ q p.1 z) := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hsa, hsb⟩ := p
  change Manifold.IsSmoothForm (𝓡 3) (Manifold.hodgeStar g o 2 a) at hsa
  change Manifold.IsSmoothForm (𝓡 3) (Manifold.hodgeStar g o 0 b) at hsb
  change Manifold.IsSmoothForm (𝓡 3) a at ha
  change Manifold.IsSmoothForm (𝓡 3) b at hb
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hnhds := (isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds hz
  have hdiff : ∀ {n : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin n]→L[ℝ] W},
      Manifold.IsSmoothForm (𝓡 3) η →
        DifferentiableAt ℝ (Manifold.formInChartB (𝓡 3) x₀ η) z := fun h =>
    ((h x₀).contDiffAt hnhds).differentiableAt (by simp)
  have hdq : ∀ k, DifferentiableAt ℝ (q k) z := fun k =>
    ((hq k).contDiffAt hnhds).differentiableAt (by simp)
  have hext : ∀ {n : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin n]→L[ℝ] W},
      Manifold.IsSmoothForm (𝓡 3) η → ∀ v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) η) z v =
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
            fderiv ℝ (Manifold.formInChartB (𝓡 3) x₀ η) z (v i) (i.removeNth v) :=
      fun {n η} h v => by
    rw [Manifold.formInChart_extDeriv h x₀ hz, ModelWithCorners.range_eq_univ,
      extDerivWithin_univ, extDeriv_apply (hdiff h)]
    simp only [fderiv_continuousAlternatingMap_apply_const_apply (hdiff h)]
  set α := Manifold.formInChartB (𝓡 3) x₀ a with hα
  set σ := Manifold.formInChartB (𝓡 3) x₀ (Manifold.hodgeStar g o 2 a) with hσ
  set f₀ := Manifold.formInChartB (𝓡 3) x₀ (Manifold.hodgeStar g o 0 b) with hf₀
  set φ := fun k => Manifold.formInChartB (𝓡 3) x₀ Φ z ![q k z] with hφ
  obtain ⟨B, hB1, hB2, hB3⟩ := hB z hz
  -- values of the two duals along the frame
  have hσu : ∀ i, ∀ y ∈ (extChartAt (𝓡 3) x₀).target,
      σ y ![q (i + 1) y, q (i + 2) y] = α y ![q i y] := fun i y hy => by
    obtain ⟨B', h1, h2, h3'⟩ := hB y hy
    rw [hσ, hα, formInChartB_apply_two, formInChartB_apply_one, ← h1, ← h1, ← h1]
    exact Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B' h2 h3' a i
  have hfb : ∀ y ∈ (extChartAt (𝓡 3) x₀).target,
      f₀ y ![] = Manifold.formInChartB (𝓡 3) x₀ b y ![q 0 y, q 1 y, q 2 y] := fun y hy => by
    obtain ⟨B', h1, h2, h3'⟩ := hB y hy
    rw [hf₀, formInChartB_apply_three, ← h1, ← h1, ← h1,
      ← Manifold.hodgeStar_three_form_apply_orthonormal_basis g o h3 B' h2 h3' b,
      Manifold.formInChart_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  -- derivatives of the reading
  set u := fun k y => α y ![q k y] with hu
  set f := fun y => Manifold.formInChartB (𝓡 3) x₀ b y ![q 0 y, q 1 y, q 2 y] with hf
  have hR : DifferentiableAt ℝ (chartRead W x₀ q (a, b)) z :=
    ((contDiffOn_chartRead hq ha hb).contDiffAt hnhds).differentiableAt (by simp)
  have hcomp : ∀ w r, fderiv ℝ (chartRead W x₀ q (a, b)) z w r =
      fderiv ℝ (fun y => chartRead W x₀ q (a, b) y r) z w := fun w r => by
    exact (DFunLike.congr_fun ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => W) r).hasFDerivAt.comp z
      hR.hasFDerivAt).fderiv w).symm
  have hprod : ∀ k w, fderiv ℝ (u k) z w =
      fderiv ℝ α z w ![q k z] + α z ![fderiv ℝ (q k) z w] := fun k w => by
    refine (fderiv_continuousAlternatingMap_apply_apply (g := fun i y => ![q k y] i)
      (hdiff ha) (fun i => by fin_cases i; exact hdq k) w).trans ?_
    rw [Fin.sum_univ_one]
    refine congrArg₂ (· + ·) rfl (congrArg (α z) ?_)
    funext i
    fin_cases i
    simp
  have hprod2 : ∀ i w, fderiv ℝ (u i) z w = fderiv ℝ σ z w ![q (i + 1) z, q (i + 2) z] +
      (σ z ![fderiv ℝ (q (i + 1)) z w, q (i + 2) z] +
        σ z ![q (i + 1) z, fderiv ℝ (q (i + 2)) z w]) := fun i w => by
    have he : u i =ᶠ[nhds z] fun y => σ y ![q (i + 1) y, q (i + 2) y] :=
      Filter.eventually_of_mem hnhds fun y hy => (hσu i y hy).symm
    rw [he.fderiv_eq]
    refine (fderiv_continuousAlternatingMap_apply_apply
      (g := fun j y => ![q (i + 1) y, q (i + 2) y] j) (hdiff hsa)
      (fun j => by fin_cases j <;> exact hdq _) w).trans ?_
    rw [Fin.sum_univ_two]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (congrArg (σ z) ?_) (congrArg (σ z) ?_)) <;>
    · funext j
      fin_cases j <;> simp
  have hf' : ∀ w, fderiv ℝ f z w = fderiv ℝ f₀ z w ![] := fun w => by
    have he : f =ᶠ[nhds z] fun y => f₀ y ![] :=
      Filter.eventually_of_mem hnhds fun y hy => (hfb y hy).symm
    rw [he.fderiv_eq]
    exact fderiv_continuousAlternatingMap_apply_const_apply (hdiff hsb) _ _
  set d := fun j k m => Manifold.metricInChart g x₀ z (fderiv ℝ (q k) z (q j z)) (q m z) with hd
  have hdexp : ∀ j k, fderiv ℝ (q k) z (q j z) = ∑ m, d j k m • q m z := fun j k =>
    (sum_metricInChart_smul_frame hB hz _).symm
  have hc : ∀ j k m, frameBracket g x₀ q z j k m = d j k m - d k j m := fun j k m => by
    simp only [frameBracket, hd, sub_eq_add_neg, Manifold.metricInChart_add_left,
      ← neg_one_smul ℝ (fderiv ℝ (q j) z (q k z)), Manifold.metricInChart_smul_left]
    ring
  -- alternating maps on the frame
  have hlin1 : ∀ j k, α z ![fderiv ℝ (q k) z (q j z)] = ∑ m, d j k m • u m z := fun j k => by
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] W :=
      { toFun := fun v => α z ![v]
        map_add' := (α z).toAlternatingMap.map_vecCons_add ![]
        map_smul' := (α z).toAlternatingMap.map_vecCons_smul ![] }
    change L _ = _
    rw [hdexp, map_sum]
    simp only [map_smul]
    rfl
  have hswap : ∀ (ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] W) v w,
      ζ ![v, w] = -ζ ![w, v] := fun ζ v w => by
    have h := ζ.toAlternatingMap.map_swap ![w, v] (i := 0) (j := 1) (by decide)
    have h' : (![w, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, w] := by
      funext j
      fin_cases j <;> simp
    rwa [h'] at h
  have hlin2 : ∀ j k l, σ z ![fderiv ℝ (q k) z (q j z), q l z] =
      ∑ m, d j k m • σ z ![q m z, q l z] := fun j k l => by
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] W :=
      { toFun := fun v => σ z ![v, q l z]
        map_add' := (σ z).toAlternatingMap.map_vecCons_add ![q l z]
        map_smul' := (σ z).toAlternatingMap.map_vecCons_smul ![q l z] }
    change L _ = _
    rw [hdexp, map_sum]
    simp only [map_smul]
    rfl
  have hdiag : ∀ m, σ z ![q m z, q m z] = 0 := fun m =>
    (σ z).map_eq_zero_of_eq ![q m z, q m z] (i := 0) (j := 1) rfl (by decide)
  have s12 : σ z ![q 1 z, q 2 z] = u 0 z := hσu 0 z hz
  have s20 : σ z ![q 2 z, q 0 z] = u 1 z := hσu 1 z hz
  have s01 : σ z ![q 0 z, q 1 z] = u 2 z := hσu 2 z hz
  -- the rows of the operator
  have hrow : ∀ i j k, i + 1 = j → i + 2 = k → Manifold.formInChartB (𝓡 3) x₀
      (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ a) -
        twistedExtDeriv Φ (Manifold.hodgeStar g o 0 b)) z ![q i z] =
      fderiv ℝ (u k) z (q j z) - fderiv ℝ (u j) z (q k z) -
        ∑ m, frameBracket g x₀ q z j k m • u m z + φ j (u k z) - φ k (u j z) -
        (fderiv ℝ f z (q i z) + φ i (f z)) := by
    rintro i j k rfl rfl
    have h1 : Manifold.formInChartB (𝓡 3) x₀ (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ a)) z
        ![q i z] = Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) a) z
          ![q (i + 1) z, q (i + 2) z] + (φ (i + 1) (u (i + 2) z) - φ (i + 2) (u (i + 1) z)) := by
      simp only [hφ, hu, hα, formInChartB_apply_one, ← hB1]
      rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB2 hB3, twistedExtDeriv,
        Pi.add_apply, ContinuousAlternatingMap.add_apply, Manifold.wedgeOne_apply_one]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [hB1, hB1]
      exact (formInChartB_apply_two _ _ _ _).symm
    have h2 : Manifold.formInChartB (𝓡 3) x₀ (twistedExtDeriv Φ (Manifold.hodgeStar g o 0 b)) z
        ![q i z] = Manifold.formInChartB (𝓡 3) x₀
          (Manifold.extDeriv (𝓡 3) (Manifold.hodgeStar g o 0 b)) z ![q i z] + φ i (f₀ z ![]) := by
      refine (formInChartB_apply_one _ z _).trans ?_
      rw [← hB1, twistedExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        Manifold.wedgeOne_apply_zero]
      refine congrArg₂ (· + ·) ?_ (congrArg₂ (fun (L : W →L[ℝ] W) v => L v) ?_ ?_)
      · rw [hB1]
        exact (formInChartB_apply_one _ z _).symm
      · rw [hB1]
        exact (formInChartB_apply_one Φ z _).symm
      · rw [hf₀, Manifold.formInChart_apply]
        exact congrArg _ (Subsingleton.elim _ _)
    have e0 : (0 : Fin 2).removeNth ![q (i + 1) z, q (i + 2) z] = ![q (i + 2) z] := by
      funext l; fin_cases l; rfl
    have e1 : (1 : Fin 2).removeNth ![q (i + 1) z, q (i + 2) z] = ![q (i + 1) z] := by
      funext l; fin_cases l; rfl
    have d1 : Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) a) z
        ![q (i + 1) z, q (i + 2) z] = fderiv ℝ α z (q (i + 1) z) ![q (i + 2) z] -
          fderiv ℝ α z (q (i + 2) z) ![q (i + 1) z] := by
      rw [hext ha]
      refine (Fin.sum_univ_two _).trans ?_
      rw [e0, e1]
      simp [sub_eq_add_neg, hα]
    have d0 : Manifold.formInChartB (𝓡 3) x₀
        (Manifold.extDeriv (𝓡 3) (Manifold.hodgeStar g o 0 b)) z ![q i z] =
          fderiv ℝ f₀ z (q i z) ![] := by
      rw [hext hsb]
      refine (Fin.sum_univ_one _).trans ?_
      rw [Subsingleton.elim (Fin.removeNth (0 : Fin 1) ![q i z]) ![]]
      simp [hf₀]
    rw [Manifold.formInChart_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, h1, h2,
      d1, d0, hfb z hz, hf']
    simp only [hprod, hlin1, hc, Fin.sum_univ_three, hf]
    module
  have hlast : Manifold.formInChartB (𝓡 3) x₀
      (twistedExtDeriv Φ (Manifold.hodgeStar g o 2 a)) z ![q 0 z, q 1 z, q 2 z] =
      ∑ i, (fderiv ℝ (u i) z (q i z) + φ i (u i z) +
        (∑ j, frameBracket g x₀ q z j i j) • u i z) := by
    have h1 : Manifold.formInChartB (𝓡 3) x₀
        (twistedExtDeriv Φ (Manifold.hodgeStar g o 2 a)) z ![q 0 z, q 1 z, q 2 z] =
        Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) (Manifold.hodgeStar g o 2 a)) z
            ![q 0 z, q 1 z, q 2 z] +
          (φ 0 (σ z ![q 1 z, q 2 z]) - φ 1 (σ z ![q 0 z, q 2 z]) +
            φ 2 (σ z ![q 0 z, q 1 z])) := by
      refine (formInChartB_apply_three _ z _ _ _).trans ?_
      simp only [hφ, hσ, formInChartB_apply_one, formInChartB_apply_two, ← hB1]
      rw [twistedExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        Manifold.wedgeOne_apply_two]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [hB1, hB1, hB1]
      exact (formInChartB_apply_three _ _ _ _ _).symm
    have e0 : (0 : Fin 3).removeNth ![q 0 z, q 1 z, q 2 z] = ![q 1 z, q 2 z] := by
      funext l; fin_cases l <;> rfl
    have e1 : (1 : Fin 3).removeNth ![q 0 z, q 1 z, q 2 z] = ![q 0 z, q 2 z] := by
      funext l; fin_cases l <;> rfl
    have e2 : (2 : Fin 3).removeNth ![q 0 z, q 1 z, q 2 z] = ![q 0 z, q 1 z] := by
      funext l; fin_cases l <;> rfl
    have h02 := hswap (fderiv ℝ σ z (q 1 z)) (q 0 z) (q 2 z)
    have s21 : σ z ![q 2 z, q 1 z] = -u 0 z := by rw [hswap, s12]
    have s02 : σ z ![q 0 z, q 2 z] = -u 1 z := by rw [hswap, s20]
    have s10 : σ z ![q 1 z, q 0 z] = -u 2 z := by rw [hswap, s01]
    have f1 : (1 : Fin 3) + 1 = 2 := rfl
    have f2 : (1 : Fin 3) + 2 = 0 := rfl
    have f3 : (2 : Fin 3) + 1 = 0 := rfl
    have f4 : (2 : Fin 3) + 2 = 1 := rfl
    rw [h1, hext hsa, Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2, hprod2, hprod2,
      hprod2, f1, f2, f3, f4, zero_add, zero_add,
      hswap (σ z) (q 1 z) (fderiv ℝ (q 2) z (q 0 z)),
      hswap (σ z) (q 2 z) (fderiv ℝ (q 0) z (q 1 z)),
      hswap (σ z) (q 0 z) (fderiv ℝ (q 1) z (q 2 z)), ← hσ]
    simp only [hlin2, hc, Fin.sum_univ_three, hdiag, s12, s20, s01, s21, s02, s10, h02,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
      even_two.neg_pow, one_pow, Matrix.cons_val, map_neg]
    module
  -- comparison
  have hsym : ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W),
      (∑ i, chartSymbol W q i z (L (EuclideanSpace.basisFun (Fin 3) ℝ i))) =
        ∑ k, signatureSymbol W k (L (q k z)) := by
    intro L
    have h : ∀ k, L (q k z) = ∑ i, q k z i • L (EuclideanSpace.basisFun (Fin 3) ℝ i) := fun k => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (q k z)]
      simp
    simp only [chartSymbol, FunLike.coe_sum, Finset.sum_apply, smul_apply, h, map_sum, map_smul]
    exact Finset.sum_comm
  have r0 := hrow 0 1 2 rfl rfl
  have r1 := hrow 1 2 0 rfl rfl
  have r2 := hrow 2 0 1 rfl rfl
  change chartRead W x₀ q (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ a) -
    twistedExtDeriv Φ (Manifold.hodgeStar g o 0 b),
    twistedExtDeriv Φ (Manifold.hodgeStar g o 2 a)) z = _
  rw [hsym]
  ext r
  rw [PiLp.add_apply]
  simp only [Fin.sum_univ_three, PiLp.add_apply, signatureSymbol_apply, hcomp, chartZeroOrder,
    blockMap_apply, Fin.sum_univ_four]
  fin_cases r <;>
    simp [chartRead, signatureMatrix, r0, r1, r2, hlast, hu, hf, hφ, hα, Fin.sum_univ_three] <;>
    module

end Chart

end Gauge

end
