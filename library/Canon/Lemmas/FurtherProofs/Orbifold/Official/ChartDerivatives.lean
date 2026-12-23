/-
The covariant derivatives of sections in the frames of the charts of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameVectors
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FunctionCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SectionValues

/-!
# Covariant derivatives in the frames of the charts

A section of the bundle of quaternion algebras over a bifold has a value in the frame of each chart
at each regular point.  The derivatives of these values are the covariant derivatives of the section
and the components of the connection.  The covariant derivatives are along the vectors of the
orthonormal frames, so a matrix enters which expresses the vectors of the coordinates by them.

## Main definitions

* `FurtherProofs.Orbifold.Official.sectionTurn`: the change of frames from the chosen point.
* `FurtherProofs.Orbifold.Official.coframe`: the vectors of the coordinates in the orthonormal
  frame.

## Main results

* `FurtherProofs.Orbifold.Official.coframe_mul_transpose`: their inner products.
* `FurtherProofs.Orbifold.Official.spinValue_eq_sectionTurn`: one-forms in a chart.
* `FurtherProofs.Orbifold.Official.pderiv_chartValue`: **derivatives of sections** in a chart.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (imQuaternion_vecPart spinCLM spinCLM_apply spin_bracket)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (chartFrame column coordinates coordinates_chartFrame
  det_root_pos quaternionTurn quaternionTurn_mul quaternionTurn_mul_apply quaternionTurn_one
  quaternionTurn_spinValue_of_mul re_add_imQuaternion_vecPart root root_mul_root transpose_root)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {i : A.Index} {x : Coord n} {p : Bifold A}

/-- The change of frames from the chosen point to a chart, at a regular point. -/
def sectionTurn (P : BifoldBundle A) (i : A.Index) (x : Coord n) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (P.transition (chosen i x).index i (chosen i x).coord x)

theorem sectionValue_eq (f : Bifold A → ℍ[ℝ]) (hp : A.chart i x = p) :
    sectionValue P f i x = sectionTurn P i x (f p) := by
  subst hp
  rfl

/-- The values in the chart of the chosen point. -/
private theorem sectionTurn_apply {t : End3} (hx : A.IsRegularPoint i x)
    (ht : t = P.transition i (chosen i x).index x (chosen i x).coord) (q : ℍ[ℝ]) :
    sectionTurn P i x (quaternionTurn t q) = q := by
  have h1 := isRegularPoint_chosen hx
  have h2 := chart_chosen i x
  rw [ht, sectionTurn, ← quaternionTurn_mul_apply (P.isRotation _ _ _ _ h1 hx h2)
    (P.isRotation _ _ _ _ hx h1 h2.symm), P.transition_comp _ _ _ _ _ _ hx h1 hx h2.symm h2,
    P.transition_self _ _ hx, quaternionTurn_one]

/-- A section of the adjoint bundle in a chart. -/
theorem sectionTurn_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) :
    sectionTurn P i x (toSection γ p) = spinValue (γ i x) := by
  obtain ⟨U, t, ht, hxU, hx', -⟩ := exists_isFrameChange_toChosen P hx.1
  have h1 := ht.mul_zeroForm hγ hxU
  rw [hx'] at h1
  have h2 := quaternionTurn_spinValue_of_mul (ht.isRotation hxU) (hγ.2.2.1 i x) h1
  rw [← sectionTurn_apply hx (hx' ▸ ht.apply_eq hxU hx.2) (spinValue (γ i x)), h2]
  subst hp
  rfl

/-- Real quaternions do not change. -/
private theorem sectionTurn_coe (c : ℝ) : sectionTurn P i x (c : ℍ[ℝ]) = c := by
  have h1 : sectionTurn P i x 1 = 1 := (mul_eq_left₀ (show sectionTurn P i x 1 ≠ 0 by simp)).1
    (by rw [sectionTurn, ← quaternionTurn_mul, mul_one])
  rw [← mul_one (c : ℍ[ℝ]), Quaternion.coe_mul_eq_smul, map_smul, h1]

variable (g : BifoldMetric A)

/-- The vectors of the coordinates of a chart, in terms of the vectors of the orthonormal frame. -/
def coframe (i : A.Index) (x : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  (jacobian (toChosen i x) x)ᵀ *
    (root (overMetric g) (chosen i x).index (chosen i x).coord)⁻¹

/-- **The inner products** of the vectors of the coordinates. -/
theorem coframe_mul_transpose (hx : x ∈ A.domain i) :
    coframe g i x * (coframe g i x)ᵀ = g.gram i x := by
  have hy := (chosen i x).coord_mem
  obtain ⟨h1, h2, h3, -⟩ := (exists_toChosen hx).choose_spec.choose_spec
  rw [← show toChosen i x = _ from dif_pos hx] at h1 h3
  rw [← g.gram_lift i _ _ _ h1 x h2, h3, coframe, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, transpose_root (overMetric g) hy, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (jacobian _ _), ← Matrix.mul_inv_rev,
    root_mul_root (overMetric g) hy]
  exact congrArg (fun a => _ * (a * _)) (Matrix.nonsing_inv_nonsing_inv _
    (g.posDef_gram _ _ hy).det_pos.ne'.isUnit)

variable (hA : ∀ i, Convex ℝ (A.domain i))

/-- A one-form on the vectors of the frame. -/
private theorem toForm_eq_sum (b : FrameOneForm A) (hp : A.chart i x = p) (j : Fin n) :
    toForm g hA b p j = spinValue (∑ ν, root (overMetric g) (chosen i x).index
      (chosen i x).coord ν j • b (chosen i x).index (chosen i x).coord ν) := by
  subst hp
  have h := formValue_over (overForm b) (chosen i x) ((overFrame g hA).frame j (chosen i x))
  rw [coordinates_overFrame] at h
  exact (toForm_over g hA (overForm b) (chosen i x) j).trans (congrArg spinValue h)

/-- **One-forms with values in the adjoint bundle** in a chart. -/
theorem spinValue_eq_sectionTurn {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) (μ : Fin n) : spinValue (b i x μ) =
      sectionTurn P i x (∑ j, coframe g i x μ j • toForm g hA b p j) := by
  obtain ⟨U, t, ht, hxU, hx', -⟩ := exists_isFrameChange_toChosen P hx.1
  have hy := (chosen i x).coord_mem
  have h1 := ht.mul_oneForm hb hxU μ
  rw [hx'] at h1
  have h2 := quaternionTurn_spinValue_of_mul (ht.isRotation hxU) (hb.2.2.1 i x μ) h1
  rw [← sectionTurn_apply hx (hx' ▸ ht.apply_eq hxU hx.2) (spinValue (b i x μ)), h2]
  have h3 : coframe g i x * (root (overMetric g) (chosen i x).index (chosen i x).coord)ᵀ =
      (jacobian (toChosen i x) x)ᵀ := by
    rw [transpose_root (overMetric g) hy, coframe]
    exact Matrix.nonsing_inv_mul_cancel_right _ _ (det_root_pos (overMetric g) hy).ne'.isUnit
  refine congrArg _ ((map_sum spinCLM _ _).trans (Eq.symm ?_))
  simp only [toForm_eq_sum g hA b hp, ← spinCLM_apply, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun ν _ => ?_)
  rw [← Finset.sum_smul]
  exact congrArg (· • _) (congrFun (congrFun h3 μ) ν)

/-- **Limits of one-forms** in a chart. -/
theorem spinValue_eq_sectionTurn_of_tendsto {b : FrameOneForm A} {φ : ℕ → FrameOneForm A}
    (hφ : ∀ k, P.IsOneForm (φ k))
    (h : ∀ i, ∀ x ∈ A.domain i, Tendsto (fun k => φ k i x) atTop (𝓝 (b i x)))
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) (μ : Fin n) : spinValue (b i x μ) =
      sectionTurn P i x (∑ j, coframe g i x μ j • toForm g hA b p j) := by
  have h1 (j : Fin n) : Tendsto (fun k => toForm g hA (φ k) p j) atTop (𝓝 (toForm g hA b p j)) := by
    simp only [toForm_eq_sum g hA _ hp]
    exact (spinCLM.continuous.tendsto _).comp (tendsto_finsetSum _ fun ν _ =>
      (((continuous_apply ν).tendsto _).comp (h _ _ (chosen i x).coord_mem)).const_smul _)
  refine tendsto_nhds_unique ((spinCLM.continuous.tendsto _).comp
    (((continuous_apply μ).tendsto _).comp (h i x hx.1))) (Tendsto.congr (fun k =>
      (spinValue_eq_sectionTurn g hA (hφ k) hx hp μ).symm) ?_)
  exact ((sectionTurn P i x).continuous.tendsto _).comp
    (tendsto_finsetSum _ fun j _ => (h1 j).const_smul _)

variable (ho : A.IsOriented) {D : FrameOneForm A} (hD : P.IsConnection D)

/-- The covariant derivative of a section of the adjoint bundle in a chart. -/
private theorem sectionTurn_deriv_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) (μ : Fin n) : sectionTurn P i x
      (∑ j, coframe g i x μ j • (quaternionBundle g ho hA hD).deriv j (toSection γ) p) =
        spinValue (covDeriv D γ i x μ) := by
  have h1 := spinValue_eq_sectionTurn g hA (isOneForm_covDeriv hD hγ) hx hp μ
  rw [indicator_of_mem hx.1, toForm_indicator, ← covForm_toSection g ho hA hD hD hγ] at h1
  rw [h1]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  rw [QuaternionBundle.covForm_apply, toForm_sub, sub_self, Pi.zero_apply, PiLp.zero_apply,
    Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero]

/-- The derivative of a product with a function. -/
private theorem pderiv_fun_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Coord n → ℝ} {c : Coord n → V} (ha : DifferentiableAt ℝ a x) (hc : DifferentiableAt ℝ c x)
    (μ : Fin n) : pderiv μ (fun y => a y • c y) x = a x • pderiv μ c x + pderiv μ a x • c x := by
  simp [pderiv, fderiv_fun_smul ha hc]

include hD ho in
/-- The derivative of a function in a chart. -/
private theorem pderiv_comp_chart {ρ : Bifold A → ℝ} (hρ : IsSmoothFunction 𝓘(ℝ, Coord n) ρ)
    (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) (μ : Fin n) :
    pderiv μ (fun y => ρ (A.chart i y)) x =
      ∑ j, coframe g i x μ j * (metricFrame g ho hA).frameDeriv j ρ p := by
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q ≠ 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, fun h => one_ne_zero (congrArg QuaternionAlgebra.imI h)⟩
  obtain ⟨γ, hγ, hγx⟩ := exists_isZeroForm_apply_eq g ho hA hD hx.1 hx.2 q
  have h0 : spinValue (γ i x) ≠ 0 := by
    rwa [hγx, spinValue_skewOf, imQuaternion_vecPart hq]
  have hΓ := isSmooth_toSection g ho hA hD hγ
  have hs : (quaternionBundle g ho hA hD).IsSmooth fun p => ρ p • toSection γ p := hΓ.smul hρ
  have h1 : toSection (ofSection P fun p => ρ p • toSection γ p) = fun p => ρ p • toSection γ p :=
    toSection_ofSection P fun p => by rw [Quaternion.re_smul, re_toSection, smul_zero]
  have h2 := sectionTurn_deriv_toSection g hA ho hD (isZeroForm_ofSection g ho hA hD hs) hx hp μ
  have h3 := sectionTurn_deriv_toSection g hA ho hD hγ hx hp μ
  have h4 : ofSection P (fun p => ρ p • toSection γ p) i =ᶠ[𝓝 x]
      fun y => ρ (A.chart i y) • γ i y := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx.1] with y hy
    conv_rhs => rw [← ofSection_toSection hγ]
    rw [ofSection, ofSection, if_pos hy, if_pos hy, map_smul, mul_smul_end3, smul_mul_end3]
  have h5 := (A.isOpen_domain i).mem_nhds hx.1
  have h6 : covDeriv D (ofSection P fun p => ρ p • toSection γ p) i x μ =
      ρ p • covDeriv D γ i x μ + pderiv μ (fun y => ρ (A.chart i y)) x • γ i x := by
    have h7 := pderiv_fun_smul (((contDiffOn_comp_chart hρ i).contDiffAt h5).differentiableAt
      (by simp)) (((hγ.1 i).contDiffAt h5).differentiableAt (by simp)) μ
    rw [pderiv] at h7
    rw [covDeriv, pderiv, h4.fderiv_eq, h4.eq_of_nhds, h7, covDeriv, mul_smul_end3, smul_mul_end3,
      ← hp, smul_add, smul_sub]
    abel
  have h7 (j : Fin n) : (quaternionBundle g ho hA hD).deriv j (fun p => ρ p • toSection γ p) p =
      (metricFrame g ho hA).frameDeriv j ρ p • toSection γ p +
        ρ p • (quaternionBundle g ho hA hD).deriv j (toSection γ) p :=
    MetricBundle.deriv_smul (hρ.isDiffFunctionAt _) (hΓ.isDiffAt _)
  have h8 (a : Fin n → ℝ) (d : Fin n → ℍ[ℝ]) : sectionTurn P i x
      (∑ j, coframe g i x μ j • (a j • toSection γ p + ρ p • d j)) =
        (∑ j, coframe g i x μ j * a j) • spinValue (γ i x) +
          ρ p • sectionTurn P i x (∑ j, coframe g i x μ j • d j) := by
    rw [← sectionTurn_toSection hγ hx hp, ← map_smul, ← map_smul, ← map_add, Finset.sum_smul,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_add, smul_smul, smul_comm (ρ p)]
  rw [h1, h6, ← spinCLM_apply, map_add, map_smul, map_smul, spinCLM_apply, spinCLM_apply, ← h3,
    Finset.sum_congr rfl fun j _ => congrArg (coframe g i x μ j • ·) (h7 j), h8, add_comm] at h2
  exact (smul_left_injective ℝ h0 (add_left_cancel h2)).symm

/-- The values of a smooth section in the frame of a chart, also at singular points. -/
def chartValue (P : BifoldBundle A) (f : Bifold A → ℍ[ℝ]) (i : A.Index) (x : Coord n) : ℍ[ℝ] :=
  (f (A.chart i x)).re + spinValue (ofSection P f i x)

variable {f : Bifold A → ℍ[ℝ]}

private theorem eq_re_add (P : BifoldBundle A) (f : Bifold A → ℍ[ℝ]) (p : Bifold A) :
    f p = (f p).re + toSection (ofSection P f) p := by
  rw [toSection, ofSection, if_pos (Over.coord_mem _), turnChosen_index_coord, star_one, one_mul,
    mul_one, spinValue_skewOf, chart_coord, proj_lift, re_add_imQuaternion_vecPart]

variable (hf : (quaternionBundle g ho hA hD).IsSmooth f)
include hf

private theorem isSmoothFunction_re : IsSmoothFunction 𝓘(ℝ, Coord n) fun p => (f p).re := by
  simpa [Quaternion.inner_def] using
    hf.contMDiff_inner (quaternionBundle g ho hA hD).isSmooth_one

theorem contDiffOn_chartValue (i : A.Index) : ContDiffOn ℝ ∞ (chartValue P f i) (A.domain i) :=
  ((algebraMapCLM ℝ ℍ[ℝ]).contDiff.comp_contDiffOn
    (contDiffOn_comp_chart (isSmoothFunction_re g hA ho hD hf) i)).add
      (spinCLM.contDiff.comp_contDiffOn ((isZeroForm_ofSection g ho hA hD hf).1 i))

theorem chartValue_eq (hx : A.IsRegularPoint i x) : chartValue P f i x = sectionValue P f i x := by
  obtain ⟨p, hp⟩ : ∃ p : Bifold A, A.chart i x = p := ⟨_, rfl⟩
  refine Eq.trans ?_ ((sectionValue_eq f hp).trans
    (congrArg (sectionTurn P i x) (eq_re_add P f p))).symm
  rw [map_add, sectionTurn_toSection (isZeroForm_ofSection g ho hA hD hf) hx hp, sectionTurn_coe,
    ← hp]
  rfl

/-- **The derivatives of a section** in a chart. -/
theorem pderiv_chartValue (hx : A.IsRegularPoint i x) (hp : A.chart i x = p) (μ : Fin n) :
    pderiv μ (chartValue P f i) x = sectionTurn P i x
      (∑ j, coframe g i x μ j • (quaternionBundle g ho hA hD).deriv j f p) -
        (spinValue (D i x μ) * chartValue P f i x - chartValue P f i x * spinValue (D i x μ)) := by
  have hγ := isZeroForm_ofSection g ho hA hD hf
  have hρ := isSmoothFunction_re g hA ho hD hf
  have h0 := (A.isOpen_domain i).mem_nhds hx.1
  have h1 (j : Fin n) : (quaternionBundle g ho hA hD).deriv j f p =
      (((metricFrame g ho hA).frameDeriv j (fun p => (f p).re) p : ℝ) : ℍ[ℝ]) +
        (quaternionBundle g ho hA hD).deriv j (toSection (ofSection P f)) p := by
    have h2 : f = fun p => (f p).re • (1 : ℍ[ℝ]) + toSection (ofSection P f) p := funext fun p => by
      rw [← Quaternion.coe_mul_eq_smul, mul_one]
      exact eq_re_add P f p
    have h3 := (quaternionBundle g ho hA hD).isSmooth_one.isDiffAt p
    refine (congrArg (fun φ => (quaternionBundle g ho hA hD).deriv j φ p) h2).trans
      ((MetricBundle.deriv_add (h3.smul (hρ.isDiffFunctionAt _))
        ((isSmooth_toSection g ho hA hD hγ).isDiffAt _)).trans (congrArg (· + _) ?_))
    refine (MetricBundle.deriv_smul (hρ.isDiffFunctionAt _) h3).trans ?_
    rw [QuaternionBundle.deriv_one, smul_zero, add_zero, ← Quaternion.coe_mul_eq_smul, mul_one]
  have h2 : pderiv μ (chartValue P f i) x =
      ((pderiv μ (fun y => (f (A.chart i y)).re) x : ℝ) : ℍ[ℝ]) +
        spinValue (pderiv μ (ofSection P f i) x) := by
    have h3 := ((contDiffOn_comp_chart hρ i).contDiffAt h0).differentiableAt (by simp)
    have h4 := ((hγ.1 i).contDiffAt h0).differentiableAt (by simp)
    have h5 := ((algebraMapCLM ℝ ℍ[ℝ]).hasFDerivAt.comp x h3.hasFDerivAt).add
      (spinCLM.hasFDerivAt.comp x h4.hasFDerivAt)
    exact congrArg (fun l : Coord n →L[ℝ] ℍ[ℝ] => l (EuclideanSpace.single μ 1)) h5.fderiv
  have h3 : spinValue (covDeriv D (ofSection P f) i x μ) =
      spinValue (pderiv μ (ofSection P f i) x) + (spinValue (D i x μ) *
        spinValue (ofSection P f i x) - spinValue (ofSection P f i x) * spinValue (D i x μ)) := by
    rw [← spin_bracket (hD.2.2.1 i x μ) (hγ.2.2.1 i x)]
    exact map_add spinCLM _ _
  have h4 : sectionTurn P i x
      (∑ j, coframe g i x μ j • (quaternionBundle g ho hA hD).deriv j f p) =
        ((pderiv μ (fun y => (f (A.chart i y)).re) x : ℝ) : ℍ[ℝ]) +
          spinValue (covDeriv D (ofSection P f) i x μ) := by
    rw [pderiv_comp_chart g hA ho hD hρ hx hp μ, ← sectionTurn_deriv_toSection g hA ho hD hγ hx hp μ,
      ← sectionTurn_coe (P := P) (i := i) (x := x), ← map_add]
    have h5 (a b : Fin n → ℝ) : ((∑ j, a j * b j : ℝ) : ℍ[ℝ]) = ∑ j, a j • (b j : ℍ[ℝ]) := by
      simp only [← Quaternion.algebraMap_def, map_sum, map_mul, Algebra.smul_def]
    simp only [h1, h5, smul_add, Finset.sum_add_distrib]
  have h5 (c : ℝ) : (c : ℍ[ℝ]) * spinValue (D i x μ) = spinValue (D i x μ) * c :=
    Quaternion.coe_commutes _ _
  rw [h2, h4, h3, chartValue, mul_add, add_mul, h5]
  abel

end FurtherProofs.Orbifold.Official
