/-
Products of two surfaces, and line bundles of constant curvature over them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Basic

/-!
# The curvature of a product of line bundles

The curvature of a product of two line bundles is the sum of the curvatures of the factors.  So the
product of a surface of constant curvature and a flat torus has line bundles of constant curvature.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isSurfaceTimesPlane_prod`: the product of two surfaces.
* `FurtherProofs.InstantonKnot.LineBundle.gaugeCurvature_prod_castAdd_castAdd`,
  `FurtherProofs.InstantonKnot.LineBundle.gaugeCurvature_prod_castAdd_natAdd`,
  `FurtherProofs.InstantonKnot.LineBundle.gaugeCurvature_prod_natAdd_natAdd`: the curvature of a
  product of line bundles.
* `FurtherProofs.InstantonKnot.LineBundle.hasConstantCurvature_prod`: products of constant
  curvature.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {m n : ℕ}

private theorem productTurn_smul (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    productTurn (c • A) (0 : Matrix (Fin n) (Fin n) ℝ) = c • productTurn A 0 := by
  have h := Matrix.fromBlocks_smul c A 0 0 (0 : Matrix (Fin n) (Fin n) ℝ)
  simp only [smul_zero] at h
  rw [productTurn, ← h]
  rfl

/-- The curvature of a surface is determined by one value. -/
private theorem riemann_surface {T : MetricFrame I M 2} {κ : ℝ} {k : T.Index} {x : M}
    (h : T.riemann k 0 1 x = κ • !![0, 1; -1, 0]) (i j : Fin 2) : T.riemann k i j x =
      (κ * planeForm 0 1 (Fin.castAdd 2 i) (Fin.castAdd 2 j)) • !![0, 1; -1, 0] := by
  have h0 (i : Fin 2) : T.riemann k i i x = 0 := by
    ext a l
    exact self_eq_neg.1 (congrFun (congrFun (T.riemann_swap k i i x) a) l)
  have h1 := T.riemann_swap k 1 0 x
  fin_cases i <;> fin_cases j <;> simp [planeForm, h0, h, h1]

theorem MetricBundle.gaugeCurvature_swap {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V)
    (k : T.Index) (i j : Fin n) (x : M) :
    F.gaugeCurvature k i j x = -F.gaugeCurvature k j i x := by
  simp only [gaugeCurvature, T.bracket_swap k i j, Ring.lie_def, neg_smul, Finset.sum_neg_distrib]
  abel

namespace LineBundle

variable {T : MetricFrame I M m} {T' : MetricFrame I' N n} (L : LineBundle T) (L' : LineBundle T')
  {k : (T.prod T').Index} {p : M × N}

/-- The multiplication by the imaginary unit is parallel. -/
theorem isParallel_mulLeft : IsParallel L.toMetricBundle L.toMetricBundle
    (LinearMap.mulLeft ℝ Complex.I) where
  turn _ p := by simp [toMetricBundle, rotation_apply, mul_left_comm]
  form _ i p := by simp [toMetricBundle, mul_left_comm]

private theorem gaugeForm_eq (k : T.Index) (i : Fin m) (x : M) :
    L.toMetricBundle.gaugeForm k i x = (∑ j, T.turn k x i j * L.rate k j x) •
      (LinearMap.mulLeft ℝ Complex.I).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [MetricBundle.gaugeForm_apply]
  simp [toMetricBundle, Finset.sum_mul, mul_assoc]

private theorem gaugeForm_prod_castAdd (k : (T.prod T').Index) (i : Fin m) :
    (L.prod L').toMetricBundle.gaugeForm k (Fin.castAdd n i) =
      fun p => L.toMetricBundle.gaugeForm k.1 i p.1 := by
  funext p
  rw [gaugeForm_eq, gaugeForm_eq, Fin.sum_univ_add]
  simp [MetricFrame.prod, prod]

private theorem gaugeForm_prod_natAdd (k : (T.prod T').Index) (i : Fin n) :
    (L.prod L').toMetricBundle.gaugeForm k (Fin.natAdd m i) =
      fun p => L'.toMetricBundle.gaugeForm k.2 i p.2 := by
  funext p
  rw [gaugeForm_eq, gaugeForm_eq, Fin.sum_univ_add]
  simp [MetricFrame.prod, prod]

end LineBundle

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

namespace LineBundle

/-- The curvature of a line bundle over a surface is determined by one value. -/
private theorem gaugeCurvature_surface {T : MetricFrame I M 2} (L : LineBundle T) {c : ℝ}
    {k : T.Index} {x : M} (hk : x ∈ T.source k)
    (h : L.toMetricBundle.gaugeCurvature k 0 1 x 1 = c * Complex.I) (i j : Fin 2) (v : ℂ) :
    L.toMetricBundle.gaugeCurvature k i j x v =
      (c * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) • (Complex.I * v) := by
  have h0 (i : Fin 2) : L.toMetricBundle.gaugeCurvature k i i x v = 0 :=
    self_eq_neg.1 (congrArg (fun A : ℂ →L[ℝ] ℂ => A v)
      (L.toMetricBundle.gaugeCurvature_swap k i i x))
  have h1 : L.toMetricBundle.gaugeCurvature k 0 1 x v = c * Complex.I * v := by
    have h2 := L.isParallel_mulLeft.gaugeCurvature hk 0 1 1
    simp only [LinearMap.mulLeft_apply, mul_one, h] at h2
    have h3 : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
    conv_lhs => rw [h3, map_add, map_smul, map_smul, h, h2]
    conv_rhs => rw [h3]
    simp only [Complex.real_smul]
    ring
  have h2 := L.toMetricBundle.gaugeCurvature_swap k 1 0 x
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, mul_assoc]

end LineBundle

variable [FiniteDimensional ℝ E'] [BoundarylessManifold I' N]

/-- A surface times a flat surface with a parallel frame: the last two vectors of the frame are
parallel, and the curvature is the one of the surface. -/
theorem MetricFrame.prod_eq_of_flat {T : MetricFrame I M 2} {T' : MetricFrame I' N 2}
    (hturn : ∀ l y, y ∈ T'.source l → T'.turn l y = 1)
    (hflat : ∀ l y, y ∈ T'.source l → ∀ i j m, T'.connection l i y j m = 0)
    {k : (T.prod T').Index} {p : M × N} (hk : p ∈ (T.prod T').source k) {κ : ℝ}
    (hT : T.riemann k.1 0 1 p.1 = κ • !![0, 1; -1, 0]) :
    (∀ i j : Fin 4, 2 ≤ j → (T.prod T').turn k p i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ∧
      (∀ i l j : Fin 4, 2 ≤ j → (T.prod T').connection k i p j l = 0) ∧
      ∀ i j : Fin 4, (T.prod T').riemann k i j p =
        ((κ * planeForm 0 1 i j) • planeForm 0 1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hj' {j : Fin 4} (hj : 2 ≤ j) : ∃ b : Fin 2, j = Fin.natAdd 2 b :=
    ⟨⟨j - 2, by omega⟩, Fin.ext (by simp; omega)⟩
  refine ⟨fun i j hj => ?_, fun i l j hj => ?_, fun i j => ?_⟩
  · obtain ⟨b, rfl⟩ := hj' hj
    show productTurn (T.turn k.1 p.1) (T'.turn k.2 p.2) i _ = _
    rw [hturn k.2 p.2 hk.2]
    refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i
    · refine (productTurn_castAdd_natAdd _ _ _ _).trans ?_
      fin_cases i <;> fin_cases b <;> simp
    · refine (productTurn_natAdd_natAdd _ _ _ _).trans ?_
      fin_cases i <;> fin_cases b <;> simp
  · obtain ⟨b, rfl⟩ := hj' hj
    refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (m := 2) (n := 2) (fun l => ?_) (fun l => ?_) l
    · rw [T.prod_connection_castAdd T' hk]
      exact productTurn_natAdd_castAdd _ _ _ _
    · rw [T.prod_connection_castAdd T' hk]
      exact productTurn_natAdd_natAdd _ _ _ _
    · rw [T.prod_connection_natAdd T' hk]
      exact productTurn_natAdd_castAdd _ _ _ _
    · rw [T.prod_connection_natAdd T' hk]
      exact (productTurn_natAdd_natAdd _ _ _ _).trans (hflat _ _ hk.2 _ _ _)
  · have hP : planeForm 0 1 = productTurn (m := 2) (n := 2) !![0, 1; -1, 0] 0 := by
      ext a l
      fin_cases a <;> fin_cases l <;> simp [planeForm, productTurn, finSumFinEquiv, Fin.addCases]
    have h1 (i : Fin 4) (j : Fin 2) : planeForm 0 1 i (Fin.natAdd 2 j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp [planeForm]
    have h2 (i : Fin 2) (j : Fin 4) : planeForm 0 1 (Fin.natAdd 2 i) j = 0 := by
      fin_cases i <;> fin_cases j <;> simp [planeForm]
    refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) j
    · rw [T.prod_riemann_castAdd_castAdd T' hk, riemann_surface hT,
        productTurn_smul, hP]
    · rw [T.prod_riemann_castAdd_natAdd T' hk, h1, mul_zero, zero_smul]
    · rw [riemann_swap, T.prod_riemann_castAdd_natAdd T' hk, h2, mul_zero, zero_smul, neg_zero]
    · rw [T.prod_riemann_natAdd_natAdd T' hk, T'.riemann_eq_zero hk.2 fun y hy => hflat _ y hy, h1,
        mul_zero, zero_smul]
      simp [productTurn]

/-- A surface of constant curvature times a flat surface with a parallel frame. -/
theorem MetricFrame.isSurfaceTimesPlane_prod {T : MetricFrame I M 2} {T' : MetricFrame I' N 2}
    {κ : ℝ} (hT : ∀ k x, x ∈ T.source k → T.riemann k 0 1 x = κ • !![0, 1; -1, 0])
    (hturn : ∀ l y, y ∈ T'.source l → T'.turn l y = 1)
    (hflat : ∀ l y, y ∈ T'.source l → ∀ i j m, T'.connection l i y j m = 0) :
    (T.prod T' : MetricFrame (I.prod I') (M × N) 4).IsSurfaceTimesPlane κ where
  turn {k _} hk i _ hj := (prod_eq_of_flat hturn hflat hk (hT k.1 _ hk.1)).1 i _ hj
  connection {k _} hk i l _ hj := (prod_eq_of_flat hturn hflat hk (hT k.1 _ hk.1)).2.1 i l _ hj
  riemann {k _} hk := (prod_eq_of_flat hturn hflat hk (hT k.1 _ hk.1)).2.2

namespace LineBundle

section Curvature

variable {T : MetricFrame I M m} {T' : MetricFrame I' N n} (L : LineBundle T) (L' : LineBundle T')
  {k : (T.prod T').Index} {p : M × N} (hk : p ∈ (T.prod T').source k)
include hk

/-- The curvature of a product of line bundles on two vectors of the first factor. -/
theorem gaugeCurvature_prod_castAdd_castAdd (i j : Fin m) :
    (L.prod L').toMetricBundle.gaugeCurvature k (Fin.castAdd n i) (Fin.castAdd n j) p =
      L.toMetricBundle.gaugeCurvature k.1 i j p.1 := by
  have h1 (s i : Fin m) := frameDeriv_productFrame_comp_fst (T.gauge k.1) (T'.gauge k.2)
    ((L.toMetricBundle.contMDiffAt_gaugeForm hk.1 i).mdifferentiableAt (by simp)) (Fin.castAdd n s)
  have h2 : (T.prod T').gauge k = productFrame (T.gauge k.1) (T'.gauge k.2) := T.prod_gauge T' k
  simp [MetricBundle.gaugeCurvature, gaugeForm_prod_castAdd, h1, h2, Fin.sum_univ_add,
    T.prod_bracket_castAdd T' hk]

/-- The curvature of a product of line bundles on two vectors of the second factor. -/
theorem gaugeCurvature_prod_natAdd_natAdd (i j : Fin n) :
    (L.prod L').toMetricBundle.gaugeCurvature k (Fin.natAdd m i) (Fin.natAdd m j) p =
      L'.toMetricBundle.gaugeCurvature k.2 i j p.2 := by
  have h1 (s i : Fin n) := frameDeriv_productFrame_comp_snd (T.gauge k.1) (T'.gauge k.2)
    ((L'.toMetricBundle.contMDiffAt_gaugeForm hk.2 i).mdifferentiableAt (by simp)) (Fin.natAdd m s)
  have h2 : (T.prod T').gauge k = productFrame (T.gauge k.1) (T'.gauge k.2) := T.prod_gauge T' k
  simp [MetricBundle.gaugeCurvature, gaugeForm_prod_natAdd, h1, h2, Fin.sum_univ_add,
    T.prod_bracket_natAdd T' hk]

/-- The curvature of a product of line bundles vanishes on vectors of different factors. -/
theorem gaugeCurvature_prod_castAdd_natAdd (i : Fin m) (j : Fin n) :
    (L.prod L').toMetricBundle.gaugeCurvature k (Fin.castAdd n i) (Fin.natAdd m j) p = 0 := by
  have h1 := frameDeriv_productFrame_comp_fst (T.gauge k.1) (T'.gauge k.2)
    ((L.toMetricBundle.contMDiffAt_gaugeForm hk.1 i).mdifferentiableAt (by simp)) (Fin.natAdd m j)
  have h2 := frameDeriv_productFrame_comp_snd (T.gauge k.1) (T'.gauge k.2)
    ((L'.toMetricBundle.contMDiffAt_gaugeForm hk.2 j).mdifferentiableAt (by simp)) (Fin.castAdd n i)
  have h3 : (T.prod T').gauge k = productFrame (T.gauge k.1) (T'.gauge k.2) := T.prod_gauge T' k
  have h4 : ⁅L.toMetricBundle.gaugeForm k.1 i p.1, L'.toMetricBundle.gaugeForm k.2 j p.2⁆ = 0 := by
    rw [gaugeForm_eq, gaugeForm_eq, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm,
      sub_self]
  simp [MetricBundle.gaugeCurvature, gaugeForm_prod_natAdd, gaugeForm_prod_castAdd, h1, h2, h3, h4,
    Fin.sum_univ_add, T.prod_bracket_castAdd T' hk]

end Curvature

/-- The curvature of a product of line bundles over two surfaces. -/
theorem hasConstantCurvature_prod {T : MetricFrame I M 2} {T' : MetricFrame I' N 2}
    {L : LineBundle T} {L' : LineBundle T'} {c₁ c₂ : ℝ}
    (hL : ∀ k x, x ∈ T.source k → L.toMetricBundle.gaugeCurvature k 0 1 x 1 = c₁ * Complex.I)
    (hL' : ∀ l y, y ∈ T'.source l → L'.toMetricBundle.gaugeCurvature l 0 1 y 1 = -c₂ * Complex.I) :
    MetricBundle.HasConstantCurvature (T := (T.prod T' : MetricFrame (I.prod I') (M × N) 4))
      (L.prod L').toMetricBundle (LinearMap.mulLeft ℝ Complex.I) c₁ c₂ where
  isParallel := (L.prod L').isParallel_mulLeft
  apply_apply p := by simp [← mul_assoc]
  inner_apply p q := by
    simp [Complex.inner]
    ring
  gaugeCurvature {k p} hk i j v := by
    have h1 := L.gaugeCurvature_surface hk.1 (hL k.1 p.1 hk.1)
    have h2 := L'.gaugeCurvature_surface (c := -c₂) hk.2 (by simpa using hL' k.2 p.2 hk.2)
    refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) j
    · rw [L.gaugeCurvature_prod_castAdd_castAdd L' hk, h1]
      fin_cases i <;> fin_cases j <;> simp [planeForm]
    · rw [L.gaugeCurvature_prod_castAdd_natAdd L' hk]
      fin_cases i <;> fin_cases j <;> simp [planeForm]
    · rw [MetricBundle.gaugeCurvature_swap, L.gaugeCurvature_prod_castAdd_natAdd L' hk]
      fin_cases i <;> fin_cases j <;> simp [planeForm]
    · rw [L.gaugeCurvature_prod_natAdd_natAdd L' hk, h2]
      fin_cases i <;> fin_cases j <;> simp [planeForm]

end LineBundle

end FurtherProofs.InstantonKnot
