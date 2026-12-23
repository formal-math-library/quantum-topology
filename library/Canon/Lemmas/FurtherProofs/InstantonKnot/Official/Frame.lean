/-
The frame at every point of a manifold with an atlas and a metric in the sense of bifolds.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexCharts
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebElliptic.SectionChange
import Canon.Lemmas.Matrix.SmoothSqrt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfFrames

/-!
# The frame of a bifold metric without singular set

A manifold with oriented charts on convex domains is covered by countably many of them.  In each
chart the square root of the inverse Gram matrix is a smooth orthonormal frame of the metric, and
these frames differ by rotations on overlaps.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.wholeSection`: the inverse of a chart.
* `FurtherProofs.InstantonKnot.Official.frameCover`: the orthonormal frames on the charts.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- A chart with a convex domain has a smooth inverse on its image. -/
def wholeSection {i : A.Index} (hc : Convex ℝ (A.domain i)) : ChartSection A where
  index := i
  baseSet := A.chart i '' A.domain i
  toFun := inv A i
  isOpen_baseSet := A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  mapsTo _ hp := (inv_spec hp).1
  chart_toFun _ hp := (inv_spec hp).2
  contMDiffOn_toFun p hp := by
    have hinj := injOn_chart hc fun x hx => isFree_of_mem_domain hx
    obtain ⟨σ, -, hσ, -, W, hW, -, hWσ⟩ := exists_injOn_chartSection i (inv_spec hp).1
    rw [(inv_spec hp).2] at hσ
    refine ((σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hσ)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [(continuousAt_inv hinj hp).preimage_mem_nhds hW,
      (A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hp] with q hq hqi
    conv_rhs => rw [← (inv_spec hqi).2]
    exact (hWσ _ hq).2.symm

variable (A) in
/-- The coordinates of a tangent vector in a chart. -/
def coordinates (i : A.Index) (p : M) : TangentSpace I p →L[ℝ] Coord n :=
  mfderiv I 𝓘(ℝ, Coord n) (inv A i) p

/-- The coordinates are an isomorphism, with the differential of the chart for its inverse. -/
theorem exists_equiv_coordinates {i : A.Index} (hc : Convex ℝ (A.domain i)) {p : M}
    (hp : p ∈ A.chart i '' A.domain i) :
    ∃ L : TangentSpace I p ≃L[ℝ] Coord n,
      (L : TangentSpace I p →L[ℝ] Coord n) = coordinates A i p ∧
        ∀ v : Coord n, (L.symm v : E) = mfderiv 𝓘(ℝ, Coord n) I (A.chart i) (inv A i p) v := by
  have hσ : MDifferentiableAt I 𝓘(ℝ, Coord n) (inv A i) p :=
    (((wholeSection hc).contMDiffOn_toFun.contMDiffAt
      ((wholeSection hc).isOpen_baseSet.mem_nhds hp))).mdifferentiableAt (by simp)
  have hd := (inv_spec hp).1
  have hch : MDifferentiableAt 𝓘(ℝ, Coord n) I (A.chart i) (inv A i p) :=
    (A.contMDiffAt_chart i _ hd (isFree_of_mem_domain hd)).mdifferentiableAt (by simp)
  let D : E →L[ℝ] Coord n := mfderiv I 𝓘(ℝ, Coord n) (inv A i) p
  let D' : Coord n →L[ℝ] E := mfderiv 𝓘(ℝ, Coord n) I (A.chart i) (inv A i p)
  have h1 : D'.comp D = ContinuousLinearMap.id ℝ E := by
    have h := mfderiv_comp p hch hσ
    have he : A.chart i ∘ inv A i =ᶠ[𝓝 p] id :=
      eventually_of_mem ((wholeSection hc).isOpen_baseSet.mem_nhds hp) fun q hq => (inv_spec hq).2
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  have h2 : D.comp D' = ContinuousLinearMap.id ℝ (Coord n) := by
    have hσ' := hσ
    rw [← (inv_spec hp).2] at hσ'
    have h := mfderiv_comp (inv A i p) hσ' hch
    have he : inv A i ∘ A.chart i =ᶠ[𝓝 (inv A i p)] id :=
      eventually_of_mem ((A.isOpen_domain i).mem_nhds hd) fun r hr =>
        inv_chart (injOn_chart hc fun x hx => isFree_of_mem_domain hx) hr
    rw [he.mfderiv_eq, mfderiv_id, (inv_spec hp).2] at h
    exact h.symm
  exact ⟨ContinuousLinearEquiv.equivOfInverse D D' (fun v => congrArg (fun f => f v) h1)
    fun v => congrArg (fun f => f v) h2, rfl, fun v => rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The inverse Gram matrix of a chart has a smooth positive square root. -/
theorem exists_root (g : BifoldMetric A) (i : A.Index) :
    ∃ P : Coord n → Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => P x a b) (A.domain i)) ∧
        ∀ x ∈ A.domain i, (P x).PosDef ∧ P x * P x = (g.gram i x)⁻¹ := by
  obtain ⟨P, h1, h2⟩ := Matrix.exists_contMDiffOn_sqrt (I := 𝓘(ℝ, Coord n)) (s := A.domain i)
    (G := fun x => (g.gram i x)⁻¹) (fun a b => (contDiffOn_inv_gram g i a b).contMDiffOn)
    fun x hx => (g.posDef_gram i x hx).inv
  exact ⟨P, fun a b => (h1 a b).contDiffOn, h2⟩

/-- The square root of the inverse Gram matrix. -/
def root (g : BifoldMetric A) (i : A.Index) : Coord n → Matrix (Fin n) (Fin n) ℝ :=
  (exists_root g i).choose

/-- Roots of two Gram matrices which correspond under a map that keeps orientation differ by a
rotation. -/
theorem rotation_of_roots {P Q G K J : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hPG : P * P = G⁻¹) (hG : G.PosDef) (hQ : Q.PosDef) (hQK : Q * Q = K⁻¹) (hK : K.PosDef)
    (hJ : Jᵀ * K * J = G) (hdet : 0 < J.det) :
    (Q⁻¹ * J * P)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hPu := hP.isUnit
  have hQu := hQ.isUnit
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hQt : Qᵀ = Q := by simpa using hQ.isHermitian.eq
  have hone : (Q⁻¹ * J * P)ᵀ * (Q⁻¹ * J * P) = 1 := by
    have e : Q⁻¹ * Q⁻¹ = K := by
      rw [← Matrix.mul_inv_rev, hQK, Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).1 hK.isUnit)]
    have e' : P * G * P = 1 := by
      have h := (Matrix.isUnit_iff_isUnit_det _).1 hPu
      rw [← Matrix.nonsing_inv_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit), ← hPG,
        Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ h]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hPt, hQt]
    calc P * (Jᵀ * Q⁻¹) * (Q⁻¹ * J * P) = P * (Jᵀ * (Q⁻¹ * Q⁻¹) * J) * P := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e, hJ, e']
  have hpos : 0 < (Q⁻¹ * J * P).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_pos (mul_pos hQ.inv.det_pos hdet) hP.det_pos
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 hone, ?_⟩
  have h := congrArg Matrix.det hone
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [Matrix.det_transpose]
  nlinarith

/-- The orthonormal frame of a chart: the columns of the root. -/
def column (g : BifoldMetric A) (i : A.Index) (j : Fin n) (x : Coord n) : Coord n :=
  WithLp.toLp 2 fun μ => root g i x μ j

/-- The orthonormal frame of a chart on the manifold. -/
def chartFrame (g : BifoldMetric A) (i : A.Index) (j : Fin n) (p : M) : TangentSpace I p :=
  (coordinates A i p).inverse (column g i j (inv A i p))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The orthonormal frame of a chart is smooth. -/
theorem contDiffOn_column (g : BifoldMetric A) (i : A.Index) (j : Fin n) :
    ContDiffOn ℝ ∞ (column g i j) (A.domain i) :=
  contDiffOn_euclidean.2 fun μ => (exists_root g i).choose_spec.1 μ j

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The frame on the manifold is that of the chart. -/
theorem chartFrame_eq (g : BifoldMetric A) {i : A.Index} {p : M}
    (L : TangentSpace I p ≃L[ℝ] Coord n)
    (hL : (L : TangentSpace I p →L[ℝ] Coord n) = coordinates A i p) (j : Fin n) :
    chartFrame g i j p = L.symm (column g i j (inv A i p)) := by
  rw [chartFrame, ← hL]
  exact congrArg (fun f : Coord n →L[ℝ] TangentSpace I p => f (column g i j (inv A i p)))
    (ContinuousLinearMap.inverse_equiv L)

/-- The frame of a chart is a smooth frame on its image. -/
theorem isLocalFrameOn_chartFrame (g : BifoldMetric A) {i : A.Index} (hc : Convex ℝ (A.domain i)) :
    IsLocalFrameOn I E ∞ (chartFrame (I := I) g i) (A.chart i '' A.domain i) := by
  have hli : ∀ {p}, p ∈ A.chart i '' A.domain i →
      LinearIndependent ℝ fun j => chartFrame (I := I) g i j p := fun {p} hp => by
    obtain ⟨L, hL, -⟩ := exists_equiv_coordinates hc hp
    have h := Matrix.linearIndependent_cols_of_isUnit (A := root g i (inv A i p))
      ((exists_root g i).choose_spec.2 _ (inv_spec hp).1).1.isUnit
    have h' := (h.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
      (LinearEquiv.ker _)).map' L.symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
    exact (funext fun j => chartFrame_eq g L hL j : (fun j => chartFrame (I := I) g i j p) = _) ▸ h'
  refine ⟨hli, fun {p} hp => ?_, fun j p hp => ?_⟩
  · obtain ⟨L, -⟩ := exists_equiv_coordinates (I := I) hc hp
    have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
    have hE : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace I p) := by
      rw [L.toLinearEquiv.finrank_eq, finrank_euclideanSpace]
    exact ((hli hp).span_eq_top_of_card_eq_finrank' hE).ge
  · obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) hc hp
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact (ContMDiffAt.mpullback_vectorField_preimage (I := I) (I' := 𝓘(ℝ, Coord n)) (n := ∞)
      (m := ∞) (f := inv A i) (x₀ := p) (V := column g i j)
      (contMDiffAt_vectorSpace_iff_contDiffAt.2 ((contDiffOn_column g i j).contDiffAt
        ((A.isOpen_domain i).mem_nhds (inv_spec hp).1)))
      ((wholeSection hc).contMDiffOn_toFun.contMDiffAt
        ((wholeSection hc).isOpen_baseSet.mem_nhds hp)) ⟨L, hL⟩ (by simp)).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The frame of one chart under a map, in the frame of another. -/
theorem fderiv_column (g : BifoldMetric A) {i j : A.Index} {x y : Coord n}
    (hQ : IsUnit (root g j y).det) (ψ : Coord n → Coord n) (z : Coord n) (a : Fin n) :
    fderiv ℝ ψ z (column g i a x) =
      ∑ b, ((root g j y)⁻¹ * jacobian ψ z * root g i x)ᵀ a b • column g j b y := by
  have h : root g j y * ((root g j y)⁻¹ * jacobian ψ z * root g i x) =
      jacobian ψ z * root g i x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul]
  ext μ
  have e : (fderiv ℝ ψ z (column g i a x)) μ = (jacobian ψ z * root g i x) μ a := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (column g i a x)]
    simp [map_sum, jacobian, Matrix.mul_apply, column, mul_comm]
  rw [e, ← h, Matrix.mul_apply]
  simp [column, mul_comm]

/-- The coordinates of a tangent vector in two charts. -/
theorem coordinates_apply {i j : A.Index} (hi : Convex ℝ (A.domain i)) (hj : Convex ℝ (A.domain j))
    {p : M} (hpi : p ∈ A.chart i '' A.domain i) (hpj : p ∈ A.chart j '' A.domain j)
    (v : TangentSpace I p) :
    coordinates A j p v =
      fderiv ℝ (chartChange (wholeSection (I := I) hj) i) (inv A i p) (coordinates A i p v) := by
  have hr := inv_spec hpi
  have h1 : MDifferentiableAt I 𝓘(ℝ, Coord n) (inv A i) p :=
    ((wholeSection hi).contMDiffOn_toFun.contMDiffAt
      ((wholeSection hi).isOpen_baseSet.mem_nhds hpi)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n)
      (chartChange (wholeSection (I := I) hj) i) (inv A i p) :=
    ((contDiffOn_chartChange (wholeSection (I := I) hj) i).contDiffAt
      ((isOpen_changeDomain _ i).mem_nhds ⟨hr.1, show A.chart i (inv A i p) ∈ _ by
        rw [hr.2]; exact hpj⟩)).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp p h2 h1
  have he : chartChange (wholeSection (I := I) hj) i ∘ inv A i =ᶠ[𝓝 p] inv A j :=
    eventually_of_mem ((wholeSection (I := I) hi).isOpen_baseSet.mem_nhds hpi) fun q hq =>
      congrArg (inv A j) (inv_spec hq).2
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h
  exact congrArg (fun f : E →L[ℝ] Coord n => f v) h

/-- The coordinates of the frame of a chart. -/
theorem coordinates_chartFrame (g : BifoldMetric A) {i : A.Index} (hc : Convex ℝ (A.domain i))
    {p : M} (hp : p ∈ A.chart i '' A.domain i) (j : Fin n) :
    coordinates A i p (chartFrame g i j p) = column g i j (inv A i p) := by
  obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) hc hp
  rw [← hL, chartFrame_eq g L hL]
  exact L.apply_symm_apply _

/-- The frames of two charts differ by a rotation. -/
theorem exists_turn_chartFrame (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (i j : A.Index) {p : M} (hi : p ∈ A.chart i '' A.domain i)
    (hj : p ∈ A.chart j '' A.domain j) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ a, chartFrame (I := I) g i a p = ∑ b, R a b • chartFrame (I := I) g j b p := by
  obtain ⟨K, hK, -⟩ := exists_equiv_coordinates (I := I) (hA j) hj
  have hr := inv_spec hi
  have hl := isLift_chartChange (wholeSection (I := I) (hA j)) i
  have hψ : chartChange (wholeSection (I := I) (hA j)) i (inv A i p) = inv A j p :=
    congrArg (inv A j) hr.2
  have hrU : inv A i p ∈ changeDomain (wholeSection (I := I) (hA j)) i :=
    ⟨hr.1, show A.chart i (inv A i p) ∈ _ by rw [hr.2]; exact hj⟩
  have hP : (root g i (inv A i p)).PosDef ∧ _ := (exists_root g i).choose_spec.2 _ hr.1
  have hQ : (root g j (inv A j p)).PosDef ∧ _ :=
    (exists_root g j).choose_spec.2 _ (inv_spec hj).1
  have hR := rotation_of_roots hP.1 hP.2 (g.posDef_gram i _ hr.1) hQ.1 hQ.2
    (g.posDef_gram j _ (inv_spec hj).1) (hψ ▸ g.gram_lift i j _ _ hl _ hrU)
    (ho i j _ _ hl _ hrU)
  refine ⟨_, hR, fun a => K.injective ?_⟩
  have h1 : K (chartFrame g i a p) = fderiv ℝ (chartChange (wholeSection (I := I) (hA j)) i)
      (inv A i p) (column g i a (inv A i p)) := by
    rw [← coordinates_chartFrame (I := I) g (hA i) hi,
      ← coordinates_apply (hA i) (hA j) hi hj, ← hK]
    rfl
  have h2 : ∀ b, K (chartFrame g j b p) = column g j b (inv A j p) := fun b => by
    rw [chartFrame_eq g K hK, K.apply_symm_apply]
  rw [h1, map_sum]
  simp only [map_smul, h2]
  exact fderiv_column g ((Matrix.isUnit_iff_isUnit_det _).1 hQ.1.isUnit) _ _ a

variable [LindelofSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
variable (A) in
/-- Countably many charts cover the manifold. -/
theorem exists_countable_cover : ∃ s : Set A.Index, s.Countable ∧
    ∀ p, ∃ i ∈ s, p ∈ A.chart i '' A.domain i := by
  obtain ⟨s, hs, hc⟩ := isLindelof_univ.elim_countable_subcover
    (fun i => A.chart i '' A.domain i) (fun i => A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl)
    fun p _ => by
      obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
      exact mem_iUnion.2 ⟨i, x, hx, rfl⟩
  exact ⟨s, hs, fun p => by simpa using hc (mem_univ p)⟩

variable (A) in
/-- Countably many charts which cover the manifold. -/
def charts : Set A.Index := (exists_countable_cover A).choose

/-- The orthonormal frames of countably many charts. -/
def frameCover (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) :
    FrameCover I M n where
  Index := charts A
  countable_index := (exists_countable_cover A).choose_spec.1.to_subtype
  source i := A.chart i '' A.domain i
  isOpen_source i := A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  exists_mem_source p := by
    obtain ⟨i, hi, hp⟩ := (exists_countable_cover A).choose_spec.2 p
    exact ⟨⟨i, hi⟩, hp⟩
  frame i := chartFrame g i
  isLocalFrameOn i := isLocalFrameOn_chartFrame g (hA i)
  exists_turn i j _ hi hj := exists_turn_chartFrame g ho hA i j hi hj

end FurtherProofs.InstantonKnot.Official
