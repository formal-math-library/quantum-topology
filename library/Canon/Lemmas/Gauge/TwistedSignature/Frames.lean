/-
Smooth forms of a three-manifold through their values on orthonormal frames over the charts.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.HodgeStarTopForms
import Canon.Lemmas.Manifold.MetricChartFrame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Forms in orthonormal frames over the charts

Over every preferred chart of an oriented Riemannian three-manifold a smooth positively oriented
orthonormal frame is fixed.  Two such frames at a point take three-forms to the same values and
are related by an orthogonal matrix that depends smoothly on the point, and a form with values
in a finite-dimensional space is smooth exactly when its values on every frame are smooth.

## Main definitions

* `Gauge.chartTriple`: the frame in the coordinates of the chart.
* `Gauge.chartBasis`: the frame at a point of the chart.

## Main results

* `Gauge.isSmoothForm_iff_chartBasis`: smoothness in the frames.
* `Gauge.contDiffOn_inner_chartBasis`: the change of frames is smooth.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The orthonormal frame over the chart at `c`, in the coordinates of the chart. -/
def chartTriple (c : M) : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  (Manifold.exists_orthonormal_frame_inChart g c o).choose

/-- The frame is smooth on the image of the chart. -/
theorem contDiffOn_chartTriple (c : M) (i : Fin 3) :
    ContDiffOn ℝ ∞ (chartTriple g o c i) (extChartAt (𝓡 3) c).target :=
  (Manifold.exists_orthonormal_frame_inChart g c o).choose_spec.1 i

/-- The orthonormal frame over the chart at `c`, at a point. -/
def chartBasis (c x : M) : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
  Classical.epsilon (h := ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis⟩) fun B =>
      (∀ i, B i = tangentCoordChange (𝓡 3) c x x (chartTriple g o c i (extChartAt (𝓡 3) c x))) ∧
      (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x

variable {g o}

/-- The properties of the frame on the domain of the chart. -/
theorem chartBasis_spec {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    (∀ i, chartBasis g o c x i =
      tangentCoordChange (𝓡 3) c x x (chartTriple g o c i (extChartAt (𝓡 3) c x))) ∧
    (∀ i j, g.inner x (chartBasis g o c x i) (chartBasis g o c x j) = if i = j then 1 else 0) ∧
    ((chartBasis g o c x).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun x := by
  have h' := (Manifold.exists_orthonormal_frame_inChart g c o).choose_spec.2
    (extChartAt (𝓡 3) c x) ((extChartAt (𝓡 3) c).map_source hx)
  rw [(extChartAt (𝓡 3) c).left_inv hx] at h'
  have h : ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      (∀ i, B i = tangentCoordChange (𝓡 3) c x x (chartTriple g o c i (extChartAt (𝓡 3) c x))) ∧
      (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := h'
  exact Classical.epsilon_spec h

/-- A vector is the sum of its components on an orthonormal basis. -/
theorem sum_inner_smul_basis {x : M} (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) (v : TangentSpace (𝓡 3) x) :
    ∑ i, g.inner x (B i) v • B i = v := by
  conv_rhs => rw [← B.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← B.sum_repr v, map_sum]
  simp [hB, Finset.sum_ite_eq]

omit [IsManifold (𝓡 3) ∞ M] g o in
/-- An alternating map of three vectors is its value on a basis times the determinant. -/
theorem apply_eq_det_smul {x : M} (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (f : TangentSpace (𝓡 3) x [⋀^Fin 3]→ₗ[ℝ] V)
    (v : Fin 3 → TangentSpace (𝓡 3) x) : f v = B.det v • f B := by
  have : f = B.det.smulRight (f B) := B.ext_alternating fun i hi => by
    obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), i = σ :=
      ⟨Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi), rfl⟩
    rw [show (fun j => B (σ j)) = ⇑B ∘ σ from rfl, AlternatingMap.map_perm,
      AlternatingMap.map_perm]
    simp [B.det_self]
  conv_lhs => rw [this]
  rfl

/-- An alternating map of three vectors takes the same value on two positively oriented
orthonormal bases. -/
theorem apply_eq_of_orientedOrthonormal {x : M} (B B' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (ho : (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hB' : ∀ i j, g.inner x (B' i) (B' j) = if i = j then 1 else 0)
    (ho' : (B'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : TangentSpace (𝓡 3) x [⋀^Fin 3]→ₗ[ℝ] V) : f B' = f B := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace (𝓡 3) x) = finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have e := Manifold.volumeFormL_orthonormalBasis_eq_one g o h3 B hB ho h3.symm rfl
  have e' := Manifold.volumeFormL_orthonormalBasis_eq_one g o h3 B' hB' ho' h3.symm rfl
  simp only [Fin.cast_refl, Function.comp_id] at e e'
  set vol := ((o.toFun x).volumeFormL h3.symm).toAlternatingMap with hvol
  have h1 : B.det B' = 1 := by
    have h := DFunLike.congr_fun (vol.eq_smul_basis_det B) (fun i => B' i)
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at h
    rw [show vol (fun i => B' i) = 1 from e', show vol (fun i => B i) = 1 from e, one_mul] at h
    exact h.symm
  rw [apply_eq_det_smul B f B', h1, one_smul]

/-- The frames of two charts take three-forms to the same values. -/
theorem apply_chartBasis_eq {c d x : M} (hc : x ∈ (extChartAt (𝓡 3) c).source)
    (hd : x ∈ (extChartAt (𝓡 3) d).source) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : TangentSpace (𝓡 3) x [⋀^Fin 3]→ₗ[ℝ] V) :
    f (chartBasis g o c x) = f (chartBasis g o d x) :=
  apply_eq_of_orientedOrthonormal _ _ (chartBasis_spec hd).2.1 (chartBasis_spec hd).2.2
    (chartBasis_spec hc).2.1 (chartBasis_spec hc).2.2 f

/-- The metric on the frame vectors of a chart and any vector, through the chart. -/
theorem inner_chartBasis_eq_metricInChart {c : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    g.inner ((extChartAt (𝓡 3) c).symm z) (chartBasis g o c ((extChartAt (𝓡 3) c).symm z) i)
        (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
          ((extChartAt (𝓡 3) c).symm z) v) =
      Manifold.metricInChart g c z (chartTriple g o c i z) v := by
  rw [(chartBasis_spec ((extChartAt (𝓡 3) c).map_target hz)).1 i,
    (extChartAt (𝓡 3) c).right_inv hz]
  rfl

omit o in
/-- The metric in a chart of a smooth family of vectors and a fixed one, pulled back by a smooth
map, is smooth. -/
theorem contDiffOn_metricInChart_comp {c : M} {O : Set (EuclideanSpace ℝ (Fin 3))}
    {w v u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hw : ContDiffOn ℝ ∞ w O)
    (hwt : MapsTo w O (extChartAt (𝓡 3) c).target) (hv : ContDiffOn ℝ ∞ v O)
    (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (fun z => Manifold.metricInChart g c (w z) (v z) (u z)) O := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb : ∀ z, Manifold.metricInChart g c (w z) (v z) (u z) =
      ∑ i, v z i * ∑ j, u z j * Manifold.metricInChart g c (w z) (b j) (b i) := fun z => by
    conv_lhs => rw [← b.sum_repr (v z), Manifold.metricInChart_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Manifold.metricInChart_smul_left, Manifold.metricInChart_symm,
      EuclideanSpace.basisFun_repr]
    congr 1
    conv_lhs => rw [← b.sum_repr (u z), Manifold.metricInChart_sum_left]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Manifold.metricInChart_smul_left, EuclideanSpace.basisFun_repr]
  refine ContDiffOn.congr ?_ fun z _ => hb z
  exact ContDiffOn.sum fun i _ => ((contDiffOn_piLp 2).1 hv i).mul (ContDiffOn.sum fun j _ =>
    ((contDiffOn_piLp 2).1 hu j).mul ((Manifold.contDiffOn_metricInChart_const _ _).comp hw hwt))

/-- The matrix of the change between the frames of two charts is smooth. -/
theorem contDiffOn_inner_chartBasis {c d : M} {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : O ⊆ (extChartAt (𝓡 3) c).target)
    (hOd : ∀ z ∈ O, (extChartAt (𝓡 3) c).symm z ∈ (extChartAt (𝓡 3) d).source) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => g.inner ((extChartAt (𝓡 3) c).symm z)
      (chartBasis g o d ((extChartAt (𝓡 3) c).symm z) j)
      (chartBasis g o c ((extChartAt (𝓡 3) c).symm z) i)) O := by
  set φ := extChartAt (𝓡 3) c
  set ψ := extChartAt (𝓡 3) d
  set S := (φ.symm ≫ ψ).source with hS
  have hOS : O ⊆ S := fun z hz => by
    rw [hS, PartialEquiv.trans_source]
    exact ⟨hO hz, hOd z hz⟩
  have hSo : IsOpen S := by
    rw [hS, PartialEquiv.trans_source]
    exact (continuousOn_extChartAt_symm (I := 𝓡 3) c).isOpen_inter_preimage
      (isOpen_extChartAt_target c) (isOpen_extChartAt_source d)
  have hT : ContDiffOn ℝ ∞ (fun z => ψ (φ.symm z)) S :=
    contDiffOn_ext_coord_change (I := 𝓡 3) (n := ∞) d c
  have hD : ∀ z ∈ S, fderiv ℝ (fun z => ψ (φ.symm z)) z =
      tangentCoordChange (𝓡 3) c d (φ.symm z) := fun z hz => by
    rw [hS, PartialEquiv.trans_source] at hz
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) (x := c) (y := d) (z := φ.symm z)
      ⟨φ.map_target hz.1, hz.2⟩
    rw [show extChartAt (𝓡 3) c (φ.symm z) = z from φ.right_inv hz.1,
      ModelWithCorners.range_eq_univ,
      hasFDerivWithinAt_univ] at h
    exact h.fderiv
  refine ContDiffOn.congr (contDiffOn_metricInChart_comp (g := g) (c := d)
    (w := fun z => ψ (φ.symm z)) (v := fun z => chartTriple g o d j (ψ (φ.symm z)))
    (u := fun z => fderiv ℝ (fun z => ψ (φ.symm z)) z (chartTriple g o c i z))
    (hT.mono hOS) (fun z hz => ψ.map_source (hOd z hz))
    (((contDiffOn_chartTriple g o d j).comp (hT.mono hOS)) fun z hz => ψ.map_source (hOd z hz))
    (((hT.fderiv_of_isOpen hSo le_rfl).mono hOS).clm_apply
      ((contDiffOn_chartTriple g o c i).mono hO))) fun z hz => ?_
  have hzc := φ.map_target (hO hz)
  have hzd := hOd z hz
  show _ = Manifold.metricInChart g d (ψ (φ.symm z)) _ _
  rw [← inner_chartBasis_eq_metricInChart (ψ.map_source hzd), ψ.left_inv hzd, hD z (hOS hz)]
  congr 1
  rw [(chartBasis_spec hzc).1 i, show extChartAt (𝓡 3) c (φ.symm z) = z from φ.right_inv (hO hz)]
  exact (tangentCoordChange_comp ⟨⟨hzc, hzd⟩, mem_extChartAt_source _⟩).symm

/-- The coordinate vectors in the frame of the chart have smooth components. -/
theorem contDiffOn_metricInChart_chartTriple (c : M) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => Manifold.metricInChart g c z (chartTriple g o c i z) v)
      (extChartAt (𝓡 3) c).target :=
  contDiffOn_metricInChart_comp contDiffOn_id (mapsTo_id _) (contDiffOn_chartTriple g o c i)
    contDiffOn_const

/-- A continuous alternating map on finitely many combinations of given vectors. -/
theorem apply_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {k : ℕ}
    (f : V [⋀^Fin k]→L[ℝ] W) (u : Fin 3 → V) (a : Fin k → Fin 3 → ℝ) :
    (f fun i => ∑ j, a i j • u j) =
      ∑ t : Fin k → Fin 3, (∏ i, a i (t i)) • f fun i => u (t i) := by
  refine (f.toContinuousMultilinearMap.toMultilinearMap.map_sum _).trans ?_
  exact Finset.sum_congr rfl fun t _ =>
    f.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ _ _

variable [FiniteDimensional ℝ W]

/-- **Smoothness in the frames.** A form is smooth exactly when its values on the frame of every
chart are smooth in the coordinates. -/
theorem isSmoothForm_iff_chartBasis {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W) :
    Manifold.IsSmoothForm (𝓡 3) η ↔ ∀ (c : M) (t : Fin k → Fin 3), ContDiffOn ℝ ∞
      (fun z => η ((extChartAt (𝓡 3) c).symm z)
        fun i => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (t i))
      (extChartAt (𝓡 3) c).target := by
  set e := EuclideanSpace.basisFun (Fin 3) ℝ
  refine forall_congr' fun c => ⟨fun h t => ?_, fun h => ?_⟩
  · refine ContDiffOn.congr (f := fun z => ∑ s : Fin k → Fin 3,
      (∏ i, chartTriple g o c (t i) z (s i)) •
        Manifold.formInChartB (𝓡 3) c η z fun i => e (s i)) ?_ fun z hz => ?_
    · exact ContDiffOn.sum fun s _ => (contDiffOn_prod fun i _ =>
        (contDiffOn_piLp 2).1 (contDiffOn_chartTriple g o c (t i)) (s i)).smul
          ((ContinuousAlternatingMap.apply ℝ _ W fun i => e (s i)).contDiff.comp_contDiffOn h)
    · rw [← apply_sum_smul (Manifold.formInChartB (𝓡 3) c η z) (fun j => e j)
        fun i j => chartTriple g o c (t i) z j]
      have hv : ∀ i, ∑ j, chartTriple g o c (t i) z j • e j = chartTriple g o c (t i) z :=
        fun i => e.sum_repr (chartTriple g o c (t i) z)
      simp only [hv]
      rw [Manifold.formInChart_apply]
      congr 1
      funext i
      rw [(chartBasis_spec ((extChartAt (𝓡 3) c).map_target hz)).1,
        (extChartAt (𝓡 3) c).right_inv hz]
  · set Λ : (EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] W) →ₗ[ℝ] ((Fin k → Fin 3) → W) :=
      LinearMap.pi fun s => (ContinuousAlternatingMap.apply ℝ _ W fun i => e (s i)).toLinearMap
    have hΛ : Function.Injective Λ := fun f f' hff' => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      have hv : v = fun i => ∑ j, e.repr (v i) j • e j := funext fun i => (e.sum_repr _).symm
      rw [hv, apply_sum_smul, apply_sum_smul]
      exact Finset.sum_congr rfl fun s _ => congrArg _ (congrFun hff' s)
    obtain ⟨R, hR⟩ := Λ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hΛ)
    have hs : ContDiffOn ℝ ∞ (fun z => Λ (Manifold.formInChartB (𝓡 3) c η z))
        (extChartAt (𝓡 3) c).target := by
      refine contDiffOn_pi.2 fun s => ContDiffOn.congr (f := fun z => ∑ t : Fin k → Fin 3,
        (∏ i, Manifold.metricInChart g c z (chartTriple g o c (t i) z) (e (s i))) •
          η ((extChartAt (𝓡 3) c).symm z)
            fun i => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (t i)) ?_ fun z hz => ?_
      · exact ContDiffOn.sum fun t _ => (contDiffOn_prod fun i _ =>
          contDiffOn_metricInChart_chartTriple c _ _).smul (h t)
      · rw [← apply_sum_smul (η ((extChartAt (𝓡 3) c).symm z))
          (fun j => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) j)
          fun i j => Manifold.metricInChart g c z (chartTriple g o c j z) (e (s i))]
        show Manifold.formInChartB (𝓡 3) c η z (fun i => e (s i)) = _
        rw [Manifold.formInChart_apply]
        congr 1
        funext i
        conv_lhs => rw [← sum_inner_smul_basis (g := g) (chartBasis g o c _)
          (chartBasis_spec ((extChartAt (𝓡 3) c).map_target hz)).2.1
            (tangentCoordChange (𝓡 3) c _ _ (e (s i)))]
        simp only [inner_chartBasis_eq_metricInChart hz]
        rfl
    exact ((LinearMap.toContinuousLinearMap R).contDiff.comp_contDiffOn hs).congr
      fun z _ => (LinearMap.congr_fun hR _).symm

end Gauge

end
