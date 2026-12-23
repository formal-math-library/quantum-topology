/-
The orientation of the frames of the projective plane.
-/
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Degree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneOrientation

/-!
# The orientation of the frames of the projective plane

The frames of the projective plane are positive for the orientation which is opposite to the complex
one.  It is enough to see this at one point of a circle of latitude.

## Main result

* `FurtherProofs.InstantonKnot.isOriented_latitudeFrame`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Module Manifold Filter
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (affine chartFun chartInv chartFun_chartInv chartInv_mem_affine
  contMDiffAt_chartFun)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem chartFun_latitudeMap (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    chartFun 0 (latitudeMap (1 / 2) v) = toR4
      (Complex.exp (2 * v.1 * Complex.I) * √((1 / 2 - v.2 0) /
        (1 / 2 + v.2 0 - (v.2 1 ^ 2 + v.2 2 ^ 2))),
        √(1 / (1 / 2 + v.2 0 - (v.2 1 ^ 2 + v.2 2 ^ 2))) * (v.2 2 + v.2 1 * Complex.I)) := by
  have h1 : latitudeScale (1 / 2) = 1 := by norm_num [latitudeScale]
  have h2 : (1 : ℝ) - (1 / 2 - v.2 0) - (v.2 1 ^ 2 + v.2 2 ^ 2) =
      1 / 2 + v.2 0 - (v.2 1 ^ 2 + v.2 2 ^ 2) := by ring
  rw [latitudeMap, latitudeTurn, latitudePoint]
  simp only [chartFun_chartInv, h1, one_mul, h2, ContinuousLinearEquiv.symm_apply_apply]

/-- The signs of the partial derivatives at one point. -/
private theorem det_nonpos {D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (h : HasFDerivAt (chartFun 0 ∘ latitudeMap (1 / 2)) D 0) :
    (Matrix.of fun i j => D (tubeVec j) i).det ≤ 0 := by
  have h0 : (chartFun 0 ∘ latitudeMap (1 / 2)) 0 = toR4 (1, 0) := by
    rw [Function.comp_apply, chartFun_latitudeMap]
    norm_num
  have key (v : ℝ × EuclideanSpace ℝ (Fin 3)) (A : Fin 4 → Set ℝ) (hA : ∀ i, IsClosed (A i))
      (hv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i,
        (t⁻¹ • (chartFun 0 (latitudeMap (1 / 2) (t • v)) - toR4 (1, 0))) i ∈ A i) (i : Fin 4) :
      D v i ∈ A i :=
    apply_mem_of_hasFDerivAt h (S := {x | x i ∈ A i}) ((hA i).preimage (by fun_prop)) fun t ht => by
      rw [zero_add, h0]
      exact hv t ht i
  have h1 := key (1, 0) ![univ, Ici 0, {0}, {0}] (by simp [Fin.forall_fin_succ, isClosed_Ici])
    fun t ht => by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * t) (by linarith [ht.1])
        (by linarith [ht.2, Real.two_le_pi])
      rw [← Complex.exp_ofReal_mul_I_im] at h1
      rw [chartFun_latitudeMap]
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply] using mul_nonneg (inv_nonneg.2 ht.1.le) h1
  have h2 := key (0, EuclideanSpace.single 0 1) ![Iic 0, {0}, {0}, {0}]
    (by simp [Fin.forall_fin_succ, isClosed_Iic]) fun t ht => by
      have h2 : √((2⁻¹ - t) / (2⁻¹ + t)) ≤ 1 :=
        Real.sqrt_le_one.2 ((div_le_one (by linarith [ht.1])).2 (by linarith [ht.1]))
      rw [chartFun_latitudeMap]
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply] using
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (sub_nonpos.2 h2)
  have h3 := key (0, EuclideanSpace.single 1 1) ![univ, {0}, {0}, Ici 0]
    (by simp [Fin.forall_fin_succ, isClosed_Ici]) fun t ht => by
      rw [chartFun_latitudeMap]
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply] using
        mul_nonneg (inv_nonneg.2 ht.1.le) (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) ht.1.le)
  have h4 := key (0, EuclideanSpace.single 2 1) ![univ, {0}, Ici 0, {0}]
    (by simp [Fin.forall_fin_succ, isClosed_Ici]) fun t ht => by
      rw [chartFun_latitudeMap]
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply] using
        mul_nonneg (inv_nonneg.2 ht.1.le) (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) ht.1.le)
  have h5 : tubeVec = ![(1, 0), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1),
      (0, EuclideanSpace.single 2 1)] := by
    ext i : 1
    fin_cases i <;> rfl
  have h6 : (Fin.succAbove 1 2 : Fin 4) = 3 := rfl
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero] at h1 h2 h3 h4
  simp at h1 h2 h3 h4
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h1, h2, h3, h4, h5, h6]
  exact mul_nonpos_of_nonpos_of_nonneg h2.1 (mul_nonneg h1.1 (mul_nonneg h4.2.1 h3.2.2))

/-- Matrices of negative determinant exchange the two orientations. -/
private theorem frameSign_neg_sum_smul {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] {o : _root_.Orientation ℝ V ι} {v : ι → V} (h : frameSign o v = 1)
    {R : Matrix ι ι ℝ} (hR : R.det < 0) : frameSign (-o) (fun i => ∑ l, R i l • v l) = 1 := by
  obtain ⟨b, rfl, rfl⟩ := exists_basis_of_frameSign_eq_one h
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have h1 : (Matrix.toLin b b R.transpose).det = R.det := by
    rw [LinearMap.det_toLin, Matrix.det_transpose]
  let e := LinearMap.equivOfDetNeZero (Matrix.toLin b b R.transpose) (h1.trans_ne hR.ne)
  rw [← (b.orientation_comp_linearEquiv_eq_neg_iff_det_neg e).2 (h1.trans_lt hR)]
  refine (congrArg _ (funext fun i => ?_)).trans (frameSign_basis_of_eq rfl)
  exact ((b.map_apply e i).trans (Matrix.toLin_self b b R.transpose i)).symm

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The frames of a connected oriented manifold belong to one of the two orientations. -/
theorem MetricFrame.isOriented_or_neg [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] {n : ℕ}
    (T : MetricFrame I M n) (o : Manifold.Orientation I M) (hn : finrank ℝ E = n) (h0 : 0 < n) :
    T.IsOriented o ∨ T.IsOriented (-o) := by
  obtain ⟨T', hT'⟩ := MetricFrame.exists_isOriented o hn h0
  subst hn
  obtain ⟨_, hT'⟩ := hT'
  have hD (T T' : MetricFrame I M (finrank ℝ E)) (x : M) (i) :
      T.frame i x = ∑ j, T.derivMatrix T' id x i j • T'.frame j x := by
    refine Eq.trans ?_ (T.mfderiv_frame_eq_sum T' id x i)
    rw [mfderiv_id]
    rfl
  have h1 (x : M) : (T.derivMatrix T' id x).det ≠ 0 := by
    have h2 : T.derivMatrix T' id x * T'.derivMatrix T id x = 1 := by
      refine T.eq_of_sum_smul_frame_eq (x := x) fun i => ?_
      refine (sum_mul_smul _ _ (fun j => T.frame j x) i).trans (Eq.trans (Finset.sum_congr rfl
        fun j _ => congrArg (_ • ·) (hD T' T x j).symm) ((hD T T' x i).symm.trans ?_))
      simp [Matrix.one_apply]
    exact fun h3 => by simpa [Matrix.det_mul, h3] using congrArg Matrix.det h2
  have h2 : Continuous fun x => (T.derivMatrix T' id x).det := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h3 : ContinuousAt (fun y => (T.turn (T.index x) y * T.derivMatrix T' id y *
        (T'.turn (T'.index x) y)ᵀ).det) x := by
      refine (continuous_id.matrix_det.continuousAt).comp ?_
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun p => ?_
      exact (MetricFrame.contMDiffAt_derivMatrix (P := ℝ) (T := T') (T' := T)
        (r := fun _ => id) contMDiff_snd (q := ((0 : ℝ), x)) (T'.mem_source_index x)
        (T.mem_source_index x) i p).continuousAt.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop)
    refine h3.congr (.of_forall fun y => ?_)
    have h4 := (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem (T.index x) y)).2
    have h5 := (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem (T'.index x) y)).2
    simp [Matrix.det_mul, h4, h5]
  obtain h3 | h3 : (∀ x, 0 < (T.derivMatrix T' id x).det) ∨
      ∀ x, (T.derivMatrix T' id x).det < 0 := by
    by_contra! h3
    obtain ⟨⟨y, hy⟩, z, hz⟩ := h3
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge h2 ⟨y, hy⟩ ⟨z, hz⟩
    exact h1 x hx
  · refine Or.inl ⟨rfl, fun x => ?_⟩
    exact (congrArg _ (funext fun i => hD T T' x i)).trans (frameSign_sum_smul (hT' x) (h3 x))
  · refine Or.inr ⟨rfl, fun x => ?_⟩
    exact (congrArg _ (funext fun i => hD T T' x i)).trans (frameSign_neg_sum_smul (hT' x) (h3 x))

omit [FiniteDimensional ℝ E] in
private theorem MetricFrame.IsOriented.frameSign_gauge {n : ℕ} {T : MetricFrame I M n}
    {o : Manifold.Orientation I M} (h : T.IsOriented o) : ∃ h : finrank ℝ E = n, ∀ k x,
      frameSign (o.toFun x) (fun i => T.gauge k (Fin.cast h i) x) = 1 := by
  obtain ⟨hn, h⟩ := h
  subst hn
  exact ⟨rfl, fun k x => frameSign_sum_smul (h x)
    ((Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2 ▸ one_pos)⟩

end

/-- The frames are not positive for the complex orientation. -/
theorem isOriented_latitudeFrame :
    latitudeFrame.IsOriented (-Kirby.ProjectivePlane.orientation) := by
  have : ConnectedSpace ProjectivePlane := HandleCalculus.ProjectivePlane.connectedSpace
  refine (latitudeFrame.isOriented_or_neg Kirby.ProjectivePlane.orientation
    finrank_euclideanSpace_fin four_pos).resolve_left fun h => ?_
  obtain ⟨h0, h⟩ := h.frameSign_gauge
  have h1 : latitudeScale (1 / 2) = 1 := by norm_num [latitudeScale]
  have h2 : (0 : ℝ × EuclideanSpace ℝ (Fin 3)) = (0, 0) := rfl
  have h3 : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h4 (i : Fin 4) : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap (1 / 2)) 0
      (tubeVec i) = latitudeFrame.gauge none i (latitudeMap (1 / 2) 0) := by
    rw [h2, mfderiv_latitudeMap h3 (by simp), latitudeMatrix_zero, h1]
    simp [Matrix.one_apply]
  have h5 : latitudeMap (1 / 2) 0 ∈ affine 0 := chartInv_mem_affine _ _
  have h6 := (frameSign_mfderiv_of_preservesAt (preservesAt_chartFun h5) rfl _).trans (h none _)
  have h7 : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap (1 / 2)) 0 :=
    ((contMDiffOn_latitudeMap h3).contMDiffAt ((isOpen_lt (by fun_prop)
      continuous_const).mem_nhds (by simp))).mdifferentiableAt (by simp)
  have h8 := (contMDiffAt_chartFun h5).mdifferentiableAt (by simp)
  have h9 := (h8.comp _ h7).differentiableAt
  refine (det_pos_of_frameSign (Eq.trans ?_ h6)).not_ge (det_nonpos h9.hasFDerivAt)
  refine congrArg (frameSign _) (funext fun i => ?_)
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ h8 h7]
  exact congrArg (mfderiv (𝓡 4) (𝓡 4) (chartFun 0) (latitudeMap (1 / 2) 0)) (h4 _)

end FurtherProofs.InstantonKnot
