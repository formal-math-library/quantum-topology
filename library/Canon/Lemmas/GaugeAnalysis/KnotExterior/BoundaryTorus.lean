/-
The boundary torus of a knot exterior with its boundary orientation.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Sutures
import Canon.Lemmas.Knot.TubeOfLoops
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Orientation.PositiveFrame
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.OrientedBoundaryGerms

/-!
# The oriented boundary of a knot exterior

Let `T` be a tube of a knot that preserves orientation.  The torus, mapped to the boundary of the
exterior by `(z, u) ↦ T (-arg u, z)`, the first circle round the knot and the second against it, is
the oriented boundary of the exterior, outward normal first.

## Main results

* `GaugeAnalysis.KnotExterior.isBoundary_torusInclusion`
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotExterior

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The coordinates of the tube at a point of the collar of the torus. -/
def collarPoint (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ × ℂ :=
  (-(2 * Real.pi * p.2 1), (1 - p.1) • Complex.exp ((2 * Real.pi * p.2 0 : ℝ) * Complex.I))

/-- The differential of the coordinates at a point of the torus. -/
theorem hasFDerivAt_collarPoint (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℂ, HasFDerivAt collarPoint D (0, x) ∧
      ∀ v, D v = (-(2 * Real.pi * v.2 1), (-v.1 + 2 * Real.pi * v.2 0 * Complex.I) *
        Complex.exp ((2 * Real.pi * x 0 : ℝ) * Complex.I)) := by
  have h (i : Fin 2) := (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
      (x := ((0 : ℝ), x))).const_mul (2 * Real.pi)
  have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), x))).const_sub 1).smul
    (((Complex.ofRealCLM.hasFDerivAt.comp _ (h 0)).mul_const Complex.I).cexp))
  refine ⟨_, (h 1).neg.prodMk h1, fun v => Prod.ext ?_ ?_⟩
  · simp
  · simp
    ring

/-- The differential, for the product of the line and the plane. -/
theorem hasMFDerivAt_collarPoint {x : EuclideanSpace ℝ (Fin 2)}
    {D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℂ} (hD : HasFDerivAt collarPoint D (0, x)) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) collarPoint (0, x) D :=
  hD.hasMFDerivAt.comp ((0 : ℝ), x) (hasMFDerivAt_id _)

/-- The coordinates preserve orientation. -/
theorem preservesAt_collarPoint (x : EuclideanSpace ℝ (Fin 2)) :
    (lineOrientation.prod (Orientation.euclidean 2)).PreservesAt
      (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) collarPoint (0, x) := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_collarPoint x
  let e : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  obtain ⟨B, hB, hB1, hB2⟩ := Orientation.exists_basis_prod lineOrientation
    (Orientation.euclidean 2) (0 : ℝ) x e rfl b (Basis.orientation_reindex _ _)
  have hdim : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by simp
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let B₀ : Basis (Fin (finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))) ℝ
    (ℝ × EuclideanSpace ℝ (Fin 2)) := B
  let B' : Basis (Fin 3) ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) := B₀.reindex (finCongr hdim)
  have hB' (i : Fin 3) : B' i = B₀ (Fin.cast hdim.symm i) := B₀.reindex_apply _ _
  have h0 : B' 0 = (1, 0) := by
    have he : e ⟨0, by simp⟩ = 1 := by simp [e]
    exact (hB' 0).trans ((hB1 ⟨0, by simp⟩ _ rfl).trans
      (congrArg (fun s : ℝ => (s, (0 : EuclideanSpace ℝ (Fin 2)))) he))
  have h1 (i : Fin 2) : B' i.succ = (0, EuclideanSpace.single i 1) := by
    have hb : b (Fin.cast h2.symm i) = EuclideanSpace.single i 1 := by simp [b]
    exact (hB' i.succ).trans ((hB2 (Fin.cast h2.symm i) _ (by simp [add_comm])).trans
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), v)) hb))
  rw [Manifold3.stdOrientationRealComplex_eq]
  refine (Orientation.preservesAt_ofModel_iff_det_pos hdim
    Manifold3.finrank_real_prod_complex B' ?_ Manifold3.realComplexBasis).2 ?_
  · refine Eq.trans (congrArg Basis.orientation ?_) hB
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [Basis.reindex_apply]
    exact hB' _
  · rw [(hasMFDerivAt_collarPoint hD).mfderiv]
    refine lt_of_lt_of_eq (b := Manifold3.realComplexBasis.det ![D (B' 0), D (B' 1), D (B' 2)]) ?_
      (congrArg _ (funext fun i => by fin_cases i <;> rfl))
    rw [h0, show B' 1 = _ from h1 0, show B' 2 = _ from h1 1, hv, hv, hv, Basis.det_apply,
      Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
    have hw := Complex.normSq_apply (Complex.exp (2 * Real.pi * x 0 * Complex.I))
    rw [Complex.normSq_eq_norm_sq, show (2 * Real.pi * x 0 : ℂ) = ((2 * Real.pi * x 0 : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_exp_ofReal_mul_I] at hw
    have := Real.pi_pos
    push_cast at hw
    nlinarith [sq_nonneg Real.pi]

/-- The torus as the boundary of the exterior: the first circle runs round the knot and the second
against it. -/
def torusInclusion (y : FlatTorus 2) : Shell T := T.phasePoint 0 (FlatTorus.circleProd y)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The torus in the coordinates of the tube. -/
theorem val_torusInclusion_proj (x : EuclideanSpace ℝ (Fin 2)) :
    (torusInclusion T (FlatTorus.proj x)).val = T 0 (collarPoint (0, x)) := by
  rw [torusInclusion, FlatTorus.circleProd_proj, Knot.Tube.phasePoint_exp]
  simp [collarPoint, Knot.Tube.anglePoint, Shell.val]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The torus is mapped smoothly to the manifold. -/
theorem contMDiff_torusInclusion :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (Shell.val ∘ torusInclusion T) := by
  refine FlatTorus.contMDiff_of_comp_proj ?_
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => 2 * Real.pi * x 0 := by fun_prop
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => collarPoint (0, x) :=
    ContDiff.prodMk (by fun_prop)
      (((Complex.ofRealCLM.contDiff.comp h0).mul contDiff_const).cexp.const_smul (1 - (0 : ℝ)))
  exact ((T.contMDiff_self 0).comp h.contMDiff).congr fun x => val_torusInclusion_proj T x

/-- The torus is embedded in the exterior. -/
theorem isEmbedding_torusInclusion : IsEmbedding (torusInclusion T) := by
  have hc : Continuous (torusInclusion T) :=
    Shell.isEmbedding_val.continuous_iff.2 (contMDiff_torusInclusion T).continuous
  refine (hc.isClosedEmbedding fun y y' h => ?_).isEmbedding
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective y
  obtain ⟨x', rfl⟩ := FlatTorus.proj_surjective y'
  have h1 := congrArg Shell.val h
  rw [val_torusInclusion_proj, val_torusInclusion_proj] at h1
  obtain ⟨-, h2, k, hk⟩ := T.injective h1
  apply FlatTorus.circleProd.injective
  change FlatTorus.circleProd _ = FlatTorus.circleProd _
  rw [FlatTorus.circleProd_proj, FlatTorus.circleProd_proj]
  refine Prod.ext (Circle.ext ?_) (Circle.exp_eq_exp.2 ⟨-k, ?_⟩)
  · simpa [collarPoint, Circle.coe_exp] using h2
  · push_cast
    linarith

/-- The image of the torus is the boundary. -/
theorem range_torusInclusion : range (torusInclusion T) = (𝓡∂ 3).boundary (Shell T) := by
  ext x
  rw [Shell.mem_boundary_iff, levelFn_eq_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective y
    exact ⟨_, _, by simp [Complex.norm_exp_ofReal_mul_I, -Complex.ofReal_mul],
      (val_torusInclusion_proj T v).symm⟩
  · rintro ⟨t, w, hw, h⟩
    refine ⟨FlatTorus.proj !₂[Complex.arg w / (2 * Real.pi), -t / (2 * Real.pi)],
      Shell.isEmbedding_val.injective ?_⟩
    rw [val_torusInclusion_proj, ← h]
    refine congrArg (T 0) (Prod.ext ?_ ?_)
    · simp [collarPoint]
      field_simp
    · have := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at this
      simp only [collarPoint, sub_zero, one_smul]
      refine (congrArg (fun a : ℝ => Complex.exp (a * Complex.I)) ?_).trans this
      simp
      field_simp

variable {T} in
/-- **The oriented boundary of a knot exterior.** -/
theorem isBoundary_torusInclusion {oM : Orientation (𝓡 3) M} (hT : T.PreservesOrientation oM) :
    (FlatTorus.orientation 2).IsBoundary (torusInclusion T) (shellOrientation T oM) := by
  have h : IsManifold (𝓡∂ 3) ∞ (Shell T) := inferInstance
  let _ : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Shell T) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) (Shell T))
  have : IsManifold (𝓡∂ (2 + 1)) ∞ (Shell T) := h
  refine Orientation.IsBoundary.of_productGerms (m := 2) (H := levelFn T) _
    Shell.bijective_mfderiv_val ((contMDiff_levelFn T).mdifferentiable (by simp))
    Shell.levelFn_nonneg ?_ ?_ ?_ ?_ (oN := Orientation.euclidean 2) ?_
  · exact (Shell.contMDiff_of_val (contMDiff_torusInclusion T)).of_le (by simp)
  · exact isEmbedding_torusInclusion T
  · exact range_torusInclusion T
  · exact fun y => (Shell.mem_boundary_iff _).1 (range_torusInclusion T ▸ mem_range_self y)
  · intro y
    obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective y
    obtain ⟨D, hD, -⟩ := hasFDerivAt_collarPoint x
    have hd := (hasMFDerivAt_collarPoint hD).mdifferentiableAt
    have hT0 (p : ℝ × ℂ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p :=
      (T.contMDiff_self 0).mdifferentiableAt (by simp)
    refine ⟨x, FlatTorus.proj, T 0 ∘ collarPoint, rfl,
      (FlatTorus.contMDiff_proj 1 x).mdifferentiableAt one_ne_zero, FlatTorus.preserves_proj 2 x,
      (hT0 _).comp _ hd, .of_forall fun x' => (val_torusInclusion_proj T x').symm,
      (hT 0 _).comp (preservesAt_collarPoint x) (hT0 _) hd, -2, by norm_num, ?_⟩
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 - 1) (-2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).sub_const 1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num) one_pos] with t ht
    have hn : ‖(collarPoint (t, x)).2‖ = 1 - t := by
      simp only [collarPoint, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact abs_of_pos (by linarith [ht.2])
    change levelFn T (T 0 (collarPoint (t, x))) = _
    rw [← Prod.mk.eta (p := collarPoint (t, x)), levelFn_apply, hn,
      profile_of_le (by nlinarith [ht.1, ht.2])]

end GaugeAnalysis.KnotExterior

end
