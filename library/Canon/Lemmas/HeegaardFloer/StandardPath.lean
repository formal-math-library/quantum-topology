/-
The standard structures of the model `ℂ^1`: the plane as its own first symmetric product, constant
paths of almost complex structures, and the whole plane as a curve, on which a disk has every
Maslov index.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.HeegaardFloer.TwoChartPlane
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Standard structures of the plane model

* `HeegaardFloer.PlaneModel.isSymmetricProduct_id`: the plane is its own first symmetric
  product, the quotient map being the identity.
* `HeegaardFloer.PlaneModel.isAlmostComplexPath_constFamily`: a constant family of endomorphisms
  of a vector space with square `-1` is a smooth path of almost complex structures;
  `isAlmostComplexPath_smul_I`: multiplication by `i` on `ℂ^d` is one, and
  `not_isAlmostComplexPath_id`: the identity of `ℂ^1` is not.
* `HeegaardFloer.PlaneModel.isHolomorphicDisk_constDisk`: a constant disk is holomorphic for
  every family of endomorphisms.
* `HeegaardFloer.PlaneModel.hasMaslovIndex_univ`: when the whole plane is taken for both curves,
  every vector is tangent to them, and every disk has every integer as a Maslov index.
* `HeegaardFloer.TwoChartPlane.not_isManifold_analytic`: the plane with the two charts `z` and
  `z̄` is not a complex manifold.
-/

open scoped Manifold ContDiff Real

namespace HeegaardFloer

namespace PlaneModel

open Complex Metric

/-- The plane is its own first symmetric product: the identity of `ℂ^1` is the quotient map. -/
theorem isSymmetricProduct_id : IsSymmetricProduct (fun p : Fin 1 → ℂ => p) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, Topology.IsQuotientMap.id, ?_⟩
  · intro p
    rw [mdifferentiableAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    simp only [mfld_simps]
    exact differentiableWithinAt_id
  · intro p p'
    constructor
    · rintro rfl
      exact ⟨1, rfl⟩
    · rintro ⟨σ, rfl⟩
      funext k
      simp [Subsingleton.elim (σ k) k]

/-- A constant family of endomorphisms of a vector space with square `-1` is a smooth path of
almost complex structures on it. -/
theorem isAlmostComplexPath_constFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (hL : ∀ v, L (L v) = -v) :
    IsAlmostComplexPath 𝓘(ℝ, E) (X := E) (fun _ _ => L) := by
  refine ⟨fun s _ p v => hL v, ContMDiff.contMDiffOn fun a => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E => L a.2.2) :=
    L.contMDiff.comp ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp contMDiff_snd)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact h2.contMDiffAt

/-- Multiplication by `i` on `ℂ^d`, the same for all parameters, is a smooth path of almost
complex structures. -/
theorem isAlmostComplexPath_smul_I (d : ℕ) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (X := Fin d → ℂ)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) :=
  isAlmostComplexPath_constFamily _ fun v => by
    change I • I • v = -v
    rw [smul_smul, I_mul_I, neg_one_smul]

/-- The identity of `ℂ^1`, whose square is not `-1`, is not a path of almost complex
structures. -/
theorem not_isAlmostComplexPath_id :
    ¬ IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ)
      (fun _ _ => ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
  intro h
  have h1 := h.1 0 (Set.left_mem_Icc.mpr zero_le_one) 0 (fun _ => (1 : ℂ))
  have h2 : (1 : ℂ) = -1 := congrFun h1 0
  norm_num at h2

/-- A constant map of the disk is holomorphic for every family of endomorphisms of the tangent
spaces. -/
theorem isHolomorphicDisk_constDisk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X]
    (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) (x : X) :
    IsHolomorphicDisk I J (ContinuousMap.const (closedBall (0 : ℂ) 1) x) := by
  have h : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) x) = fun _ => x := by
    funext z
    simp [diskExtension]
  refine ⟨?_, fun z _ => ?_⟩
  · rw [h]
    exact contMDiffOn_const
  · rw [h, mfderiv_const]
    exact (map_zero (J (stripCoordinate z) x)).symm

/-- Every complex number is a tangent vector of the whole plane at each of its points. -/
theorem isTangentVector_univ (p τ : ℂ) : IsTangentVector (Set.univ : Set ℂ) p τ := by
  refine isTangentVector_plane_iff.2 ⟨fun t => p + t * τ, by simp, fun _ => Set.mem_univ _, ?_, ?_⟩
  · fun_prop
  · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const τ).const_add p

/-- When the whole plane is taken for both curves, every disk of the model has every integer as
a Maslov index: the tangent vectors along the boundary can turn as one likes. -/
theorem hasMaslovIndex_univ (x y : Fin 1 → ℂ) (u : C(closedBall (0 : ℂ) 1, ℂ)) (μ : ℤ) :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => Set.univ) (fun _ => Set.univ) x y
      (planeDisk u) μ := by
  have hc : ∀ z : Fin 1 → ℂ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => Set.univ)
      (fun _ => Set.univ) z (π / 2) := fun z =>
    isCornerAngle_iff.2 ⟨Set.mem_univ _, 1, I, isTangentVector_univ _ _, one_ne_zero,
      isTangentVector_univ _ _, I_ne_zero, lineAngle_one_I.symm⟩
  refine hasMaslovIndex_of (vα := fun t => Complex.exp ((μ * (t + π / 2) : ℝ) * I))
    (vβ := fun _ => 1) (gα := fun t => 2 * (μ * (t + π / 2))) (gβ := fun _ => 0)
    (by fun_prop) continuousOn_const
    (fun t _ => ⟨Set.mem_univ _, isTangentVector_univ _ _, ?_⟩)
    (fun t _ => ⟨Set.mem_univ _, isTangentVector_univ _ _, by simp⟩) (hc x) (hc y) ?_
  · rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · ring

end PlaneModel

namespace TwoChartPlane

/-- The complex conjugation is nowhere complex differentiable. -/
theorem not_differentiableAt_conj (z : ℂ) :
    ¬ DifferentiableAt ℂ (fun w : ℂ => (starRingEnd ℂ) w) z := by
  intro h
  have h1 := h.fderiv_restrictScalars ℝ
  have h2 : fderiv ℝ (fun w : ℂ => (starRingEnd ℂ) w) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
  rw [h2] at h1
  have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h1
  have h1' := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h1
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I, map_one,
    ContinuousLinearMap.coe_restrictScalars'] at hI h1'
  have h3 : (fderiv ℂ (fun w : ℂ => (starRingEnd ℂ) w) z) Complex.I =
      Complex.I • (fderiv ℂ (fun w : ℂ => (starRingEnd ℂ) w) z) 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h3, ← h1', smul_eq_mul, mul_one] at hI
  have := congrArg Complex.im hI
  norm_num at this

/-- The plane with the two charts `z` and `z̄` is not a complex manifold: the change of
coordinates between the two charts is the complex conjugation. -/
theorem not_isManifold_analytic : ¬ IsManifold 𝓘(ℂ) ω TwoChartPlane := by
  intro h
  set p₀ : TwoChartPlane := toComplex.symm 0 with hp₀
  set p₁ : TwoChartPlane := toComplex.symm ((√2 : ℝ) * Complex.I) with hp₁
  have h1 : Irrational (toComplex p₁).im := by
    have : (toComplex p₁).im = √2 := by
      rw [hp₁, Homeomorph.apply_symm_apply]
      simp
    rw [this]
    exact irrational_sqrt_two
  have h0 : ¬ Irrational (toComplex p₀).im := by
    rw [hp₀, Homeomorph.apply_symm_apply]
    simp
  have hc := (contDiffGroupoid ω 𝓘(ℂ)).compatible (M := TwoChartPlane)
    (chart_mem_atlas ℂ p₀) (chart_mem_atlas ℂ p₁)
  have key : ∀ w : ℂ, ((chartAt ℂ p₀).symm ≫ₕ chartAt ℂ p₁) w = (starRingEnd ℂ) w := fun w => by
    change coord p₁ (toComplex (toComplex.symm ((coord p₀).symm w))) = _
    rw [coord_of_irrational h1, coord_of_not_irrational h0]
    simp
  have hsrc : ((chartAt ℂ p₀).symm ≫ₕ chartAt ℂ p₁).source = Set.univ := by
    change ((toComplex.trans (coord p₀).toHomeomorph).toOpenPartialHomeomorph.symm ≫ₕ
      (toComplex.trans (coord p₁).toHomeomorph).toOpenPartialHomeomorph).source = Set.univ
    simp
  have hd : ContDiffOn ℂ ω (fun w : ℂ => (starRingEnd ℂ) w) Set.univ := by
    have h2 := hc.1
    change ContDiffOn ℂ ω _ _ at h2
    rw [hsrc] at h2
    refine h2.congr_mono (fun w _ => (key w).symm) (by simp)
  exact not_differentiableAt_conj 0
    ((hd.contDiffAt Filter.univ_mem).differentiableAt (by simp))

end TwoChartPlane

end HeegaardFloer
