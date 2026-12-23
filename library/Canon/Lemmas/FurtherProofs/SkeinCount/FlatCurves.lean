/-
Polynomial half-planes with boundary on ℝ³ in ℂ³, and how they meet the flat chain.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.AlmostComplexOrientation
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.FurtherProofs.SkeinCount.BentChain
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.SkeinCount.DiscModel
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Polynomial half-planes on the flat brane

Three real polynomials `P` map the upper half-plane holomorphically to `ℂ³`, with boundary on `ℝ³`.
The curve meets the chain `{y₁ = y₂ = 0}` where `P₁` and `P₂` are real, with the sign of
`Im (conj P₁' · P₂')` in the half `y₃ > 0` and the opposite sign in the other half.

## Main definition

* `SkeinCount.polyCurve P`: the curve.

## Main results

* `SkeinCount.intersectionNumber_eq`: the intersection number of a curve that meets the chain once.
-/

noncomputable section

open Module Set SkeinsOnBranes Polynomial
open scoped Manifold ContDiff

namespace SkeinCount

/-- The holomorphic curve of three real polynomials, on the closed upper half-plane. -/
def polyCurve (P : Fin 3 → ℝ[X]) (p : EuclideanHalfSpace 2) : Fin 3 → ℂ := fun k =>
  aeval (EuclideanHalfSpace.toComplex p) (P k)

variable (P : Fin 3 → ℝ[X])

/-- The derivative of the complex coordinate of the half-plane. -/
theorem hasMFDerivAt_toComplex (p : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) EuclideanHalfSpace.toComplex p
      (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
  planeEquiv.hasFDerivAt.hasMFDerivAt.comp p (𝓡∂ 2).hasMFDerivAt

/-- The complex coordinate of the half-plane is smooth. -/
theorem contMDiff_toComplex : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ EuclideanHalfSpace.toComplex :=
  planeEquiv.contDiff.contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2))

/-- The curve of three polynomials is smooth. -/
theorem contMDiff_polyCurve : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (polyCurve P) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => fun k : Fin 3 => aeval z (P k) :=
    contDiff_pi.2 fun k => ((P k).contDiff_aeval (𝕜 := ℂ) ∞).restrict_scalars ℝ
  exact h.contMDiff.comp contMDiff_toComplex

/-- The derivative of the curve of three polynomials. -/
theorem mfderiv_polyCurve (p : EuclideanHalfSpace 2) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve P) p v = fun k =>
      aeval (EuclideanHalfSpace.toComplex p) (derivative (P k)) * planeEquiv v := by
  have h : HasFDerivAt (fun z : ℂ => fun k : Fin 3 => aeval z (P k))
      (ContinuousLinearMap.pi fun k => ((ContinuousLinearMap.toSpanSingleton ℂ
        (aeval (EuclideanHalfSpace.toComplex p) (derivative (P k)))).restrictScalars ℝ))
      (EuclideanHalfSpace.toComplex p) :=
    hasFDerivAt_pi.2 fun k => ((P k).hasDerivAt_aeval _).hasFDerivAt.restrictScalars ℝ
  have h' := h.hasMFDerivAt.comp p (hasMFDerivAt_toComplex p)
  refine (DFunLike.congr_fun h'.mfderiv v).trans (funext fun k => ?_)
  exact mul_comm _ _

/-- The boundary of the half-plane is the real line. -/
theorem mem_boundary_half (p : EuclideanHalfSpace 2) :
    p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ (EuclideanHalfSpace.toComplex p).im = 0 := by
  change (𝓡∂ 2).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- The interior of the half-plane consists of the numbers with positive imaginary part. -/
theorem mem_interior_half (p : EuclideanHalfSpace 2) :
    p ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ↔ 0 < (EuclideanHalfSpace.toComplex p).im := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_half]
  exact ⟨fun h => lt_of_le_of_ne p.2 (Ne.symm h), ne_of_gt⟩

/-- Multiplication by `i` on `ℂ³` gives the orientation of the real coordinates taken pair by
pair. -/
theorem almostComplexOrientation_flat (x : Fin 3 → ℂ) :
    (almostComplexOrientation Flat.isAlmostComplexStructure).toFun x = Flat.frame.orientation :=
  (AlmostComplex.frame_orientation_eq Flat.isAlmostComplexStructure (x := x) (b := Flat.frame)
    (fun _ _ hk hl => AlmostComplex.smulTower_succ (Pi.basisFun ℂ (Fin 3)) _ hk hl)
    (AlmostComplex.exists_frame Flat.isAlmostComplexStructure x).choose_spec).symm

/-- The linear map `(u, ν) ↦ A u + (ν₁, ν₂, ν₃ + i e ν₀)`, for the complex coordinate of `u`. -/
def crossing (A : Fin 3 → ℂ) (e : ℝ) :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (Fin 3 → ℂ) :=
  LinearMap.coprod (((LinearMap.toSpanSingleton ℂ (Fin 3 → ℂ) A).restrictScalars ℝ).comp
    planeEquiv.toLinearMap) (Flat.halfLinear e).toLinearMap

/-- The values of the linear map at a crossing. -/
theorem crossing_apply (A : Fin 3 → ℂ) (e : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (ν : EuclideanSpace ℝ (Fin 4)) :
    crossing A e (u, ν) = (planeEquiv u) • A + Flat.halfLinear e ν :=
  rfl

/-- The map is bijective when the first two of the numbers `A` are independent over `ℝ`. -/
theorem crossing_bijective {A : Fin 3 → ℂ} {e : ℝ} (he : e ≠ 0)
    (hA : ((starRingEnd ℂ) (A 0) * A 1).im ≠ 0) : Function.Bijective (crossing A e) := by
  have h : Function.Injective (crossing A e) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, ν⟩ h
    rw [crossing_apply, Flat.halfLinear_apply] at h
    have h0 := congrArg Complex.im (congrFun h 0)
    have h1 := congrArg Complex.im (congrFun h 1)
    have hu : u = 0 := by
      simp [planeEquiv_apply] at h0 h1 hA
      have e0 : u 0 * ((A 0).re * (A 1).im - (A 0).im * (A 1).re) = 0 := by
        linear_combination (A 1).im * h0 - (A 0).im * h1
      have e1 : u 1 * ((A 0).re * (A 1).im - (A 0).im * (A 1).re) = 0 := by
        linear_combination (A 0).re * h1 - (A 1).re * h0
      have hA' : (A 0).re * (A 1).im - (A 0).im * (A 1).re ≠ 0 := fun h' => hA (by linarith)
      ext k
      fin_cases k
      exacts [(mul_eq_zero.1 e0).resolve_right hA', (mul_eq_zero.1 e1).resolve_right hA']
    subst hu
    rw [← Flat.halfLinear_apply, map_zero, zero_smul, zero_add] at h
    exact Prod.ext rfl (Flat.halfLinear_injective he (h.trans (map_zero _).symm))
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Disc.finrank_joint, Flat.finrank_complex_three])).1 h⟩

/-- The determinant of the map in the frames of the disc and the chain, and of `ℂ³`. -/
theorem det_crossing {A : Fin 3 → ℂ} {e : ℝ} (hb : Function.Bijective (crossing A e)) :
    Flat.frame.det ((Disc.jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
      (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)) =
        -(e * ((starRingEnd ℂ) (A 0) * A 1).im) := by
  rw [Basis.det_apply, ← Matrix.det_reindex_self (finCongr Flat.finrank_complex_three)]
  have h : Matrix.reindex (finCongr Flat.finrank_complex_three)
      (finCongr Flat.finrank_complex_three) (Flat.frame.toMatrix
        ((Disc.jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
          (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq))) =
      !![(A 0).re, -(A 0).im, 0, 1, 0, 0; (A 0).im, (A 0).re, 0, 0, 0, 0;
        (A 1).re, -(A 1).im, 0, 0, 1, 0; (A 1).im, (A 1).re, 0, 0, 0, 0;
        (A 2).re, -(A 2).im, 0, 0, 0, 1; (A 2).im, (A 2).re, e, 0, 0, 0] := by
    ext i j
    have hj : (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq).symm
        ((finCongr Flat.finrank_complex_three).symm j) = j.cast Disc.finrank_joint.symm :=
      Fin.ext rfl
    have ha : (Disc.jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
          (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
          ((finCongr Flat.finrank_complex_three).symm j) =
        crossing A e (Disc.jointFrame (j.cast Disc.finrank_joint.symm)) := by
      rw [Basis.reindex_apply, hj, Basis.map_apply]
      rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, ha,
      Disc.jointFrame_apply, Disc.frame_repr]
    fin_cases i <;> fin_cases j <;>
      simp [crossing_apply, planeEquiv_apply, Flat.halfLinear_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The chain has the orientation opposite to that of the coordinates of its half-spaces. -/
theorem chainOrientation_toFun (w : Flat.Chain) :
    Flat.chainOrientation.toFun w = -Flat.frameFour.orientation := by
  have e4 : (Matrix.of fun a c : Fin 4 => Flat.frameFour
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm c) a) = 1 := by
    ext a c
    simp [Flat.frameFour, EuclideanSpace.basisFun_apply, Matrix.one_apply]
  have hF : Flat.frameFour.orientation = (Manifold.Orientation.euclidean 4).toFun 0 :=
    (Manifold.orientation_eq_euclidean_iff Flat.frameFour 0).2
      (by rw [e4, Matrix.det_one]; exact one_pos)
  rcases w with v | v <;> exact (congrArg Neg.neg hF).symm

/-- The orientation of a crossing of a curve with a half-space. -/
theorem orientation_crossing_iff {A : Fin 3 → ℂ} {e : ℝ}
    (hA : e * ((starRingEnd ℂ) (A 0) * A 1).im ≠ 0) (hb : Function.Bijective (crossing A e)) :
    Orientation.reindex ℝ (Fin 3 → ℂ) (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
        (Orientation.map _ (LinearEquiv.ofBijective _ hb)
          (Orientation.prod Disc.boundaryFrame.orientation (-Flat.frameFour.orientation))) =
      Flat.frame.orientation ↔ 0 < e * ((starRingEnd ℂ) (A 0) * A 1).im := by
  rw [Orientation.prod_neg_right, Orientation.prod_basis_orientation, Orientation.map_neg,
    Orientation.reindex_neg, ← Basis.orientation_map, ← Basis.orientation_reindex]
  have h := Flat.frame.orientation_eq_iff_det_pos
    ((Disc.jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
      (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq))
  rw [det_crossing hb] at h
  constructor
  · intro h'
    have h1 := mt h.2 fun h1 => Module.Ray.ne_neg_self _ (h1.symm.trans h'.symm)
    exact lt_of_le_of_ne (by linarith) hA.symm
  · intro h'
    have h1 := mt h.1 (by linarith)
    exact (congrArg Neg.neg ((Flat.frame.orientation_ne_iff_eq_neg _).1 (Ne.symm h1))).trans
      (neg_neg Flat.frame.orientation)

/-- The sign of a point where a surface meets the flat chain. -/
theorem intersectionSign_flat {u : EuclideanHalfSpace 2 → Fin 3 → ℂ} {p : EuclideanHalfSpace 2}
    {w : Flat.Chain} {A : Fin 3 → ℂ} {e : ℝ} (he : e ≠ 0)
    (hA : ((starRingEnd ℂ) (A 0) * A 1).im ≠ 0) (h : u p = Flat.chainMap w)
    (hd : Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) u Flat.chainMap p w = crossing A e) :
    Manifold.intersectionSign (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure) u
      Flat.chainMap p w = if 0 < e * ((starRingEnd ℂ) (A 0) * A 1).im then 1 else -1 := by
  have hb : Function.Bijective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) u
      Flat.chainMap p w) := hd ▸ crossing_bijective he hA
  rw [Manifold.intersectionSign, dif_pos ⟨h, hb⟩]
  have key : ∀ (T : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (Fin 3 → ℂ))
      (hb : Function.Bijective T), T = crossing A e →
      (Orientation.reindex ℝ (Fin 3 → ℂ) (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
        (Orientation.map _ (LinearEquiv.ofBijective _ hb)
          (Orientation.prod Disc.boundaryFrame.orientation (-Flat.frameFour.orientation))) =
      Flat.frame.orientation ↔ 0 < e * ((starRingEnd ℂ) (A 0) * A 1).im) := by
    rintro _ hb rfl
    exact orientation_crossing_iff (mul_ne_zero he hA) hb
  have h' := key _ hb hd
  rw [← chainOrientation_toFun w, ← almostComplexOrientation_flat (u p)] at h'
  by_cases h0 : 0 < e * ((starRingEnd ℂ) (A 0) * A 1).im
  · rw [if_pos h0]
    exact if_pos (h'.2 h0)
  · rw [if_neg h0]
    exact if_neg (mt h'.1 h0)

/-- The sum of the differentials of a polynomial curve and the chain. -/
theorem sumDeriv_polyCurve_inl (p : EuclideanHalfSpace 2) (v : EuclideanHalfSpace 4) :
    Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve P) Flat.chainMap p (.inl v) =
      crossing (fun k => aeval (EuclideanHalfSpace.toComplex p) (derivative (P k))) 1 := by
  refine LinearMap.ext fun q => ?_
  rw [crossing_apply, Manifold.sumDeriv_apply]
  refine congrArg₂ (· + ·) ((mfderiv_polyCurve P p q.1).trans (funext fun k => mul_comm _ _)) ?_
  exact Flat.mfderiv_chainMap_inl v q.2

/-- The linear map at a crossing of the curve with the second half-space. -/
theorem sumDeriv_polyCurve_inr (p : EuclideanHalfSpace 2) (v : EuclideanHalfSpace 4) :
    Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve P) Flat.chainMap p (.inr v) =
      crossing (fun k => aeval (EuclideanHalfSpace.toComplex p) (derivative (P k))) (-1) := by
  refine LinearMap.ext fun q => ?_
  rw [crossing_apply, Manifold.sumDeriv_apply]
  refine congrArg₂ (· + ·) ((mfderiv_polyCurve P p q.1).trans (funext fun k => mul_comm _ _)) ?_
  exact Flat.mfderiv_chainMap_inr v q.2

/-- The differential of the chain. -/
theorem exists_mfderiv_chainMap (w : Flat.Chain) (ν : EuclideanSpace ℝ (Fin 4)) :
    ∃ e, mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) Flat.chainMap w ν = Flat.halfLinear e ν := by
  rcases w with v | v
  exacts [⟨1, Flat.mfderiv_chainMap_inl v ν⟩, ⟨-1, Flat.mfderiv_chainMap_inr v ν⟩]

/-- The point of a half-space over a point of the chain. -/
def lift (x : Fin 3 → ℂ) : EuclideanHalfSpace 4 :=
  ⟨WithLp.toLp 2 ![|(x 2).im|, (x 0).re, (x 1).re, (x 2).re], abs_nonneg (x 2).im⟩

/-- The points of the first half-space. -/
theorem eq_chainMap_inl_iff {x : Fin 3 → ℂ} {v : EuclideanHalfSpace 4} :
    x = Flat.chainMap (.inl v) ↔ (x 0).im = 0 ∧ (x 1).im = 0 ∧ 0 ≤ (x 2).im ∧ v = lift x := by
  show x = Flat.halfLinear 1 v.val ↔ _
  rw [Flat.halfLinear_apply]
  constructor
  · rintro rfl
    refine ⟨by simp, by simp, by simpa using v.2, Subtype.ext ?_⟩
    have h : |v.val 0| = v.val 0 := abs_of_nonneg v.2
    ext k
    fin_cases k <;> simp [lift, h]
  · rintro ⟨h0, h1, h2, rfl⟩
    funext k
    fin_cases k <;> apply Complex.ext <;> simp [lift, h0, h1, abs_of_nonneg h2]

/-- The points of the second half-space. -/
theorem eq_chainMap_inr_iff {x : Fin 3 → ℂ} {v : EuclideanHalfSpace 4} :
    x = Flat.chainMap (.inr v) ↔ (x 0).im = 0 ∧ (x 1).im = 0 ∧ (x 2).im ≤ 0 ∧ v = lift x := by
  show x = Flat.halfLinear (-1) v.val ↔ _
  rw [Flat.halfLinear_apply]
  constructor
  · rintro rfl
    refine ⟨by simp, by simp, by simpa using v.2, Subtype.ext ?_⟩
    have h : |v.val 0| = v.val 0 := abs_of_nonneg v.2
    ext k
    fin_cases k <;> simp [lift, h]
  · rintro ⟨h0, h1, h2, rfl⟩
    funext k
    fin_cases k <;> apply Complex.ext <;> simp [lift, h0, h1, abs_of_nonpos h2]

/-- Where the numbers `A` are real the map is not bijective. -/
theorem crossing_not_injective {A : Fin 3 → ℂ} (hA : ∀ k, (A k).im = 0) (e : ℝ) :
    ¬ Function.Injective (crossing A e) := by
  intro h
  have h1 : crossing A e (EuclideanSpace.single 1 1,
      WithLp.toLp 2 ![0, -(A 0).re, -(A 1).re, -(A 2).re]) = crossing A e 0 := by
    rw [map_zero, crossing_apply, Flat.halfLinear_apply]
    funext k
    fin_cases k <;> apply Complex.ext <;> simp [planeEquiv_apply, hA]
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) => q.1 1) (h h1)
  simp at h2

/-- The polynomials are real on the real line. -/
theorem im_aeval_of_boundary {z : ℂ} (hz : z.im = 0) (q : ℝ[X]) : (aeval z q).im = 0 := by
  rw [show z = (z.re : ℂ) from Complex.ext rfl hz, ← Complex.coe_algebraMap, aeval_algebraMap_apply]
  exact Complex.ofReal_im _

/-- Boundary points of the curve do not count. -/
theorem intersectionSign_boundary {p : EuclideanHalfSpace 2}
    (hp : (EuclideanHalfSpace.toComplex p).im = 0) (w : Flat.Chain) :
    Manifold.intersectionSign (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure)
      (polyCurve P) Flat.chainMap p w = 0 := by
  refine Manifold.intersectionSign_of_not_bijective fun h => ?_
  rcases w with v | v
  · rw [sumDeriv_polyCurve_inl] at h
    exact crossing_not_injective (fun k => im_aeval_of_boundary hp _) _ h.1
  · rw [sumDeriv_polyCurve_inr] at h
    exact crossing_not_injective (fun k => im_aeval_of_boundary hp _) _ h.1

/-- Off `ℝ³` the chain has no double points. -/
theorem eq_of_chainMap_eq {x : Fin 3 → ℂ} (hx : (x 2).im ≠ 0) {w w' : Flat.Chain}
    (hw : x = Flat.chainMap w) (hw' : x = Flat.chainMap w') : w = w' := by
  rcases w with v | v <;> rcases w' with v' | v'
  · rw [(eq_chainMap_inl_iff.1 hw).2.2.2, (eq_chainMap_inl_iff.1 hw').2.2.2]
  · exact absurd (le_antisymm (eq_chainMap_inr_iff.1 hw').2.2.1 (eq_chainMap_inl_iff.1 hw).2.2.1) hx
  · exact absurd (le_antisymm (eq_chainMap_inr_iff.1 hw).2.2.1 (eq_chainMap_inl_iff.1 hw').2.2.1) hx
  · rw [(eq_chainMap_inr_iff.1 hw).2.2.2, (eq_chainMap_inr_iff.1 hw').2.2.2]

/-- On the chain the first two coordinates are real. -/
theorem im_of_eq_chainMap {x : Fin 3 → ℂ} {w : Flat.Chain} (h : x = Flat.chainMap w) :
    (x 0).im = 0 ∧ (x 1).im = 0 := by
  rcases w with v | v
  · exact ⟨(eq_chainMap_inl_iff.1 h).1, (eq_chainMap_inl_iff.1 h).2.1⟩
  · exact ⟨(eq_chainMap_inr_iff.1 h).1, (eq_chainMap_inr_iff.1 h).2.1⟩

/-- A curve whose interior misses the chain has intersection number zero with it. -/
theorem intersectionNumber_eq_zero (h : ∀ p, 0 < (EuclideanHalfSpace.toComplex p).im →
      (polyCurve P p 0).im = 0 → (polyCurve P p 1).im ≠ 0) :
    Manifold.intersectionNumber (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure)
      (polyCurve P) Flat.chainMap = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  rcases eq_or_ne (EuclideanHalfSpace.toComplex q.1).im 0 with hq | hq
  · exact intersectionSign_boundary P hq q.2
  · exact Manifold.intersectionSign_of_ne fun h' =>
      h _ (lt_of_le_of_ne q.1.2 hq.symm) (im_of_eq_chainMap h').1 (im_of_eq_chainMap h').2

/-- The intersection number of a curve whose interior meets the chain once. -/
theorem intersectionNumber_eq {p₀ : EuclideanHalfSpace 2} (h0 : (polyCurve P p₀ 0).im = 0)
    (h1 : (polyCurve P p₀ 1).im = 0) (h2 : (polyCurve P p₀ 2).im ≠ 0)
    (hA : ((starRingEnd ℂ) (aeval (EuclideanHalfSpace.toComplex p₀) (derivative (P 0))) *
      aeval (EuclideanHalfSpace.toComplex p₀) (derivative (P 1))).im ≠ 0)
    (hu : ∀ p, 0 < (EuclideanHalfSpace.toComplex p).im → (polyCurve P p 0).im = 0 →
      (polyCurve P p 1).im = 0 → p = p₀) :
    Manifold.intersectionNumber (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure)
      (polyCurve P) Flat.chainMap =
      if 0 < (polyCurve P p₀ 2).im *
        ((starRingEnd ℂ) (aeval (EuclideanHalfSpace.toComplex p₀) (derivative (P 0))) *
          aeval (EuclideanHalfSpace.toComplex p₀) (derivative (P 1))).im then 1 else -1 := by
  have key : ∀ w₀, polyCurve P p₀ = Flat.chainMap w₀ → ∀ q, q ≠ (p₀, w₀) →
      Manifold.intersectionSign (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
        Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure)
        (polyCurve P) Flat.chainMap q.1 q.2 = 0 := fun w₀ hw q hq => by
    rcases eq_or_ne (EuclideanHalfSpace.toComplex q.1).im 0 with hq1 | hq1
    · exact intersectionSign_boundary P hq1 q.2
    · refine Manifold.intersectionSign_of_ne fun h' => hq ?_
      have e := hu _ (lt_of_le_of_ne q.1.2 hq1.symm) (im_of_eq_chainMap h').1
        (im_of_eq_chainMap h').2
      exact Prod.ext e (eq_of_chainMap_eq h2 (e ▸ h') hw)
  rw [Manifold.intersectionNumber]
  rcases lt_or_gt_of_ne h2 with h2' | h2'
  · have hw : polyCurve P p₀ = Flat.chainMap (.inr (lift (polyCurve P p₀))) :=
      eq_chainMap_inr_iff.2 ⟨h0, h1, h2'.le, rfl⟩
    rw [finsum_eq_single _ (p₀, Sum.inr (lift (polyCurve P p₀))) (key _ hw),
      intersectionSign_flat (e := -1) (by norm_num) hA hw (sumDeriv_polyCurve_inr P _ _)]
    exact if_congr (by rw [neg_one_mul, neg_pos]; exact (smul_pos_iff_of_neg_left h2').symm) rfl rfl
  · have hw : polyCurve P p₀ = Flat.chainMap (.inl (lift (polyCurve P p₀))) :=
      eq_chainMap_inl_iff.2 ⟨h0, h1, h2'.le, rfl⟩
    rw [finsum_eq_single _ (p₀, Sum.inl (lift (polyCurve P p₀))) (key _ hw),
      intersectionSign_flat (e := 1) one_ne_zero hA hw (sumDeriv_polyCurve_inl P _ _)]
    exact if_congr (by rw [one_mul, mul_pos_iff_of_pos_left h2']) rfl rfl

/-- A vector whose first two coordinates do not vanish both is no multiple of `∂/∂x₃`. -/
theorem linearIndependent_field {A : Fin 3 → ℂ} (hA : A 0 ≠ 0 ∨ A 1 ≠ 0) :
    LinearIndependent ℝ ![A, Flat.real Flat.field] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [Flat.real_apply, Flat.field] at h0 h1 h2
  have hs : s = 0 := by
    rcases hA with hA | hA
    · exact h0.resolve_right hA
    · exact h1.resolve_right hA
  subst hs
  exact ⟨rfl, by simpa using h2⟩

/-- The boundary of a curve is not tangent to `∂/∂x₃` where its first two coordinates move. -/
theorem exists_linearIndependent_polyCurve {p : EuclideanHalfSpace 2}
    (hp : p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (h : aeval (EuclideanHalfSpace.toComplex p) (derivative (P 0)) ≠ 0 ∨
      aeval (EuclideanHalfSpace.toComplex p) (derivative (P 1)) ≠ 0) :
    ∃ m, Flat.real m = polyCurve P p ∧ LinearIndependent ℝ
      ![(show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve P) p
          (EuclideanSpace.single 1 (1 : ℝ))),
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real m Flat.field)] := by
  refine ⟨WithLp.toLp 2 fun k => (polyCurve P p k).re, funext fun k => Complex.ext rfl
    (im_aeval_of_boundary ((mem_boundary_half p).1 hp) _).symm, ?_⟩
  have h1 : planeEquiv (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by
    apply Complex.ext <;> simp [planeEquiv_apply]
  have e := mfderiv_polyCurve P p (EuclideanSpace.single 1 (1 : ℝ))
  simp only [h1, mul_one] at e
  exact (congrArg₂ (fun a b : Fin 3 → ℂ => LinearIndependent ℝ ![a, b]) e (mfderiv_real _ _)).mpr
    (linearIndependent_field h)

/-- The interior of a curve misses `ℝ³` if its third coordinate is not real where the first two
are. -/
theorem notMem_range_polyCurve (h : ∀ p, 0 < (EuclideanHalfSpace.toComplex p).im →
      (polyCurve P p 0).im = 0 → (polyCurve P p 1).im = 0 → (polyCurve P p 2).im ≠ 0)
    {p : EuclideanHalfSpace 2} (hp : p ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2)) :
    polyCurve P p ∉ range Flat.real := by
  rintro ⟨x, hx⟩
  have hk : ∀ k, (polyCurve P p k).im = 0 := fun k => by rw [← hx]; exact Complex.ofReal_im _
  exact h p ((mem_interior_half p).1 hp) (hk 0) (hk 1) (hk 2)

/-- The interior of a curve is transverse to the chain if the derivatives of the first two
coordinates are independent over `ℝ` where these are real. -/
theorem surjective_polyCurve (h : ∀ p, 0 < (EuclideanHalfSpace.toComplex p).im →
      (polyCurve P p 0).im = 0 → (polyCurve P p 1).im = 0 → ((starRingEnd ℂ)
        (aeval (EuclideanHalfSpace.toComplex p) (derivative (P 0))) *
          aeval (EuclideanHalfSpace.toComplex p) (derivative (P 1))).im ≠ 0)
    {p : EuclideanHalfSpace 2} (hp : p ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2)) {w : Flat.Chain}
    (hw : polyCurve P p = Flat.chainMap w) : Function.Surjective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve P) Flat.chainMap p w) := by
  have h' := h p ((mem_interior_half p).1 hp) (im_of_eq_chainMap hw).1 (im_of_eq_chainMap hw).2
  rcases w with v | v
  · exact sumDeriv_polyCurve_inl P p v ▸ (crossing_bijective one_ne_zero h').2
  · exact sumDeriv_polyCurve_inr P p v ▸ (crossing_bijective (by norm_num) h').2

/-- The family of curves whose boundary, for `s = 0`, is tangent to `∂/∂x₃` at the origin. -/
def cusp (a s : ℝ) : Fin 3 → ℝ[X] := ![X ^ 2, X * (X ^ 2 + C s), C a * X]

/-- The first family of curves in coordinates. -/
theorem polyCurve_cusp (a s : ℝ) (p : EuclideanHalfSpace 2) :
    polyCurve (cusp a s) p = ![EuclideanHalfSpace.toComplex p ^ 2,
      EuclideanHalfSpace.toComplex p * (EuclideanHalfSpace.toComplex p ^ 2 + s),
      a * EuclideanHalfSpace.toComplex p] := by
  funext k
  fin_cases k <;> simp [polyCurve, cusp]

/-- The derivatives of the curves of the first family. -/
theorem derivative_cusp (a s : ℝ) (z : ℂ) :
    (fun k => aeval z (derivative (cusp a s k))) = ![2 * z, 3 * z ^ 2 + s, (a : ℂ)] := by
  funext k
  fin_cases k <;> simp [cusp, one_add_one_eq_two]
  ring

/-- In the interior the curve meets the chain where `z = i √s`. -/
theorem cusp_meets {a s : ℝ} {p : EuclideanHalfSpace 2}
    (hp : 0 < (EuclideanHalfSpace.toComplex p).im) (h0 : (polyCurve (cusp a s) p 0).im = 0)
    (h1 : (polyCurve (cusp a s) p 1).im = 0) :
    (EuclideanHalfSpace.toComplex p).re = 0 ∧ (EuclideanHalfSpace.toComplex p).im ^ 2 = s := by
  rw [polyCurve_cusp] at h0 h1
  set z := EuclideanHalfSpace.toComplex p
  have hx : z.re = 0 := by
    simp [pow_two, Complex.mul_im] at h0
    nlinarith
  refine ⟨hx, ?_⟩
  simp [pow_two, Complex.mul_im, Complex.mul_re, hx] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hp.ne'
  · linarith

/-- The point `i t` of the half-plane. -/
def onAxis (t : ℝ) (ht : 0 ≤ t) : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 0 t, by simpa⟩

/-- The complex coordinate of the point `i t`. -/
theorem toComplex_onAxis (t : ℝ) (ht : 0 ≤ t) :
    EuclideanHalfSpace.toComplex (onAxis t ht) = t * Complex.I := by
  apply Complex.ext <;> simp [onAxis, EuclideanHalfSpace.toComplex]

/-- For `s < 0` the curve misses the chain. -/
theorem intersectionNumber_cusp_of_neg (a : ℝ) {s : ℝ} (hs : s < 0) :
    Manifold.intersectionNumber (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure)
      (polyCurve (cusp a s)) Flat.chainMap = 0 :=
  intersectionNumber_eq_zero _ fun _ hp h0 h1 =>
    hs.not_ge ((cusp_meets hp h0 h1).2 ▸ sq_nonneg _)

/-- For `s > 0` the curve meets the chain once, with the sign of `a`. -/
theorem intersectionNumber_cusp_of_pos {a s : ℝ} (ha : a ≠ 0) (hs : 0 < s) :
    Manifold.intersectionNumber (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure)
      (polyCurve (cusp a s)) Flat.chainMap = if 0 < a then 1 else -1 := by
  have hr := Real.sqrt_pos.2 hs
  have hr2 := Real.sq_sqrt hs.le
  set r := √s
  have hz := toComplex_onAxis r hr.le
  have hd := derivative_cusp a s (EuclideanHalfSpace.toComplex (onAxis r hr.le))
  have hc := polyCurve_cusp a s (onAxis r hr.le)
  rw [hz] at hc hd
  have hA : ((starRingEnd ℂ) (aeval (r * Complex.I) (derivative (cusp a s 0))) *
      aeval (r * Complex.I) (derivative (cusp a s 1))).im = 4 * r * s := by
    rw [congrFun hd 0, congrFun hd 1]
    simp [pow_two, Complex.mul_im, Complex.mul_re]
    nlinarith
  rw [intersectionNumber_eq (p₀ := onAxis r hr.le), hz, hA, hc]
  · refine if_congr ?_ rfl rfl
    simp only [Matrix.cons_val, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [show a * r * (4 * r * s) = a * (4 * r ^ 2 * s) by ring]
    exact mul_pos_iff_of_pos_right (by positivity)
  · rw [hc]
    simp [pow_two, Complex.mul_im]
  · rw [hc]
    simp [pow_two, Complex.mul_im, Complex.mul_re]
    right
    nlinarith
  · rw [hc]
    simp [ha, hr.ne']
  · rw [hz, hA]
    positivity
  · intro p hp h0 h1
    obtain ⟨hx, hy⟩ := cusp_meets hp h0 h1
    refine EuclideanHalfSpace.toComplex_injective ?_
    rw [hz]
    refine Complex.ext (by simpa using hx) ?_
    simpa using (sq_eq_sq₀ hp.le hr.le).1 (hy.trans hr2.symm)

/-- The family of curves with an interior point that, for `s = 0`, passes through `ℝ³`. -/
def through (s : ℝ) : Fin 3 → ℝ[X] := ![X * (X ^ 2 + 1), X ^ 2 + 1, C s * X]

/-- The second family of curves in coordinates. -/
theorem polyCurve_through (s : ℝ) (p : EuclideanHalfSpace 2) :
    polyCurve (through s) p =
      ![EuclideanHalfSpace.toComplex p * (EuclideanHalfSpace.toComplex p ^ 2 + 1),
        EuclideanHalfSpace.toComplex p ^ 2 + 1, s * EuclideanHalfSpace.toComplex p] := by
  funext k
  fin_cases k <;> simp [polyCurve, through]

/-- The derivatives of the curves of the second family. -/
theorem derivative_through (s : ℝ) (z : ℂ) :
    (fun k => aeval z (derivative (through s k))) = ![3 * z ^ 2 + 1, 2 * z, (s : ℂ)] := by
  funext k
  fin_cases k <;> simp [through, one_add_one_eq_two]
  ring

/-- In the interior the curve meets the chain where `z = i`. -/
theorem through_meets {s : ℝ} {p : EuclideanHalfSpace 2}
    (hp : 0 < (EuclideanHalfSpace.toComplex p).im) (h0 : (polyCurve (through s) p 0).im = 0)
    (h1 : (polyCurve (through s) p 1).im = 0) : EuclideanHalfSpace.toComplex p = Complex.I := by
  rw [polyCurve_through] at h0 h1
  set z := EuclideanHalfSpace.toComplex p
  have hx : z.re = 0 := by
    simp [pow_two, Complex.mul_im] at h1
    nlinarith
  simp [pow_two, Complex.mul_im, Complex.mul_re, hx] at h0
  refine Complex.ext hx ?_
  rcases h0 with h0 | h0
  · exact absurd h0 hp.ne'
  · rw [Complex.I_im]
    nlinarith

/-- The curve meets the chain once, and the sign changes when it passes through `ℝ³`. -/
theorem intersectionNumber_through {s : ℝ} (hs : s ≠ 0) :
    Manifold.intersectionNumber (BorderedRiemannSurface.orientation (EuclideanHalfSpace 2))
      Flat.chainOrientation (almostComplexOrientation Flat.isAlmostComplexStructure)
      (polyCurve (through s)) Flat.chainMap = if s < 0 then 1 else -1 := by
  have hz : EuclideanHalfSpace.toComplex (onAxis 1 zero_le_one) = Complex.I := by
    rw [toComplex_onAxis, Complex.ofReal_one, one_mul]
  have hd := derivative_through s Complex.I
  have hc := polyCurve_through s (onAxis 1 zero_le_one)
  rw [hz] at hc
  have hA : ((starRingEnd ℂ) (aeval Complex.I (derivative (through s 0))) *
      aeval Complex.I (derivative (through s 1))).im = -4 := by
    rw [congrFun hd 0, congrFun hd 1]
    norm_num
  rw [intersectionNumber_eq (p₀ := onAxis 1 zero_le_one), hz, hA, hc]
  · refine if_congr ?_ rfl rfl
    simp
    constructor <;> intro h <;> linarith
  · simp [hc]
  · simp [hc]
  · simp [hc, hs]
  · rw [hz, hA]
    norm_num
  · exact fun p hp h0 h1 =>
      EuclideanHalfSpace.toComplex_injective ((through_meets hp h0 h1).trans hz.symm)

/-- The boundary of the curve is tangent to `∂/∂x₃` for `s = 0` only. -/
theorem derivative_cusp_ne_zero (a : ℝ) {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    aeval z (derivative (cusp a s 0)) ≠ 0 ∨ aeval z (derivative (cusp a s 1)) ≠ 0 := by
  have hd := derivative_cusp a s z
  rw [congrFun hd 0, congrFun hd 1]
  by_contra! h
  have hz : z = 0 := by simpa using h.1
  simp [hz, hs] at h

/-- Where its interior meets the chain the curve is off `ℝ³` and transverse. -/
theorem cusp_transverse {a s : ℝ} (ha : a ≠ 0) {p : EuclideanHalfSpace 2}
    (hp : 0 < (EuclideanHalfSpace.toComplex p).im) (h0 : (polyCurve (cusp a s) p 0).im = 0)
    (h1 : (polyCurve (cusp a s) p 1).im = 0) :
    (polyCurve (cusp a s) p 2).im ≠ 0 ∧ ((starRingEnd ℂ)
      (aeval (EuclideanHalfSpace.toComplex p) (derivative (cusp a s 0))) *
        aeval (EuclideanHalfSpace.toComplex p) (derivative (cusp a s 1))).im ≠ 0 := by
  obtain ⟨hx, hy⟩ := cusp_meets hp h0 h1
  have hd := derivative_cusp a s (EuclideanHalfSpace.toComplex p)
  rw [polyCurve_cusp, congrFun hd 0, congrFun hd 1]
  set z := EuclideanHalfSpace.toComplex p
  refine ⟨by simp [ha, hp.ne'], ne_of_gt ?_⟩
  have h : ((starRingEnd ℂ) (2 * z) * (3 * z ^ 2 + s)).im = 4 * z.im ^ 3 := by
    simp [pow_succ, Complex.mul_im, Complex.mul_re, hx]
    nlinarith
  exact lt_of_lt_of_eq (by positivity) h.symm

/-- The first two components of the curves have no common critical point. -/
theorem derivative_through_ne_zero (s : ℝ) (z : ℂ) :
    aeval z (derivative (through s 0)) ≠ 0 ∨ aeval z (derivative (through s 1)) ≠ 0 := by
  have hd := derivative_through s z
  rw [congrFun hd 0, congrFun hd 1]
  by_contra! h
  have hz : z = 0 := by simpa using h.2
  simp [hz] at h

/-- An interior point of the curve over the chain has the height `s`, and the curve is transverse
there. -/
theorem through_transverse {s : ℝ} {p : EuclideanHalfSpace 2}
    (hp : 0 < (EuclideanHalfSpace.toComplex p).im) (h0 : (polyCurve (through s) p 0).im = 0)
    (h1 : (polyCurve (through s) p 1).im = 0) :
    (polyCurve (through s) p 2).im = s ∧ ((starRingEnd ℂ)
      (aeval (EuclideanHalfSpace.toComplex p) (derivative (through s 0))) *
        aeval (EuclideanHalfSpace.toComplex p) (derivative (through s 1))).im ≠ 0 := by
  have hz := through_meets hp h0 h1
  have hd := derivative_through s Complex.I
  rw [polyCurve_through, hz, congrFun hd 0, congrFun hd 1]
  exact ⟨by simp, by norm_num⟩

/-- For `s = 0` the boundary runs along `∂/∂x₃` at the origin. -/
theorem mfderiv_cusp (a : ℝ) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve (cusp a 0)) (onAxis 0 le_rfl)
      (EuclideanSpace.single 1 (1 : ℝ)) = a • Flat.real Flat.field := by
  have hz : EuclideanHalfSpace.toComplex (onAxis 0 le_rfl) = 0 := by simp [toComplex_onAxis]
  refine (mfderiv_polyCurve _ _ _).trans ?_
  rw [hz]
  funext k
  rw [congrFun (derivative_cusp a 0 0) k]
  fin_cases k <;> simp [planeEquiv_apply, Flat.real_apply, Flat.field, Complex.ext_iff]

/-- For `s = 0` the point `i` goes to the origin. -/
theorem polyCurve_through_zero : polyCurve (through 0) (onAxis 1 zero_le_one) = Flat.real 0 := by
  rw [polyCurve_through, toComplex_onAxis]
  funext k
  fin_cases k <;> simp [Flat.real_apply]

/-- A curve whose interior touches the chain. -/
def touch : Fin 3 → ℝ[X] := ![X * (X ^ 2 + 1) ^ 2, X ^ 2, X]

/-- The derivative of the curve that touches the chain. -/
theorem derivative_touch (z : ℂ) : (fun k => aeval z (derivative (touch k))) =
    ![(z ^ 2 + 1) * (5 * z ^ 2 + 1), 2 * z, 1] := by
  funext k
  fin_cases k <;> simp [touch, derivative_pow]
  ring

/-- The boundary of the curve is nowhere tangent to `∂/∂x₃`. -/
theorem derivative_touch_ne_zero (z : ℂ) :
    aeval z (derivative (touch 0)) ≠ 0 ∨ aeval z (derivative (touch 1)) ≠ 0 := by
  have hd := derivative_touch z
  rw [congrFun hd 0, congrFun hd 1]
  by_contra! h
  have hz : z = 0 := by simpa using h.2
  simp [hz] at h

/-- The point of the chain where the curve touches it. -/
theorem polyCurve_touch : polyCurve touch (onAxis 1 zero_le_one) =
    Flat.chainMap (.inl (lift (polyCurve touch (onAxis 1 zero_le_one)))) := by
  refine eq_chainMap_inl_iff.2 ⟨?_, ?_, ?_, rfl⟩ <;> simp [polyCurve, touch, toComplex_onAxis]

/-- The curve that touches the chain is not transverse to it. -/
theorem not_surjective_touch (v : EuclideanHalfSpace 4) : ¬ Function.Surjective
    (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (polyCurve touch) Flat.chainMap
      (onAxis 1 zero_le_one) (.inl v)) := by
  rw [sumDeriv_polyCurve_inl]
  intro h
  obtain ⟨q, hq⟩ := h ![Complex.I, 0, 0]
  have h0 := congrArg Complex.im (congrFun hq 0)
  rw [crossing_apply, toComplex_onAxis, derivative_touch, Flat.halfLinear_apply] at h0
  simp at h0

end SkeinCount
