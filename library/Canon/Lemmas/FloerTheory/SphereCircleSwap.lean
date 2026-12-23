/-
A diffeomorphism of the product of the sphere and the circle exchanging two vector field classes.
-/
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# A symmetry of `S² × S¹` that reverses the radial field

A reflection of the sphere together with the inversion of the circle preserves the orientation
of the product and fixes the points over two poles and the unit.  It comes from the inversion of
punctured space in the unit sphere followed by the reflection, so it carries the radial field to
its opposite.

## Main results

* `FloerTheory.SphereCircleSwap.swap`: the diffeomorphism.
* `FloerTheory.SphereCircleSwap.preserves_swap`: it preserves orientation.
* `FloerTheory.SphereCircleSwap.mfderiv_swap_radialField`: it reverses the radial field.
* `FloerTheory.SphereCircleSwap.swap_apply_single`: it fixes the point of the first axis.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold HeegaardFloer.SphereCircleModel

noncomputable section

namespace FloerTheory.SphereCircleSwap

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The complex numbers have real dimension two. -/
theorem fact_finrank_complex : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

attribute [local instance] fact_finrank_complex

/-- The signs of the reflection in the plane of the first two axes. -/
def reflectionSign : Fin 3 → ℝ := ![1, 1, -1]

/-- The reflection of space in the plane of the first two axes. -/
def planeReflection : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2
    ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ]

/-- The reflection in coordinates. -/
theorem planeReflection_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    planeReflection y i = reflectionSign i * y i := by
  fin_cases i <;> simp [planeReflection, reflectionSign]

/-- Reflect the sphere and invert the circle. -/
def swap : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space where
  toEquiv := (sphereEquiv planeReflection).prodCongr (Equiv.inv Circle)
  contMDiff_toFun := contMDiff_ofProd.comp
    ((((contMDiff_sphereEquiv planeReflection).of_le le_top).comp
      (contMDiff_fst.comp contMDiff_toProd)).prodMk (contMDiff_snd.comp contMDiff_toProd).inv)
  contMDiff_invFun := contMDiff_ofProd.comp
    ((((contMDiff_sphereEquiv planeReflection.symm).of_le le_top).comp
      (contMDiff_fst.comp contMDiff_toProd)).prodMk (contMDiff_snd.comp contMDiff_toProd).inv)

/-- The symmetry in coordinates. -/
theorem swap_apply (p : Space) : swap p = (sphereEquiv planeReflection p.1, p.2⁻¹) := rfl

/-- The symmetry fixes the point of the first axis over the unit. -/
theorem swap_apply_single (h : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    swap (⟨_, h⟩, 1) = (⟨_, h⟩, 1) := by
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) inv_one
  show planeReflection (EuclideanSpace.single 0 1) i = _
  rw [planeReflection_apply]
  fin_cases i <;> simp [reflectionSign]

/-- Along the curve of a field the symmetry is the inversion in the unit sphere, reflected. -/
theorem developing_swap_flow (j : Fin 3) (p : Space) (s : ℝ) :
    developing (swap p) (swap (flow j (p, s))) =
      (‖moved j (p, s)‖ ^ 2)⁻¹ • planeReflection (moved j (p, s)) := by
  have hpos : 0 < ‖moved j (p, s)‖ := norm_pos_iff.2 (moved_ne_zero j _)
  obtain ⟨ha, hb⟩ := norm_moved_mem j (p, s)
  have h1 : -1 ≤ Real.log ‖moved j (p, s)‖ := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : ‖moved j (p, s)‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos two_pos]; linarith
    linarith
  have h2 : Real.log ‖moved j (p, s)‖ ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hc : (((swap (flow j (p, s))).2 : Circle) : ℂ) / ((swap p).2 : ℂ) =
      Complex.exp ((-Real.log ‖moved j (p, s)‖ : ℝ) * Complex.I) := by
    have hd : ∀ a b : Circle, (a * b)⁻¹ / a⁻¹ = b⁻¹ := fun a b => by simp [mul_comm]
    rw [← Circle.coe_div, ← Circle.coe_exp]
    exact congrArg (fun z : Circle => (z : ℂ)) ((hd _ _).trans (Circle.exp_neg _).symm)
  have him : (((-Real.log ‖moved j (p, s)‖ : ℝ) : ℂ) * Complex.I).im =
      -Real.log ‖moved j (p, s)‖ := by simp
  unfold developing
  rw [hc, Complex.log_exp (by rw [him]; linarith [Real.pi_gt_three])
    (by rw [him]; linarith [Real.pi_gt_three]), him, Real.exp_neg, Real.exp_log hpos]
  show ‖moved j (p, s)‖⁻¹ • planeReflection (‖moved j (p, s)‖⁻¹ • moved j (p, s)) = _
  rw [map_smul, smul_smul, sq, mul_inv]

/-- The coefficient along the `k`-th field of the image of the `j`-th. -/
def swapCoeff (p : Space) (j k : Fin 3) : ℝ :=
  reflectionSign k * ((if k = j then 1 else 0) - 2 * sphereCoords p j * sphereCoords p k)

/-- The images of the fields. -/
theorem mfderiv_swap_frame (j : Fin 3) (p : Space) :
    mfderiv (𝓡 3) (𝓡 3) swap p (frame j p) = ∑ k, swapCoeff p j k • frame k (swap p) := by
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing (swap p)) (swap p)).toLinearMap
  have hDk : ∀ k, D (frame k (swap p)) = (1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ) :=
    fun k => mfderiv_developing_frame k (swap p)
  let fr : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => frame k (swap p)
  have hDsum : ∀ (c : Fin 3 → ℝ) (i : Fin 3), D (∑ k, c k • fr k) i = c i / 2 := fun c i => by
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, show ∀ k, D (fr k) = _ from hDk]
    simp [div_eq_mul_inv]
  have hinj : Function.Injective D :=
    LinearMap.injective_iff_surjective.2 fun y =>
      ⟨∑ k, (2 * y k) • fr k, PiLp.ext fun i => (hDsum _ i).trans (by ring)⟩
  refine hinj ?_
  have hdev : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing (swap p))
      (swap p) := (contMDiffAt_developing _).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3) swap p :=
    swap.contMDiff.mdifferentiable (by simp) p
  have h1 := hasDerivAt_comp_flow j p (hdev.comp p hs)
  have h2 : Manifold.frameDeriv frame j (developing (swap p) ∘ swap) p =
      D (mfderiv (𝓡 3) (𝓡 3) swap p (frame j p)) := by
    unfold Manifold.frameDeriv
    rw [mfderiv_comp p hdev hs]
    rfl
  rw [← h2]
  refine h1.unique ?_
  simp only [Function.comp_apply, developing_swap_flow]
  have hm : HasDerivAt (fun s : ℝ => moved j (p, s))
      ((1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 := by
    have := (((Real.hasDerivAt_sin 0).div_const 2).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add (p.1 : EuclideanSpace ℝ (Fin 3))
    simpa [moved] using this
  have hn := ((hasDerivAt_norm_moved j p).pow 2).inv
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (moved_ne_zero j _)))
  have hA := planeReflection.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) hm
  refine (hn.smul hA).congr_deriv ?_
  have h0 : moved j (p, 0) = (p.1 : EuclideanSpace ℝ (Fin 3)) := by simp [moved]
  have hp : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  refine PiLp.ext fun i => Eq.trans ?_ (hDsum (swapCoeff p j) i).symm
  simp [h0, hp, swapCoeff, sphereCoords, planeReflection_apply]
  split_ifs <;> ring

/-- The symmetry preserves the orientation of the product. -/
theorem preserves_swap : orientation.Preserves orientation swap := fun p => by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (isLocalFrameOn_frame.toBasisAt (mem_univ p))
    (isLocalFrameOn_frame.toBasisAt (mem_univ (swap p))) rfl rfl ?_
  set b' := isLocalFrameOn_frame.toBasisAt (mem_univ (swap p)) with hb'
  have hM : b'.toMatrix (fun i => mfderiv (𝓡 3) (𝓡 3) swap p
      (isLocalFrameOn_frame.toBasisAt (mem_univ p) i)) =
      Matrix.of fun k j => swapCoeff p j k := by
    ext k j
    rw [Basis.toMatrix_apply, IsLocalFrameOn.toBasisAt_coe, mfderiv_swap_frame]
    have : ∀ m, frame m (swap p) = b' m := fun m => by
      rw [hb', IsLocalFrameOn.toBasisAt_coe]
    simp only [this, Basis.repr_sum_self, Matrix.of_apply]
  have hsum := sum_sq_sphereCoords p
  rw [Fin.sum_univ_three] at hsum
  rw [Basis.det_apply, hM, Matrix.det_fin_three]
  simp [swapCoeff, reflectionSign]
  nlinarith [hsum]

/-- The symmetry carries the radial field to its opposite. -/
theorem mfderiv_swap_radialField (p : Space) :
    mfderiv (𝓡 3) (𝓡 3) swap p (radialField p) = -radialField (swap p) := by
  have hsum := sum_sq_sphereCoords p
  rw [Fin.sum_univ_three] at hsum
  have hcoord : ∀ k, sphereCoords (swap p) k = reflectionSign k * sphereCoords p k :=
    fun k => planeReflection_apply _ k
  unfold radialField
  rw [map_sum]
  simp only [map_smul, mfderiv_swap_frame, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← neg_smul, hcoord]
  congr 1
  fin_cases k <;> simp [swapCoeff, Fin.sum_univ_three]
  · linear_combination (-2 * (reflectionSign 0 * sphereCoords p 0)) * hsum
  · linear_combination (-2 * (reflectionSign 1 * sphereCoords p 1)) * hsum
  · linear_combination (-2 * (reflectionSign 2 * sphereCoords p 2)) * hsum

end FloerTheory.SphereCircleSwap
