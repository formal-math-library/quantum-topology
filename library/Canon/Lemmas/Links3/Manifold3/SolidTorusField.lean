/-
An outward vector field on the open solid torus.
-/
import Canon.Lemmas.Links3.Manifold3.GreatCircleCoordinates
import Canon.Lemmas.Links3.Manifold3.PushedField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An outward vector field on the open solid torus

The complement of a great circle is an open solid torus.  It has an outward vector field, which runs
along the core near the core and straight out of the end far from it.

## Main result

* `Published3.exists_field_greatCircleComplement`: this field.
-/

noncomputable section

namespace Published3

open Set Filter Topology Knot.SphereTube CliffordSplitting Kirby
open scoped Manifold ContDiff

theorem swap_tube_mem_complement (y : ℝ × ℂ) :
    swapDiffeomorph (tube 0 0 y) ∈ greatCircle.complement := by
  refine (mem_complement_iff _).2 ?_
  rw [wCoord_swap]
  refine ne_of_eq_of_ne (zCoord_tubeFun 0 y) (mul_ne_zero ?_ (Complex.exp_ne_zero _))
  rw [Complex.ofReal_ne_zero, rho]
  positivity

/-- The coordinate along the core and the disc coordinate of the open solid torus. -/
def coreDiscMap (y : ℝ × ℂ) : greatCircleComplement.carrier :=
  ⟨swapDiffeomorph (tube 0 0 y), swap_tube_mem_complement y⟩

theorem isLocalDiffeomorph_coreDiscMap :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ coreDiscMap := by
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun y =>
      (⟨swapDiffeomorph (tube 0 0 y), swap_tube_mem_complement y⟩ : greatCircle.complement)) :=
    fun y => Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
      (((tube 0).isLocalDiffeomorphAt_self 0 y).comp _ _ (swapDiffeomorph.isLocalDiffeomorph _))
  exact h

/-- The field in the coordinates. -/
def solidTorusField (y : ℝ × ℂ) : ℝ × ℂ :=
  (Real.smoothTransition (1 - Real.exp 2 * Complex.normSq y.2), y.2)

theorem exists_add_of_coreDiscMap_eq {y y' : ℝ × ℂ} (h : coreDiscMap y = coreDiscMap y') :
    ∃ k : ℤ, y = y' + (k * (2 * Real.pi), 0) := by
  obtain ⟨-, h1, k, h2⟩ := (tube 0).injective (swapDiffeomorph.injective (congrArg Subtype.val h))
  exact ⟨k, Prod.ext (by simpa using sub_eq_iff_eq_add'.1 h2) (by simpa using h1)⟩

theorem coreDiscMap_surjective : Function.Surjective coreDiscMap := by
  intro x
  have hw : 0 < ‖wCoord x.1‖ := norm_pos_iff.2 ((mem_complement_iff _).1 x.2)
  have h1 : rho ((wCoord x.1).arg, (‖wCoord x.1‖⁻¹ : ℝ) * zCoord x.1) = ‖wCoord x.1‖⁻¹ := by
    have h2 := norm_sq_add_norm_sq x.1
    rw [rho, norm_mul, Complex.norm_real, norm_inv, norm_norm, Real.sqrt_eq_iff_mul_self_eq
      (by positivity) (by positivity)]
    field_simp
    linarith
  refine ⟨((wCoord x.1).arg, (‖wCoord x.1‖⁻¹ : ℝ) * zCoord x.1), Subtype.ext (sphere_ext ?_ ?_)⟩
  · refine (zCoord_swap _).trans ((wCoord_tubeFun 0 _).trans ?_)
    rw [h1, inv_inv]
    have h2 : (‖wCoord x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
    simp [twist, h2]
  · refine (wCoord_swap _).trans ((zCoord_tubeFun 0 _).trans ?_)
    rw [h1, inv_inv]
    exact Complex.norm_mul_exp_arg_mul_I _

theorem hasMFDerivAt_coreDiscMap (y : ℝ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap y
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap y) :=
  (isLocalDiffeomorph_coreDiscMap.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt

theorem mfderiv_add_of_periodic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : ℝ × ℂ → M} {c : ℝ × ℂ}
    (hf : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f) (hc : ∀ z, f (z + c) = f z) (y v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (y + c) v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f y v := by
  have h1 : HasFDerivAt (fun z : ℝ × ℂ => z + c) (.id ℝ (ℝ × ℂ)) y := (hasFDerivAt_id y).add_const _
  have h2 := HasMFDerivAt.comp y (hf (y + c)).hasMFDerivAt h1.hasMFDerivAt
  have h3 : f ∘ (fun z : ℝ × ℂ => z + c) = f := funext hc
  rw [h3] at h2
  exact (congrArg (fun L => L v) h2.mfderiv).symm

theorem coreDiscMap_add (k : ℤ) (z : ℝ × ℂ) :
    coreDiscMap (z + (k * (2 * Real.pi), 0)) = coreDiscMap z := by
  refine Subtype.ext (congrArg swapDiffeomorph ?_)
  refine (congrArg (tube 0 0) (Prod.ext ?_ (add_zero z.2))).trans
    ((tube 0).apply_add_int_mul 0 z.1 k z.2)
  simp

theorem mfderiv_coreDiscMap_eq {y y' : ℝ × ℂ} (h : coreDiscMap y = coreDiscMap y') :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap y (solidTorusField y) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap y' (solidTorusField y') := by
  obtain ⟨k, rfl⟩ := exists_add_of_coreDiscMap_eq h
  have h4 : solidTorusField (y' + (k * (2 * Real.pi), 0)) = solidTorusField y' := by
    simp [solidTorusField]
  rw [h4]
  exact mfderiv_add_of_periodic (isLocalDiffeomorph_coreDiscMap.contMDiff.mdifferentiable
    (by simp)) (coreDiscMap_add k) _ _

theorem torusEnd_eq_coreDiscMap (q : Circle × Circle) (t : ℝ) :
    greatCircleComplement.torusEnd () (q, t) =
      coreDiscMap ((q.2 : ℂ).arg, Real.exp t • (q.1 : ℂ)) := by
  refine Subtype.ext ((swap_puncture q t).symm.trans ?_)
  rw [greatCirclePuncture, neg_neg]
  rfl

/-- The direction along the end in the coordinates of the solid torus. -/
theorem mfderiv_torusEnd_line (q : Circle × Circle) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => greatCircleComplement.torusEnd () (q, r)) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap
        ((q.2 : ℂ).arg, Real.exp t • (q.1 : ℂ)) (((0 : ℝ), Real.exp t • (q.1 : ℂ)) : ℝ × ℂ) := by
  have h1 : HasFDerivAt (fun r : ℝ => ((q.2 : ℂ).arg, Real.exp r • (q.1 : ℂ))) _ t :=
    (hasFDerivAt_const _ _).prodMk ((Real.hasDerivAt_exp t).smul_const (q.1 : ℂ)).hasFDerivAt
  have h2 := HasMFDerivAt.comp t (hasMFDerivAt_coreDiscMap _) h1.hasMFDerivAt
  have h3 : coreDiscMap ∘ (fun r : ℝ => ((q.2 : ℂ).arg, Real.exp r • (q.1 : ℂ))) =
      fun r => greatCircleComplement.torusEnd () (q, r) :=
    funext fun r => (torusEnd_eq_coreDiscMap q r).symm
  rw [h3] at h2
  refine (congrArg (fun L => L (1 : ℝ)) h2.mfderiv).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap
    ((q.2 : ℂ).arg, Real.exp t • (q.1 : ℂ))) (Prod.ext rfl (one_smul ℝ _))

/-- The open solid torus has a vector field without zeros that runs straight out of the end from the
height `-1` on. -/
theorem exists_field_greatCircleComplement :
    ∃ v : ∀ x : greatCircleComplement.carrier, TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) greatCircleComplement.carrier)) ∧
      (∀ x, v x ≠ 0) ∧ ∀ p : (Circle × Circle) × ℝ, -1 ≤ p.2 →
        v (greatCircleComplement.torusEnd () p) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => greatCircleComplement.torusEnd () (p.1, t)) p.2
            (1 : ℝ) := by
  choose g hg using coreDiscMap_surjective
  have hv (y) : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap (g (coreDiscMap y))
      (solidTorusField (g (coreDiscMap y))) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap y (solidTorusField y) :=
    mfderiv_coreDiscMap_eq (hg _)
  have hend (p : (Circle × Circle) × ℝ) (hp : -1 ≤ p.2) :
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap (g (greatCircleComplement.torusEnd () p))
        (solidTorusField (g (greatCircleComplement.torusEnd () p))) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => greatCircleComplement.torusEnd () (p.1, t)) p.2
            (1 : ℝ) := by
    obtain ⟨q, t⟩ := p
    refine Eq.trans ?_ (mfderiv_torusEnd_line q t).symm
    rw [torusEnd_eq_coreDiscMap, hv]
    refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap
      ((q.2 : ℂ).arg, Real.exp t • (q.1 : ℂ)))
        (Prod.ext (Real.smoothTransition.zero_of_nonpos ?_) rfl)
    have h4 : Complex.normSq (Real.exp t • (q.1 : ℂ)) = Real.exp (t + t) := by
      rw [Complex.real_smul, Complex.normSq_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal,
        Real.exp_add]
    rw [h4, ← Real.exp_add, sub_nonpos, Real.one_le_exp_iff]
    simp only at hp
    linarith
  refine ⟨fun x => (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coreDiscMap (g x) (solidTorusField (g x)) :
    EuclideanSpace ℝ (Fin 3)), fun x => ?_, fun x => ?_, hend⟩
  · obtain ⟨y, rfl⟩ := coreDiscMap_surjective x
    refine contMDiffAt_of_push isLocalDiffeomorph_coreDiscMap
      (contMDiff_vectorSpace_iff_contDiff.2 ?_) (Eventually.of_forall hv)
    refine ContDiff.prodMk (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul ?_))) contDiff_snd
    simp only [Complex.normSq_eq_norm_sq]
    exact (contDiff_norm_sq ℝ).comp contDiff_snd
  · intro h0
    have h1 : solidTorusField (g x) = 0 := ((isLocalDiffeomorph_coreDiscMap
      (g x)).mfderivToContinuousLinearEquiv (by simp)).injective (h0.trans (map_zero _).symm)
    have h2 : (g x).2 = 0 := congrArg Prod.snd h1
    have h3 : Real.smoothTransition (1 - Real.exp 2 * Complex.normSq (g x).2) = 0 :=
      congrArg Prod.fst h1
    simp [h2] at h3

end Published3
