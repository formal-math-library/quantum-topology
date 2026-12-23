/-
The two normals of the spheres of the zero surgery on the great circle are not homologous.
-/
import Canon.Lemmas.EulerStructure.NormalSphere
import Canon.Lemmas.FloerTheory.UnknotSurgery

/-!
# The normal of the spheres of `S² × S¹`

Along the sphere over the point `1` of the circle factor the map `(s, w) ↦ (1 + Im w) s` is an
immersion that takes the rotation of the circle factor to the outward normal of the sphere.  So
the rotation and its negative are not homologous.

## Main results

* `FloerTheory.UnknotSurgery.not_homologous_rotation_neg`.
-/

open scoped Manifold ContDiff
open FloerAnalysis.UnknotTrace

noncomputable section

namespace FloerTheory.UnknotSurgery

/-- The embedding of `S² × S¹` in `ℝ³ × ℂ` is smooth. -/
theorem contMDiff_factorsVec :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) ∞ factorsVec := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  exact (((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp contMDiff_fst).comp
    factors.contMDiff).prodMk_space
      ((contMDiff_circleVal.comp contMDiff_snd).comp factors.contMDiff)

/-- The map `(a, b) ↦ (1 + Im b) a`. -/
def stretch (p : EuclideanSpace ℝ (Fin 3) × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + p.2.im) • p.1

theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  (contDiff_const.add (Complex.imCLM.contDiff.comp contDiff_snd)).smul contDiff_fst

theorem fderiv_stretch (p v : EuclideanSpace ℝ (Fin 3) × ℂ) :
    fderiv ℝ stretch p v = v.2.im • p.1 + (1 + p.2.im) • v.1 := by
  let L : EuclideanSpace ℝ (Fin 3) × ℂ →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ)
  have h := (((L.hasFDerivAt (x := p)).const_add 1).smul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).fderiv
  refine (DFunLike.congr_fun h v).trans ?_
  simp [L, add_comm]

/-- A function that is constant on `S² × S¹` has no derivative along it. -/
theorem apply_mfderiv_factorsVec {g : EuclideanSpace ℝ (Fin 3) × ℂ → ℝ} {y : N3}
    {L : EuclideanSpace ℝ (Fin 3) × ℂ →L[ℝ] ℝ} (hg : HasFDerivAt g L (factorsVec y)) {c : ℝ}
    (hc : ∀ y, g (factorsVec y) = c) (v : TangentSpace (𝓡 3) y) :
    L (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) factorsVec y v) = 0 := by
  have h := (hg.hasMFDerivAt.comp y (mdifferentiableAt_factorsVec y).hasMFDerivAt).mfderiv
  rw [show g ∘ factorsVec = fun _ => c from funext hc, mfderiv_const] at h
  exact (DFunLike.congr_fun h v).symm

/-- The map `(s, w) ↦ (1 + Im w) s` of `S² × S¹`. -/
def spread (y : N3) : EuclideanSpace ℝ (Fin 3) :=
  stretch (factorsVec y)

theorem mfderiv_spread {y : N3} (hy : (factors y).2 = 1) (v : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) spread y v =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) factorsVec y v).2.im • (factors y).1.1 +
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) factorsVec y v).1 := by
  have h := mfderiv_comp y
    (contDiff_stretch.differentiable (by simp) (factorsVec y)).mdifferentiableAt
    (mdifferentiableAt_factorsVec y)
  rw [mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h v).trans ((fderiv_stretch _ _).trans ?_)
  rw [show (factorsVec y).2 = ((factors y).2 : ℂ) from rfl, hy]
  simp only [Circle.coe_one, Complex.one_im, add_zero, one_smul]
  rfl

theorem injective_mfderiv_spread {y : N3} (hy : (factors y).2 = 1) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) spread y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set D : EuclideanSpace ℝ (Fin 3) × ℂ :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ) factorsVec y v with hD
  have h0 : D.2.im • ((factors y).1.1 : EuclideanSpace ℝ (Fin 3)) + D.1 = 0 :=
    (mfderiv_spread hy v).symm.trans hv
  have h1 : inner ℝ ((factors y).1.1 : EuclideanSpace ℝ (Fin 3)) D.1 = 0 := by
    have h : 2 • inner ℝ (factorsVec y).1 D.1 = 0 := apply_mfderiv_factorsVec (c := 1)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := factorsVec y)).norm_sq (fun z => by simp [factorsVec]) v
    simpa [factorsVec] using h
  have h2 : D.2.re = 0 := by
    have h : 2 • inner ℝ (factorsVec y).2 D.2 = 0 := apply_mfderiv_factorsVec (c := 1)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := factorsVec y)).norm_sq
      (fun z => by simp [factorsVec, Circle.norm_coe]) v
    simpa [factorsVec, hy] using h
  have h3 : D.2.im = 0 := by
    have h := congrArg (inner ℝ ((factors y).1.1 : EuclideanSpace ℝ (Fin 3))) h0
    simpa [inner_add_right, inner_smul_right, h1] using h
  have h4 : D = 0 := by
    refine Prod.ext ?_ (Complex.ext h2 h3)
    simpa [h3] using h0
  exact injective_mfderiv_factorsVec y (h4.trans (map_zero _).symm)

/-- The rotation goes to the outward normal of the sphere. -/
theorem mfderiv_spread_rotation {y : N3} (hy : (factors y).2 = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) spread y (rotation y) = (factors y).1.1 := by
  have hr : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => rotate (s, y)) 0 :=
    (contMDiff_rotate.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) 0
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) spread (rotate (0, y)) :=
    (contDiff_stretch.contMDiff.comp contMDiff_factorsVec).mdifferentiable (by simp) _
  have hc := mfderiv_comp (0 : ℝ) hf hr
  have he : spread ∘ (fun s : ℝ => rotate (s, y)) =
      fun s : ℝ => (1 + Real.sin s) • ((factors y).1.1 : EuclideanSpace ℝ (Fin 3)) :=
    funext fun s => by
      simp [spread, stretch, factorsVec, rotate, hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hd : HasDerivAt
      (fun s : ℝ => (1 + Real.sin s) • ((factors y).1.1 : EuclideanSpace ℝ (Fin 3)))
      ((factors y).1.1 : EuclideanSpace ℝ (Fin 3)) 0 := by
    simpa using ((Real.hasDerivAt_sin 0).const_add 1).smul_const
      ((factors y).1.1 : EuclideanSpace ℝ (Fin 3))
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (spread ∘ fun s : ℝ => rotate (s, y)) 0 =
      ContinuousLinearMap.toSpanSingleton ℝ ((factors y).1.1 : EuclideanSpace ℝ (Fin 3)) :=
    (mfderiv_congr he).trans (mfderiv_eq_fderiv.trans hd.hasFDerivAt.fderiv)
  have hz : ∀ z : N3, z = y →
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) spread z (rotation y)) =
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) spread y (rotation y)) := by
    intro z hz; subst hz; rfl
  exact (hz _ (rotate_zero y)).symm.trans
    ((DFunLike.congr_fun (hc.symm.trans h2) (1 : ℝ)).trans (one_smul ℝ _))

/-- The rotation of the circle factor of `S² × S¹` and its negative are not homologous. -/
theorem not_homologous_rotation_neg :
    ¬ SmoothEulerStructure.Homologous (𝓡 3) rotation fun y => -rotation y := by
  have hc : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      factors.symm (q, (1 : Circle)) := factors.symm.continuous.comp (by fun_prop)
  have hy : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (factors (factors.symm (q, (1 : Circle)))) = (q, 1) := fun q => factors.apply_symm_apply _
  refine SmoothEulerStructure.not_homologous_of_sphere (f := spread)
    (ι := fun q => factors.symm (q, (1 : Circle)))
    (x := factors.symm (⟨EuclideanSpace.single 0 1, by simp⟩, (Circle.exp Real.pi)))
    ((contDiff_stretch.contMDiff.comp contMDiff_factorsVec).of_le (by simp)) hc (fun q => ?_)
    (fun q => injective_mfderiv_spread (congrArg Prod.snd (hy q)))
    (fun q => (mfderiv_spread_rotation (congrArg Prod.snd (hy q))).trans
      (congrArg (fun z => (z.1 : EuclideanSpace ℝ (Fin 3))) (hy q)))
    fun q => (ContinuousLinearMap.map_neg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) spread
      (factors.symm (q, (1 : Circle)))) _).trans (congrArg Neg.neg
        ((mfderiv_spread_rotation (congrArg Prod.snd (hy q))).trans
          (congrArg (fun z => (z.1 : EuclideanSpace ℝ (Fin 3))) (hy q))))
  have := connectedSpace_N3
  refine ⟨(PreconnectedSpace.connectedComponent_eq_univ (X := N3) _).ge trivial, fun h => ?_⟩
  have h1 := congrArg (fun z : Circle => (z : ℂ).re)
    (congrArg Prod.snd (factors.symm.injective (Set.mem_singleton_iff.1 h)))
  norm_num [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1

end FloerTheory.UnknotSurgery
