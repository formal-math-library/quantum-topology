/-
Maps of the solid torus that preserve orientation.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Model
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Positive frames of the solid torus

At every point of the solid torus the imaginary and the real direction of the disc, followed by the
direction of the circle, form a positive frame.  So the sign of a map that is given by a formula in
the two complex coordinates is that of a determinant.

## Main results

* `BorderedFloer.SolidModel.exists_coords`: the frame, as coordinates of tangent vectors.
* `BorderedFloer.SolidModel.preservesAt_of_coe`: maps of the solid torus that preserve orientation.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Module

noncomputable section

namespace BorderedFloer.SolidModel

/-- The coordinates of tangent vectors in the frame of the imaginary and the real direction of the
disc and the direction of the circle; the frame is positive. -/
theorem exists_coords (y : SolidModel) :
    ∃ e : TangentSpace (𝓡∂ 3) y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, e v = tangentCoords (coe y).2 (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y v)) ∧
      orientation.toFun y = (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map e.symm).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
  obtain ⟨hre, hdet⟩ := fderiv_param_spec y
  have h1 := (hasMFDerivAt_coe y).1
  let T : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := tangentCoords (coe y).2
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [tangentCoords, triple, add_mul]
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp [tangentCoords, triple]
        ring }
  let S : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) y) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L : TangentSpace (𝓡∂ 3) y →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    T ∘ₗ (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y).toLinearMap
  have hL : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => L (S i)) ≠ 0 := by
    convert hdet using 3 with i
    change tangentCoords (coe y).2 (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y (S i)) = _
    have hS : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i = EuclideanSpace.single i 1 := by simp
    rw [h1.mfderiv]
    exact congrArg (fun v => tangentCoords (coe y).2
      (fderiv ℝ (param (centre y)) (coord (centre y) (coe y)) v)) hS
  let e := Manifold.linearEquivOfDetNeZero S (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L hL
  have he : ∀ v, e v = L v := Manifold.linearEquivOfDetNeZero_apply S _ L hL
  refine ⟨e, fun v => he v, ((orientation_eq_iff y _).2 ?_).symm⟩
  have : (fun i : Fin 3 => tangentCoords (coe y).2 (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y
      ((((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map e.symm).reindex
        (finCongr finrank_euclideanSpace_fin.symm))
          (i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)))) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    refine (he _).symm.trans ?_
    rw [show i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm =
      finCongr finrank_euclideanSpace_fin.symm i from rfl, Basis.reindex_apply,
      Equiv.symm_apply_apply, Basis.map_apply, e.apply_symm_apply]
  rw [this, Basis.det_self]
  exact one_pos

/-- The vectors of the frame in the two complex coordinates. -/
theorem exists_frame (y : SolidModel) : ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) y),
    orientation.toFun y =
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation ∧
    (fun i => (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y (b i) : ℂ × ℂ)) =
      ![(I, 0), (1, 0), (0, I * (coe y).2)] := by
  obtain ⟨e, he, ho⟩ := exists_coords y
  refine ⟨_, ho, funext fun i => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ × ℂ, q = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y
    (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map e.symm) i) := ⟨_, rfl⟩
  have hre : (q.2 * conj (coe y).2).re = 0 := by
    rw [hq, (hasMFDerivAt_coe y).1.mfderiv]
    exact (fderiv_param_spec y).1 _
  have hc : tangentCoords (coe y).2 q = EuclideanSpace.single i 1 := by
    rw [hq, ← he, Basis.map_apply, e.apply_symm_apply]
    simp
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
  simp only [tangentCoords, triple_zero, triple_one, triple_two] at h0 h1 h2
  have hsnd : q.2 = (((q.2 * conj (coe y).2).im : ℝ) : ℂ) * I * (coe y).2 := by
    have : q.2 * conj (coe y).2 = (((q.2 * conj (coe y).2).im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hre]
    rw [← this, mul_assoc, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_snd]
    simp
  refine hq.symm.trans ?_
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · rw [h1]
    fin_cases i <;> simp
  · rw [h0]
    fin_cases i <;> simp
  · rw [hsnd, h2]
    fin_cases i <;> simp

/-- A map of the solid torus given near a point by a smooth map `F` of the two complex coordinates
is smooth there, and its differential is that of `F`. -/
theorem mfderiv_of_coe {f : SolidModel → SolidModel} {F : ℂ × ℂ → ℂ × ℂ} {y : SolidModel}
    (hF : ContDiffAt ℝ ∞ F (coe y)) (hf : (fun z => coe (f z)) =ᶠ[𝓝 y] fun z => F (coe z)) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ f y ∧ ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe (f y)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) f y v) = fderiv ℝ F (coe y) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe y v) := by
  have hc := (hasMFDerivAt_coe y).2
  have hs : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ f y :=
    contMDiffAt_of_coe ((hF.contMDiffAt.comp y hc).congr_of_eventuallyEq hf)
  refine ⟨hs, fun v => ?_⟩
  have h1 := mfderiv_comp y ((hasMFDerivAt_coe (f y)).1.mdifferentiableAt)
    (hs.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp y (hF.contMDiffAt.mdifferentiableAt (by simp))
    (hasMFDerivAt_coe y).1.mdifferentiableAt
  have h3 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) (coe ∘ f) y = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) (F ∘ coe) y :=
    hf.mfderiv_eq
  rw [h1, h2] at h3
  have h4 := DFunLike.congr_fun h3 v
  rw [mfderiv_eq_fderiv] at h4
  exact h4

/-- It preserves orientation there when the determinant of the coordinates of the images of the
frame is positive. -/
theorem preservesAt_of_coe {f : SolidModel → SolidModel} {F : ℂ × ℂ → ℂ × ℂ} {y : SolidModel}
    (hF : ContDiffAt ℝ ∞ F (coe y)) (hf : (fun z => coe (f z)) =ᶠ[𝓝 y] fun z => F (coe z))
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      tangentCoords (coe (f y)).2 (fderiv ℝ F (coe y)
        ((![(I, 0), (1, 0), (0, I * (coe y).2)] : Fin 3 → ℂ × ℂ) i))) :
    orientation.PreservesAt orientation f y := by
  obtain ⟨b, hb, hbv⟩ := exists_frame y
  obtain ⟨e, he, ho⟩ := exists_coords (f y)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin b _ hb ho ?_
  rw [Basis.det_map]
  convert hdet using 3 with i
  rw [← congrFun hbv i, ← (mfderiv_of_coe hF hf).2]
  exact he _

end BorderedFloer.SolidModel
