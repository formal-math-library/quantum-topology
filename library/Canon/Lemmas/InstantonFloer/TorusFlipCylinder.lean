/-
The cylinder over the flat three-torus with a flipped outgoing end.
-/
import Canon.Lemmas.InstantonFloer.CobordismIso
import Canon.Lemmas.InstantonFloer.TorusCylinder
import Canon.Lemmas.InstantonFloer.TorusFlip
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# The cylinder over the flat three-torus with a flipped outgoing end

* `InstantonFloer.TorusAxis.flipCylinder`: the cylinder `[0, 1] × ℝ³ / ℤ³` as an oriented
  cobordism from the flat three-torus to itself whose outgoing end is identified with the torus
  through the flip `(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)`, which preserves the orientation.
* `InstantonFloer.TorusAxis.not_nonempty_iso_cylinder_flipCylinder`: it is not isomorphic to the
  cylinder with the standard ends.
* `InstantonFloer.TorusAxis.not_isCylinder_flipCylinder`: it is not a cylinder cobordism.

The flip is the diffeomorphism of the torus with the integer matrix `diag(-1, -1, 1)` of
determinant one (`InstantonFloer.TorusAxis.matrixDiffeo_flipMatrix`), so it is smooth
(`InstantonFloer.TorusAxis.contMDiff_flip`) and its differential in the coordinates of the torus
is that matrix (`InstantonFloer.TorusAxis.mfderiv_flip`); the boundary determinant of the flipped
end is that of the standard end (`InstantonFloer.TorusAxis.boundaryOrientationDet_slice_flip`).
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open InstantonFloer.OrientedCylinder
open Manifold.FlatTorus (matrixDiffeo matrixMap latticeMap latticeMap_apply mfderiv_matrixDiffeo)

/-- The integer matrix `diag(-1, -1, 1)` of the flip, of determinant one. -/
def flipMatrix : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨Matrix.diagonal ![-1, -1, 1], by simp [Matrix.det_diagonal, Fin.prod_univ_three]⟩

/-- The flip is the diffeomorphism of the torus with the matrix `diag(-1, -1, 1)`. -/
theorem matrixDiffeo_flipMatrix (q : FlatTorus 3) : matrixDiffeo flipMatrix q = flip q := by
  change matrixMap flipMatrix.1 q = flip q
  funext i
  fin_cases i <;> simp [matrixMap, flip, flipMatrix, Fin.sum_univ_three, Matrix.diagonal]

/-- The flip of the flat three-torus is smooth. -/
theorem contMDiff_flip : ContMDiff (𝓡 3) (𝓡 3) ∞ flip := by
  rw [← funext matrixDiffeo_flipMatrix]
  exact (matrixDiffeo flipMatrix).contMDiff

/-- In the coordinates of the torus, the differential of the flip is the linear map with the
matrix `diag(-1, -1, 1)`. -/
theorem mfderiv_flip (q : FlatTorus 3) :
    mfderiv (𝓡 3) (𝓡 3) flip q = latticeMap flipMatrix.1 := by
  rw [← funext matrixDiffeo_flipMatrix]
  exact mfderiv_matrixDiffeo flipMatrix q

/-- The linear map with the matrix `diag(-1, -1, 1)` keeps the third coordinate and negates the
first two. -/
theorem latticeMap_flipMatrix_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    latticeMap flipMatrix.1 v i = if i = 2 then v i else -v i := by
  rw [latticeMap_apply]
  fin_cases i <;> simp [flipMatrix, Matrix.diagonal]

/-- The flip of the flat three-torus, as a homeomorphism. -/
def flipHomeomorph : FlatTorus 3 ≃ₜ FlatTorus 3 where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  continuous_toFun := continuous_flip
  continuous_invFun := continuous_flip

/-- The identification of the two ends of the flipped cylinder with those of the cylinder: the
identity of the incoming torus and the flip of the outgoing one, a homeomorphism. -/
def flipEnds : FlatTorus 3 ⊕ FlatTorus 3 ≃ₜ FlatTorus 3 ⊕ FlatTorus 3 :=
  (Homeomorph.refl (FlatTorus 3)).sumCongr flipHomeomorph

/-- The identification of the ends is smooth. -/
theorem contMDiff_flipEnds : ContMDiff (𝓡 3) (𝓡 3) ∞ flipEnds :=
  ContMDiff.sumMap contMDiff_id contMDiff_flip

/-- The identification of the ends is differentiable. -/
theorem mdifferentiableAt_flipEnds (y : FlatTorus 3 ⊕ FlatTorus 3) :
    MDifferentiableAt (𝓡 3) (𝓡 3) flipEnds y :=
  (contMDiff_flipEnds y).mdifferentiableAt (by simp)

/-- The identification of the ends is an involution. -/
theorem flipEnds_flipEnds (y : FlatTorus 3 ⊕ FlatTorus 3) : flipEnds (flipEnds y) = y := by
  cases y with
  | inl y => rfl
  | inr y => exact congrArg Sum.inr (flip_flip y)

/-- The differential of the identification of the ends is injective. -/
theorem injective_mfderiv_flipEnds (y : FlatTorus 3 ⊕ FlatTorus 3) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) flipEnds y) := by
  have h := mfderiv_comp y (mdifferentiableAt_flipEnds (flipEnds y)) (mdifferentiableAt_flipEnds y)
  have h2 : (flipEnds : FlatTorus 3 ⊕ FlatTorus 3 → FlatTorus 3 ⊕ FlatTorus 3) ∘ flipEnds = id :=
    funext flipEnds_flipEnds
  rw [h2, mfderiv_id] at h
  intro v w hvw
  have h3 : v = mfderiv (𝓡 3) (𝓡 3) flipEnds (flipEnds y) (mfderiv (𝓡 3) (𝓡 3) flipEnds y v) :=
    DFunLike.congr_fun h v
  have h4 : w = mfderiv (𝓡 3) (𝓡 3) flipEnds (flipEnds y) (mfderiv (𝓡 3) (𝓡 3) flipEnds y w) :=
    DFunLike.congr_fun h w
  exact h3.trans ((congrArg _ hvw).trans h4.symm)

/-- The differential of the incoming end of the flipped cylinder is that of the cylinder. -/
theorem mfderiv_incl_flipEnds_inl (y : FlatTorus 3) :
    mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (cylinder.incl ∘ flipEnds) (Sum.inl y) =
      (modelEquiv 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))) := by
  rw [← Manifold.mfderiv_comp_inl]
  have h : (cylinder.incl ∘ flipEnds) ∘ Sum.inl = cylinder.incl ∘ Sum.inl := rfl
  rw [h, Manifold.mfderiv_comp_inl]
  exact mfderiv_cylinder_incl_inl closedManifold y

/-- The differential of the outgoing end of the flipped cylinder is
`v ↦ (0, -v 0, -v 1, v 2)`: the differential of the flip followed by that of the outgoing end
of the cylinder. -/
theorem mfderiv_incl_flipEnds_inr (y : FlatTorus 3) :
    mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (cylinder.incl ∘ flipEnds) (Sum.inr y) =
      ((modelEquiv 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))).comp
          (latticeMap flipMatrix.1) := by
  have hd : ∀ z, MDifferentiableAt (𝓡 3) (𝓡∂ (3 + 1)) cylinder.incl z := fun z =>
    (cylinder.contMDiff z).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) flip y := (contMDiff_flip y).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt (𝓡 3) (𝓡∂ (3 + 1)) (cylinder.incl ∘ Sum.inr) (flip y) :=
    (hd _).comp (flip y) hasMFDerivAt_inr.mdifferentiableAt
  rw [← Manifold.mfderiv_comp_inr]
  have h : (cylinder.incl ∘ flipEnds) ∘ Sum.inr = (cylinder.incl ∘ Sum.inr) ∘ flip := rfl
  rw [h, mfderiv_comp y hr hf, Manifold.mfderiv_comp_inr, mfderiv_flip]
  exact congrArg (fun T => T.comp (latticeMap flipMatrix.1))
    (mfderiv_cylinder_incl_inr closedManifold (flip y))

/-- The boundary determinant of `v ↦ (0, -v 0, -v 1, v 2)` is `-1`, that of
`v ↦ (0, v 0, v 1, v 2)`: the flip preserves the orientation of the torus. -/
theorem boundaryOrientationDet_slice_flip :
    HQFT.boundaryOrientationDet (((modelEquiv 3).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))).comp
        (latticeMap flipMatrix.1)) = -1 := by
  unfold HQFT.boundaryOrientationDet
  have h : (Matrix.of fun i : Fin (3 + 1) => Fin.cons
      (-(EuclideanSpace.single (0 : Fin (3 + 1)) (1 : ℝ)) i : ℝ) fun k =>
        (((modelEquiv 3).toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))).comp
            (latticeMap flipMatrix.1)) (EuclideanSpace.single k 1) i) =
      Matrix.diagonal ![-1, -1, -1, 1] := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) i
    · simp
    · simp [Matrix.diagonal]
    · simpa [Matrix.diagonal, modelEquiv] using (Fin.succ_ne_zero k).symm
    · simp only [Matrix.of_apply, Fin.cons_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.inr_apply, modelEquiv_apply_succ,
        latticeMap_flipMatrix_apply]
      fin_cases k <;> fin_cases l <;> simp [Matrix.diagonal]
  rw [h, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

/-- The cylinder `[0, 1] × ℝ³ / ℤ³` with the incoming end `y ↦ (0, y)` and the outgoing end
`y ↦ (1, flip y)`, as an oriented cobordism from the flat three-torus to itself: the flip
preserves the orientation of the torus. -/
def flipCylinder : OrientedCobordism 3 orientation orientation :=
  { cylinder with
    incl := fun y => cylinder.incl (Sum.map id flip y)
    isClosedEmbedding := cylinder.isClosedEmbedding.comp flipEnds.isClosedEmbedding
    contMDiff := cylinder.contMDiff.comp contMDiff_flipEnds
    injective_mfderiv := fun y => by
      have h := mfderiv_comp y ((cylinder.contMDiff (flipEnds y)).mdifferentiableAt (by simp))
        (mdifferentiableAt_flipEnds y)
      change Function.Injective (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (cylinder.incl ∘ flipEnds) y)
      rw [h]
      exact (cylinder.injective_mfderiv (flipEnds y)).comp (injective_mfderiv_flipEnds y)
    range_incl := by
      change range (cylinder.incl ∘ flipEnds) = _
      rw [flipEnds.surjective.range_comp]
      exact cylinder.range_incl
    isOriented := by
      refine ⟨fun y => ?_, fun y => ?_⟩
      · have h := cylinder.isOriented.1 y
        have h2 : mfderiv (𝓡 3) (𝓡∂ (3 + 1)) cylinder.incl (Sum.inl y) =
            mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (cylinder.incl ∘ flipEnds) (Sum.inl y) :=
          (mfderiv_cylinder_incl_inl closedManifold y).trans (mfderiv_incl_flipEnds_inl y).symm
        rw [h2] at h
        exact h
      · have h2 : OrientedCylinder.sign orientation (cylinder.incl (Sum.inr (flip y))) = -1 := by
          rw [cylinder_incl_inr]
          exact sign_of_not_lt orientation (by simp)
        change 0 < (((OrientedCylinder.sign orientation (cylinder.incl (Sum.inr (flip y))) *
          orientation.sign y : ℤˣ) : ℤ) : ℝ) * HQFT.boundaryOrientationDet
            (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (cylinder.incl ∘ flipEnds) (Sum.inr y))
        rw [mfderiv_incl_flipEnds_inr, h2, boundaryOrientationDet_slice_flip, orientation_sign]
        simp }

/-- The incoming end of the flipped cylinder is the slice at the level `0`. -/
theorem flipCylinder_incl_inl (y : FlatTorus 3) :
    flipCylinder.incl (Sum.inl y) = (ofProd (⊥, y) : Space 3 (FlatTorus 3)) :=
  cylinder_incl_inl y

/-- The outgoing end of the flipped cylinder is the slice at the level `1`, through the flip. -/
theorem flipCylinder_incl_inr (y : FlatTorus 3) :
    flipCylinder.incl (Sum.inr y) = (ofProd (⊤, flip y) : Space 3 (FlatTorus 3)) :=
  cylinder_incl_inr (flip y)

/-- The torus coordinate of a point of the cylinder depends continuously on the point. -/
theorem continuous_toProd_snd :
    Continuous fun p : Space 3 (FlatTorus 3) => (toProd p).2 :=
  continuous_snd.comp (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).symm.continuous

/-- The point `(t, q)` of the cylinder depends continuously on `(q, t)`. -/
theorem continuous_ofProd_swap :
    Continuous fun z : FlatTorus 3 × Icc (0 : ℝ) 1 => (ofProd (z.2, z.1) : Space 3 (FlatTorus 3)) :=
  (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).continuous.comp
    (continuous_snd.prodMk continuous_fst)

/-- **The flipped cylinder is not the cylinder.**  No isomorphism of oriented cobordisms carries
the cylinder over the flat three-torus with its standard ends to the cylinder with the flipped
outgoing end: the torus coordinate of such a diffeomorphism would be a homotopy from the identity
to the flip. -/
theorem not_nonempty_iso_cylinder_flipCylinder : ¬ Nonempty (cylinder.Iso flipCylinder) := by
  rintro ⟨ψ⟩
  refine not_exists_homotopy_flip ⟨fun z => (toProd (m := 3) (P := Icc (0 : ℝ) 1 × FlatTorus 3)
      (ψ.toDiffeomorph (ofProd (z.2, z.1) : Space 3 (FlatTorus 3)))).2,
    continuous_toProd_snd.comp (ψ.toDiffeomorph.continuous.comp continuous_ofProd_swap),
    fun q => ?_, fun q => ?_⟩
  · have h := ψ.comp_incl (Sum.inl q)
    rw [cylinder_incl_inl, flipCylinder_incl_inl] at h
    change (toProd (m := 3) (P := Icc (0 : ℝ) 1 × FlatTorus 3)
      (ψ.toDiffeomorph (ofProd (⊥, q) : Space 3 (FlatTorus 3)))).2 = q
    rw [h]
    rfl
  · have h := ψ.comp_incl (Sum.inr q)
    rw [cylinder_incl_inr, flipCylinder_incl_inr] at h
    change (toProd (m := 3) (P := Icc (0 : ℝ) 1 × FlatTorus 3)
      (ψ.toDiffeomorph (ofProd (⊤, q) : Space 3 (FlatTorus 3)))).2 = flip q
    rw [h]
    rfl

/-- **The flipped cylinder is not a cylinder cobordism**, for any diffeomorphism onto the product
manifold. -/
theorem not_isCylinder_flipCylinder
    (ψ : flipCylinder.W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ FlatTorus 3 × Icc (0 : ℝ) 1) :
    ¬ Cobordism.IsCylinder flipCylinder ψ := by
  intro hψ
  refine not_exists_homotopy_flip ⟨fun z => (ψ (ofProd (z.2, z.1) : Space 3 (FlatTorus 3))).1,
    continuous_fst.comp (ψ.continuous.comp continuous_ofProd_swap), fun q => ?_, fun q => ?_⟩
  · have h := (hψ.2 q).1
    rw [flipCylinder_incl_inl] at h
    change (ψ (ofProd (⊥, q) : Space 3 (FlatTorus 3))).1 = q
    rw [h]
  · have h := (hψ.2 (flip q)).2
    rw [flipCylinder_incl_inr, flip_flip] at h
    change (ψ (ofProd (⊤, q) : Space 3 (FlatTorus 3))).1 = flip q
    rw [h]

end InstantonFloer.TorusAxis
