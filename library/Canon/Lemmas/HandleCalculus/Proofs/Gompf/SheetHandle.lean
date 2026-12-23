/-
The handle of the sheet in the product of two planes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TorusCover
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TorusSheet

/-!
# The handle of a sheet

The sheet over a small value `y` has a handle.  Its tube is the tube about the torus, inverted.

## Main definitions

* `HandleCalculus.Gompf.sheetHandle`: the tube about the handle.

## Main results

* `HandleCalculus.Gompf.isLocalDiffeomorphAt_sheetHandle`: it is a positive local diffeomorphism
  near the two circles.
* `HandleCalculus.Gompf.eventually_sheet_sheetHandle`: the function of the sheet on the tube.
-/

open Set Function Filter Topology Complex Module
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

/-- The orientation of the model of a tube about a surface. -/
abbrev cellOrientation : Manifold.Orientation ((𝓡 2).prod (𝓡 2)) (CellModel 2 2) :=
  (Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2)

/-- The real coordinates of the product of two planes. -/
def planes : (ℂ × ℂ) ≃L[ℝ] CellModel 2 2 :=
  orthonormalBasisOneI.repr.toContinuousLinearEquiv.prodCongr
    orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The plane covers the torus. -/
def handleCover (p : CellModel 2 2) : HandleModel :=
  (torusCover p.1, p.2)

theorem isPositive_handleCover : IsPositive cellOrientation handleOrientation handleCover :=
  isPositive_torusCover.prodMap_id

/-- The tube about the handle of the sheet over `y`. -/
def sheetHandle (y : ℂ) (q : HandleModel) : ℂ × ℂ :=
  invert (torusChart (π + arg q.1.1 + (π + arg q.1.2) * I,
    y + orthonormalBasisOneI.repr.symm q.2))

/-- The handle in the coordinates of the plane. -/
theorem sheetHandle_handleCover (y : ℂ) (p : CellModel 2 2) :
    sheetHandle y (handleCover p) = invert (torusChart (planes.symm p + (π + π * I, y))) := by
  have harg : ∀ a : ℝ, ∃ m : ℤ, arg (Circle.exp a) = a + m * (2 * π) := fun a =>
    Circle.exp_eq_exp.1 (Circle.exp_arg _)
  obtain ⟨m, hm⟩ := harg (p.1 0)
  obtain ⟨n, hn⟩ := harg (p.1 1)
  refine congrArg invert (torusChart_eq_iff.2 ⟨add_comm _ _, m, n, ?_⟩)
  have h1 : (planes.symm p).1 = p.1 0 + p.1 1 * I := orthonormalBasisOneI_repr_symm_apply _
  rw [Prod.fst_add, h1]
  simp only [handleCover, torusCover, hm, hn]
  push_cast
  ring

private theorem isLocalDiffeomorphAt_comp_handleCover {y : ℂ} {p : CellModel 2 2}
    (h : torusChart (planes.symm p + (π + π * I, y)) ≠ 0) :
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (planes ∘ sheetHandle y) (handleCover p) ∧
      handleOrientation.PreservesAt cellOrientation (planes ∘ sheetHandle y) (handleCover p) := by
  set c : ℂ × ℂ := (π + π * I, y) with hc
  let g : CellModel 2 2 → CellModel 2 2 := fun p => planes (invert (torusChart (planes.symm p + c)))
  have hc' : Continuous fun q => torusChart (planes.symm q + c) :=
    contDiff_torusChart.continuous.comp (planes.symm.continuous.add continuous_const)
  have hg : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g q :=
    (hc'.continuousAt.eventually_ne h).mono fun q hq => planes.contDiff.contDiffAt.comp q
      (ContDiffAt.comp (g := invert) q (contDiffAt_invert hq)
        (contDiff_torusChart.contDiffAt.comp q
          (planes.symm.contDiff.contDiffAt.add contDiffAt_const)))
  -- the determinant is positive
  let A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (fderiv ℝ invert (torusChart (planes.symm p + c))).comp
    (fderiv ℝ torusChart (planes.symm p + c))
  let D : CellModel 2 2 →L[ℝ] CellModel 2 2 :=
    (planes : ℂ × ℂ →L[ℝ] CellModel 2 2).comp (A.comp (planes.symm : CellModel 2 2 →L[ℝ] ℂ × ℂ))
  have hA : HasFDerivAt (invert ∘ torusChart) A (planes.symm p + c) :=
    ((contDiffAt_invert h).differentiableAt (by simp)).hasFDerivAt.comp _
      (contDiff_torusChart.differentiable (by simp) _).hasFDerivAt
  have hB : HasFDerivAt (fun q => invert (torusChart (planes.symm q + c)))
      (A.comp (planes.symm : CellModel 2 2 →L[ℝ] ℂ × ℂ)) p :=
    HasFDerivAt.comp (g := invert ∘ torusChart) (f := fun q => planes.symm q + c) p hA
      (planes.symm.hasFDerivAt.add_const c)
  have hD : HasFDerivAt g D p := planes.hasFDerivAt.comp p hB
  have hdet : 0 < LinearMap.det (D : CellModel 2 2 →ₗ[ℝ] CellModel 2 2) := by
    have h1 : LinearMap.det (D : CellModel 2 2 →ₗ[ℝ] CellModel 2 2) =
        LinearMap.det (A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) :=
      LinearMap.det_conj (A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) planes.toLinearEquiv
    have h2 : LinearMap.det (A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = _ := LinearMap.det_comp _ _
    rw [h1, h2]
    exact mul_pos (det_fderiv_invert_pos h) (det_fderiv_torusChart_pos _)
  have hm : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) g p D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hD.hasMFDerivAt
  have hgm : ∀ᶠ q in 𝓝 p, ContMDiffAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ g q := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.mono fun q hq => hq.contMDiffAt
  have hpos : cellOrientation.PreservesAt cellOrientation g p :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl hm.mfderiv hdet
  have hloc : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ g p := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hgm ?_
    rw [hm.mfderiv]
    exact (D.toContinuousLinearEquivOfDetNeZero hdet.ne').bijective
  have hgc : ∀ q, (planes ∘ sheetHandle y) (handleCover q) = g q := fun q =>
    congrArg planes (sheetHandle_handleCover y q)
  have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isPositive_handleCover.1 p) hloc
    (.of_forall hgc)
  exact ⟨h1, (isPositive_handleCover.2 p).of_comp_right (hpos.congr_of_eventuallyEq
    (.of_forall fun q => (hgc q).symm)) (h1.mdifferentiableAt (by simp))
      ((isPositive_handleCover.1 p).mdifferentiableAt (by simp))⟩

/-- The torus is outside of the unit ball away from the lattice. -/
theorem one_lt_gauge_torusChart {p : ℂ × ℂ} (h : ∀ m n : ℤ, 1 < ‖p.1 + 2 * π * (m + n * I)‖) :
    1 < gauge (torusChart p) := by
  by_contra hle
  have h1 : ‖torusChart p‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).1 ((norm_sq_le_gauge _).trans (not_lt.1 hle))
  obtain ⟨-, m, n, h2⟩ := torusChart_eq_iff.1 (torusChart_eq h1)
  exact (h m n).not_ge (h2 ▸ (norm_fst_le _).trans h1)

private theorem one_lt_gauge_of_mem_wedge {p : Circle × Circle} (hp : p ∈ wedge) (w : ℂ) :
    1 < gauge (torusChart (π + arg p.1 + (π + arg p.2) * I, w)) := by
  have hπ : ∀ m : ℤ, 1 < |π + 2 * π * m| := fun m => by
    have h1 : 1 ≤ |1 + 2 * (m : ℝ)| := by
      exact_mod_cast Int.one_le_abs (z := 1 + 2 * m) (by omega)
    rw [show π + 2 * π * m = π * (1 + 2 * m) by ring, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  refine one_lt_gauge_torusChart fun m n => ?_
  rcases hp with hp | hp
  · refine (hπ m).trans_le (le_trans (le_of_eq ?_) (abs_re_le_norm _))
    simp [hp]
  · refine (hπ n).trans_le (le_trans (le_of_eq ?_) (abs_im_le_norm _))
    simp [hp]

/-- **The tube is injective.** -/
theorem injective_sheetHandle (y : ℂ) : Injective (sheetHandle y) := fun q r h => by
  obtain ⟨h1, m, n, h2⟩ := torusChart_eq_iff.1 ((Involutive.injective invert_invert) h)
  have hre := congrArg re h2
  have him := congrArg im h2
  have h3 : ∀ {z w : Circle} {k : ℤ}, arg z = arg w + k * (2 * π) → z = w := fun {z w k} hk => by
    rw [← Circle.exp_arg z, ← Circle.exp_arg w]
    exact Circle.exp_eq_exp.2 ⟨k, hk⟩
  refine Prod.ext (Prod.ext (h3 (k := m) ?_) (h3 (k := n) ?_))
    (orthonormalBasisOneI.repr.symm.injective (add_left_cancel h1))
  · simp at hre
    linarith
  · simp at him
    linarith

/-- **The tube about the handle** is a positive local diffeomorphism near the two circles. -/
theorem isLocalDiffeomorphAt_sheetHandle (y : ℂ) {p : Circle × Circle} (hp : p ∈ wedge)
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (planes ∘ sheetHandle y) (p, v) ∧
      handleOrientation.PreservesAt cellOrientation (planes ∘ sheetHandle y) (p, v) := by
  have h1 : handleCover (!₂[arg p.1, arg p.2], v) = (p, v) :=
    Prod.ext (Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)) rfl
  rw [← h1]
  refine isLocalDiffeomorphAt_comp_handleCover fun h0 => ?_
  have h2 := one_lt_gauge_of_mem_wedge hp (y + orthonormalBasisOneI.repr.symm v)
  have h3 : planes.symm (!₂[arg p.1, arg p.2], v) + (π + π * I, y) =
      (π + arg p.1 + (π + arg p.2) * I, y + orthonormalBasisOneI.repr.symm v) := by
    refine Prod.ext ?_ (add_comm _ _)
    refine (congrArg (· + (π + π * I : ℂ)) (orthonormalBasisOneI_repr_symm_apply _)).trans ?_
    simp
    ring
  rw [← h3, h0] at h2
  simp [gauge] at h2
  linarith

/-- **The function of the sheet on the tube** is the normal coordinate. -/
theorem eventually_sheet_sheetHandle (y : ℂ) {p : Circle × Circle} (hp : p ∈ wedge)
    (v : EuclideanSpace ℝ (Fin 2)) : ∀ᶠ q in 𝓝 ((p, v) : HandleModel),
      sheetHandle y q ∈ sheetDomain ∧
        sheet (sheetHandle y q) = y + orthonormalBasisOneI.repr.symm q.2 := by
  have h1 := one_lt_gauge_of_mem_wedge hp (y + orthonormalBasisOneI.repr.symm v)
  have hc : ContinuousAt (sheetHandle y) (p, v) := by
    have h2 := planes.symm.continuous.continuousAt.comp
      (isLocalDiffeomorphAt_sheetHandle y hp v).1.contMDiffAt.continuousAt
    exact h2.congr (.of_forall fun q => planes.symm_apply_apply _)
  have h0 : sheetHandle y (p, v) ≠ 0 := invert_ne_zero fun h0 => by
    rw [h0] at h1
    simp [gauge] at h1
    linarith
  have h2 : gauge (sheetHandle y (p, v)) < 1 := by
    rw [sheetHandle, gauge_invert]
    exact inv_lt_one_of_one_lt₀ h1
  filter_upwards [hc.eventually_ne h0,
    ((contDiffAt_gauge h0).continuousAt.comp hc).eventually_lt continuousAt_const h2] with q h3 h4
  refine ⟨⟨h3, _, (invert_invert _).symm⟩, ?_⟩
  rw [sheet, sheetScale_eq_one (show gauge (sheetHandle y q) ≤ 1 from le_of_lt h4), one_smul,
    sheetHandle, invert_invert, torusValue_torusChart]

end HandleCalculus.Gompf
