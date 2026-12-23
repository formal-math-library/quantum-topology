/-
The round annulus of radii from one half to one, its copies, and the sweep of a closed curve.
-/
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The round annulus

The closed annulus `1/2 ≤ ‖z‖ ≤ 1` of the complex plane with the smooth structure cut out of the
plane, and finitely many copies of it with the orientation of the plane.  A closed curve `c` of
period `2π` sweeps out the map `z ↦ ‖z‖ • c (arg z)`; its differential is written in the two
vectors `c` and `deriv c`.

## Main definitions and results

* `FoamCat.RoundAnnulus.Pt`: the annulus, with `mem_boundary_iff`.
* `FoamCat.RoundAnnulus.plane`, `FoamCat.RoundAnnulus.orientation`: the copies over the plane,
  with `exists_basis`.
* `FoamCat.RoundAnnulus.sweep c`: the map swept out by a curve, with `fderiv_sweep`.
-/

open Set Function Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FoamCat.RoundAnnulus

/-- The points of the plane of absolute value from one half to one. -/
def band : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- The round annulus. -/
abbrev Pt : Type := band

/-- The round annulus is compact. -/
theorem isCompact_band : IsCompact band := by
  have h : IsClosed band :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
      continuous_const)
  exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset h fun z hz =>
    mem_closedBall_zero_iff.2 hz.2

instance compactSpace : CompactSpace Pt := isCompact_iff_compactSpace.1 isCompact_band

/-- A point of the annulus is not zero. -/
theorem val_ne_zero (x : Pt) : (x : ℂ) ≠ 0 := fun h => by
  have h' : (1 / 2 : ℝ) ≤ ‖(x : ℂ)‖ := x.2.1
  rw [h, norm_zero] at h'
  norm_num at h'

/-- The annulus has domain charts, with positive boundary coordinate off its two circles. -/
theorem exists_chart (x : Pt) : ∃ c : DomainChart (𝓡∂ 2) band,
    (x : ℂ) ∈ c.source ∧ (0 < c.coord x 0 ↔ ‖(x : ℂ)‖ ≠ 1 / 2 ∧ ‖(x : ℂ)‖ ≠ 1) := by
  have hK : ∀ y : ℂ, y ∈ band ↔
      (0 : Fin 0 → ℝ) = 0 ∧ 0 ≤ (1 - ‖y‖ ^ 2) * (‖y‖ ^ 2 - 1 / 4) := fun y => by
    refine Iff.trans ?_ (and_iff_right rfl).symm
    constructor
    · rintro ⟨h, h'⟩
      exact mul_nonneg (by nlinarith) (by nlinarith)
    · intro h
      constructor <;> by_contra h' <;> rw [not_le] at h'
      · nlinarith [norm_nonneg y, mul_pos (show (0 : ℝ) < 1 - ‖y‖ ^ 2 by nlinarith [norm_nonneg y])
          (show (0 : ℝ) < 1 / 4 - ‖y‖ ^ 2 by nlinarith [norm_nonneg y])]
      · nlinarith [norm_nonneg y, mul_pos (show (0 : ℝ) < ‖y‖ ^ 2 - 1 by nlinarith [norm_nonneg y])
          (show (0 : ℝ) < ‖y‖ ^ 2 - 1 / 4 by nlinarith [norm_nonneg y])]
  have hs₀ : ∀ y : ℂ, (0 : Fin 0 → ℝ) = 0 → (1 - ‖y‖ ^ 2) * (‖y‖ ^ 2 - 1 / 4) = 0 →
      Surjective (fderiv ℝ
        (fun z : ℂ => ((0 : Fin 0 → ℝ), (1 - ‖z‖ ^ 2) * (‖z‖ ^ 2 - 1 / 4))) y) := fun y _ hy => by
    set A : ℂ →L[ℝ] ℝ := 2 • innerSL ℝ y
    have hn : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) A y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hH : HasFDerivAt
        (fun z : ℂ => ((0 : Fin 0 → ℝ), (1 - ‖z‖ ^ 2) * (‖z‖ ^ 2 - 1 / 4)))
        ((0 : ℂ →L[ℝ] (Fin 0 → ℝ)).prod
          ((1 - ‖y‖ ^ 2) • A + (‖y‖ ^ 2 - 1 / 4) • (-A))) y :=
      (hasFDerivAt_const _ y).prodMk ((hn.const_sub 1).mul (hn.sub_const (1 / 4)))
    rw [hH.fderiv]
    intro w
    have hyy : (5 / 4 - 2 * ‖y‖ ^ 2) * (2 * ‖y‖ ^ 2) ≠ 0 := by
      rcases mul_eq_zero.1 hy with h | h
      · rw [show ‖y‖ ^ 2 = 1 by linarith]
        norm_num
      · rw [show ‖y‖ ^ 2 = 1 / 4 by linarith]
        norm_num
    refine ⟨(w.2 / ((5 / 4 - 2 * ‖y‖ ^ 2) * (2 * ‖y‖ ^ 2))) • y,
      Prod.ext (Subsingleton.elim _ _) ?_⟩
    simp only [ContinuousLinearMap.prod_apply, A, add_apply, smul_apply, neg_apply,
      innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination div_mul_cancel₀ w.2 hyy
  obtain ⟨c, hc, hcx⟩ := exists_domainChart_sublevel (m := 1) (K := band) (F := Fin 0 → ℝ)
    (Φ := fun _ => 0) (H := fun y : ℂ => (1 - ‖y‖ ^ 2) * (‖y‖ ^ 2 - 1 / 4)) contDiff_const
    (fun y _ => fun z => ⟨0, Subsingleton.elim _ _⟩)
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul ((contDiff_norm_sq ℝ).sub contDiff_const))
    hK hs₀ (by simp [Complex.finrank_real_complex]) x
  refine ⟨c, hc, hcx.trans ?_⟩
  have h : (1 / 2 : ℝ) ≤ ‖(x : ℂ)‖ := x.2.1
  have h' : ‖(x : ℂ)‖ ≤ 1 := x.2.2
  constructor
  · intro hH
    constructor <;> intro e <;> rw [e] at hH <;> norm_num at hH
  · rintro ⟨h0, h1⟩
    have h0' := lt_of_le_of_ne h (Ne.symm h0)
    have h1' := lt_of_le_of_ne h' h1
    exact mul_pos (by nlinarith) (by nlinarith)

/-- Some chart at every point. -/
theorem exists_source (x : Pt) : ∃ c : DomainChart (𝓡∂ 2) band, (x : ℂ) ∈ c.source :=
  ⟨_, (exists_chart x).choose_spec.1⟩

instance chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Pt :=
  DomainChart.chartedSpace exists_source

instance isManifold : IsManifold (𝓡∂ 2) ∞ Pt :=
  DomainChart.isManifold exists_source

/-- The boundary is made of the two circles. -/
theorem mem_boundary_iff (x : Pt) :
    x ∈ (𝓡∂ 2).boundary Pt ↔ ‖(x : ℂ)‖ = 1 / 2 ∨ ‖(x : ℂ)‖ = 1 := by
  obtain ⟨c, hc, hcx⟩ := exists_chart x
  refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).trans
    ((not_congr (DomainChart.isInteriorPoint_iff exists_source c x hc)).trans ?_)
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  show ¬ (0 < c.coord x 0) ↔ _
  rw [hcx]
  tauto

variable {ι : Type}

/-- The copies of the annulus, mapped to the plane. -/
def plane (q : Sheets ι Pt) : ℂ := (Sheets.proj q : Pt)

/-- A point of a copy has absolute value from one half to one. -/
theorem norm_plane_mem (q : Sheets ι Pt) : ‖plane q‖ ∈ Icc (1 / 2 : ℝ) 1 :=
  (Sheets.proj q).2

/-- The map to the plane does not vanish. -/
theorem plane_ne_zero (q : Sheets ι Pt) : plane q ≠ 0 := val_ne_zero _

/-- The map to the plane is smooth. -/
theorem contMDiff_plane : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (plane : Sheets ι Pt → ℂ) :=
  (DomainChart.contMDiff_val exists_source).comp Sheets.isLocalDiffeomorph_proj.contMDiff

/-- The map to the plane has bijective differential. -/
theorem bijective_mfderiv_plane (q : Sheets ι Pt) :
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) plane q) := by
  have hi := DomainChart.injective_mfderiv_val exists_source (Sheets.proj q)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pt → ℂ) (Sheets.proj q)
  have hD : Bijective D :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hi⟩
  have hp := ((Sheets.isLocalDiffeomorph_proj (ι := ι) (N := Pt) (I := 𝓡∂ 2)
    (n := ∞)).mfderivToContinuousLinearEquiv (by simp) q).bijective
  have h := mfderiv_comp q
    ((DomainChart.contMDiff_val exists_source (Sheets.proj q)).mdifferentiableAt (by simp))
    ((Sheets.isLocalDiffeomorph_proj (I := 𝓡∂ 2) (n := ∞)).contMDiff.mdifferentiableAt
      (by simp) (x := q))
  rw [show (plane : Sheets ι Pt → ℂ) = (Subtype.val : Pt → ℂ) ∘ Sheets.proj from rfl, h]
  exact hD.comp hp

/-- A boundary point of the copies lies over one of the two circles. -/
theorem mem_boundary_sheets_iff (q : Sheets ι Pt) :
    q ∈ (𝓡∂ 2).boundary (Sheets ι Pt) ↔ ‖plane q‖ = 1 / 2 ∨ ‖plane q‖ = 1 := by
  rw [← (Sheets.isLocalDiffeomorph_proj (ι := ι) (N := Pt) (I := 𝓡∂ 2)
    (n := ∞)).preimage_boundary (by simp)]
  exact mem_boundary_iff _

/-- The copies with the orientation of the plane. -/
def orientation : Manifold.Orientation (𝓡∂ 2) (Sheets ι Pt) :=
  PlanarDomain.planeOrientation.comap plane (contMDiff_plane.of_le (by simp))
    bijective_mfderiv_plane

/-- Two vectors of positive determinant at a point are the images of a positive basis. -/
theorem exists_basis (q : Sheets ι Pt) {u v : ℂ} (hd : 0 < u.re * v.im - u.im * v.re) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) q),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) q)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (orientation.toFun q) ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) plane q (b 0) = u ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) plane q (b 1) = v := by
  obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap PlanarDomain.planeOrientation
    (plane : Sheets ι Pt → ℂ) (contMDiff_plane.of_le (by simp)) bijective_mfderiv_plane q
  let D : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ := A
  have hdet : Complex.basisOneI.det ![u, v] = u.re * v.im - u.im * v.re := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
    ring
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det _).2
    (isUnit_iff_ne_zero.2 (hdet.trans_gt hd).ne')
  let e : Basis (Fin 2) ℝ ℂ := Basis.mk hli hsp.ge
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := e.map D.symm
  have hbi : ∀ i, D (b i) = ![u, v] i := fun i => by simp [b, e]
  refine ⟨b, ?_, (hA _).symm.trans (hbi 0), (hA _).symm.trans (hbi 1)⟩
  have hb : e.orientation = Complex.orientation := by
    rw [Complex.orientation, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact hdet.trans_gt hd
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) D
      (b.reindex σ.symm).orientation =
      _root_.Orientation.reindex ℝ ℂ σ.symm e.orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [b]
  have h2 : orientation.toFun q = (b.reindex σ.symm).orientation := by
    refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) D).injective ?_
    rw [key, hb]
    refine (_root_.Orientation.reindex ℝ ℂ
      (finCongr (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm).symm)
      ).injective ?_
    exact hA'
  rw [h2, Basis.orientation_reindex, ← _root_.Orientation.reindex_symm]
  exact (Equiv.apply_symm_apply _ _).symm

/-- A point of every radius and angle. -/
theorem exists_plane_eq (i : ι) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (t : ℝ) :
    ∃ q : Sheets ι Pt, Sheets.index q = i ∧ ‖plane q‖ = ρ ∧
      Circle.exp (Complex.arg (plane q)) = Circle.exp t := by
  have h0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ.1
  have hn : ‖(ρ : ℂ) * Circle.exp t‖ = ρ := by simp [h0.le]
  refine ⟨Sheets.mk i ⟨ρ * Circle.exp t, by rwa [band, mem_ofPred_eq, hn]⟩, rfl, hn, ?_⟩
  change Circle.exp (Complex.arg ((ρ : ℂ) * Circle.exp t)) = _
  rw [Complex.arg_real_mul _ h0, Circle.exp_arg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ → E}

/-- The map swept out by a curve: the point of absolute value `r` and angle `t` goes to
`r • c t`. -/
def sweep (c : ℝ → E) (z : ℂ) : E := ‖z‖ • c (Complex.arg z)

/-- Near a point other than zero the sweep is a function of the logarithm. -/
theorem sweep_eq_log (hper : Periodic c (2 * Real.pi)) {z : ℂ} (hz : z ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    sweep c w = (‖z‖ * Real.exp (Complex.log (w / z)).re) •
      c ((Complex.log (w / z)).im + Complex.arg z) := by
  have hwz : w / z ≠ 0 := div_ne_zero hw hz
  rw [sweep, Complex.log_re, Complex.log_im, Real.exp_log (norm_pos_iff.2 hwz), norm_div,
    mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  refine congrArg _ (Manifold.eq_of_circleExp_eq hper ?_)
  refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)) ?_)
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]
  have h1 := Complex.norm_mul_exp_arg_mul_I (w / z)
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  have h3 : (‖w‖ : ℂ) = (‖w / z‖ : ℂ) * (‖z‖ : ℂ) := by
    rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ hz]
  have h4 : w / z * z = w := div_mul_cancel₀ w hz
  rw [h3]
  linear_combination h4.symm + z * (-h1) - (‖w / z‖ : ℂ) *
    Complex.exp ((w / z).arg * Complex.I) * h2

/-- The sweep of a smooth curve is smooth away from zero. -/
theorem contDiffAt_sweep (hper : Periodic c (2 * Real.pi)) {n : WithTop ℕ∞}
    (hc : ContDiff ℝ n c) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ n (sweep c) z := by
  have hL : ContDiffAt ℝ n (fun w : ℂ => Complex.log (w / z)) z := by
    have h : ContDiffAt ℂ n Complex.log (z / z) :=
      Complex.contDiffAt_log (by rw [div_self hz]; exact Complex.one_mem_slitPlane)
    exact ContDiffAt.comp (f := fun w : ℂ => w / z) z (h.restrict_scalars ℝ)
      (contDiffAt_id.div_const z)
  have hr : ContDiffAt ℝ n (fun w : ℂ => ‖z‖ * Real.exp (Complex.log (w / z)).re) z :=
    contDiffAt_const.mul ((Real.contDiff_exp.contDiffAt).comp z
      (Complex.reCLM.contDiff.contDiffAt.comp z hL))
  have hi : ContDiffAt ℝ n (fun w : ℂ => (Complex.log (w / z)).im + Complex.arg z) z :=
    (Complex.imCLM.contDiff.contDiffAt.comp z hL).add contDiffAt_const
  refine (hr.smul (hc.contDiffAt.comp z hi)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw using sweep_eq_log hper hz hw

/-- The differential of the sweep: a vector `v` at `z` goes to `‖z‖` times the combination of
`c` and `deriv c` at the angle with the real and imaginary part of `v / z`. -/
theorem fderiv_sweep (hper : Periodic c (2 * Real.pi)) (hc : Differentiable ℝ c) {z : ℂ}
    (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (sweep c) z v = (‖z‖ * (v / z).re) • c (Complex.arg z) +
      (‖z‖ * (v / z).im) • deriv c (Complex.arg z) := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (w / z)) z⁻¹ z := by
    have h := ((hasDerivAt_id z).div_const z).clog
      (by rw [id, div_self hz]; exact Complex.one_mem_slitPlane)
    simpa [div_self hz] using h
  set D : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ
  have hL : HasFDerivAt (fun w : ℂ => Complex.log (w / z)) D z :=
    h1.hasFDerivAt.restrictScalars ℝ
  have e0 : Complex.log (z / z) = 0 := by rw [div_self hz, Complex.log_one]
  have hre := (Complex.reCLM.hasFDerivAt.comp z hL).exp.const_mul ‖z‖
  have him := (hc _).hasDerivAt.hasFDerivAt.comp z
    ((Complex.imCLM.hasFDerivAt.comp z hL).add_const (Complex.arg z))
  have h := (hre.smul him).congr_of_eventuallyEq
    (f₁ := sweep c) (by filter_upwards [isOpen_ne.mem_nhds hz] with w hw using sweep_eq_log hper hz hw)
  rw [h.fderiv]
  simp only [Function.comp_apply, e0, Complex.reCLM_apply, Complex.imCLM_apply, Complex.zero_re,
    Complex.zero_im, Real.exp_zero, zero_add]
  simp [D, smul_smul, ← div_eq_mul_inv, add_comm]

end FoamCat.RoundAnnulus

end
