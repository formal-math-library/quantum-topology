/-
A Hopf link in the 3-sphere with a solid torus which fills the complement of a component.
-/
import Canon.Lemmas.InstantonFloer.GreatDisk
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.OrientedTube
import Canon.Lemmas.FurtherProofs.SingularCube.StrandDisk
import Canon.Lemmas.FurtherProofs.SingularModel.RingTube
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ConeModel

/-!
# A Hopf link with a large solid torus

Two great circles of the 3-sphere, which are not orthogonal, form a Hopf link.  The first one is the
unknot.  The complement of the second one is a solid torus round the unknot, and the second one
bounds meridian disks of the unknot.  Each of them is a graph in the solid torus.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isRingTube_unknot`
-/

open scoped ContDiff Quaternion Topology
open Function Manifold Metric Set SingularInstanton SingularInstanton.ArcLink

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- Two complex coordinates of four-space. -/
private def pair : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 3, x 2⟩, ⟨x 0 - x 3, x 1⟩)
      invFun := fun p => !₂[p.2.re + p.1.re, p.2.im, p.1.im, p.1.re]
      map_add' := fun x y => Prod.ext rfl (Complex.ext (add_sub_add_comm _ _ _ _) rfl)
      map_smul' := fun r x => Prod.ext (Complex.ext (by simp) (by simp))
        (Complex.ext (by simp [mul_sub]) (by simp))
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }

private theorem pair_apply (x : EuclideanSpace ℝ (Fin 4)) :
    pair x = (⟨x 3, x 2⟩, ⟨x 0 - x 3, x 1⟩) := rfl

/-- The point of the sphere whose coordinates are `p`, up to a positive factor. -/
private def point (p : ℂ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  SphereCone.radial ⟨.single 0 1, by simp⟩ (pair.symm p)

private theorem point_pair (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : point (pair x) = x := by
  rw [point, pair.symm_apply_apply, SphereCone.radial_coe]

private theorem norm_symm_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < ‖pair.symm p‖ :=
  norm_pos_iff.2 ((map_ne_zero_iff _ pair.symm.injective).2 hp)

private theorem pair_point {p : ℂ × ℂ} (hp : p ≠ 0) : pair (point p) = ‖pair.symm p‖⁻¹ • p := by
  rw [eq_inv_smul_iff₀ (norm_symm_pos hp).ne', ← map_smul, point,
    SphereCone.norm_smul_radial _ (norm_pos_iff.1 (norm_symm_pos hp)), pair.apply_symm_apply]

private theorem pair_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : pair x ≠ 0 :=
  (map_ne_zero_iff _ pair.injective).2 (ne_zero_of_mem_unit_sphere x)

private theorem point_eq_iff {p : ℂ × ℂ} (hp : p ≠ 0)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    point p = x ↔ ∃ r : ℝ, 0 < r ∧ pair x = r • p := by
  constructor
  · rintro rfl
    exact ⟨_, inv_pos.2 (norm_symm_pos hp), pair_point hp⟩
  · rintro ⟨r, hr, h⟩
    rw [← inv_smul_eq_iff₀ hr.ne'] at h
    rw [← h, point, map_smul, pair.symm_apply_apply, SphereCone.radial_smul _ (inv_pos.2 hr)]

private theorem contMDiffAt_point {p : ℂ × ℂ} (hp : p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ point p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((SphereCone.contMDiffOn_radial _).contMDiffAt (isOpen_ne.mem_nhds
    (norm_pos_iff.1 (norm_symm_pos hp)))).comp p pair.symm.contDiff.contMDiff.contMDiffAt

/-- The vectors killed by the differential are those along the ray. -/
private theorem exists_eq_smul_of_mfderiv {p v : ℂ × ℂ} (hp : p ≠ 0)
    (h : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) point p v = 0) : ∃ r : ℝ, v = r • p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) point p :=
    (contMDiffAt_point hp).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => pair x) (point p) :=
    (pair.contDiff.contMDiff.comp (contMDiff_coe_sphere (m := 1))).mdifferentiableAt (by simp)
  have h3 := DFunLike.congr_fun (mfderiv_comp p h2 h1) v
  have h4 : fderiv ℝ (fun p => pair (point p)) p v = 0 := by
    rw [mfderiv_eq_fderiv] at h3
    refine h3.trans ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) _ (point p) (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) point p v) = 0
    rw [h]
    exact map_zero _
  have h5 : DifferentiableAt ℝ (fun q => ‖pair.symm q‖) p :=
    (contDiffAt_norm ℝ (norm_pos_iff.1 (norm_symm_pos hp))).differentiableAt (n := 1) (by simp)
      |>.comp p pair.symm.differentiableAt
  have h6 := (h5.hasFDerivAt.smul (h2.comp p h1).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := id) (by
      filter_upwards [isOpen_ne.mem_nhds hp] with q hq
      show q = ‖pair.symm q‖ • pair (point q)
      rw [pair_point hq, smul_inv_smul₀ (norm_symm_pos hq).ne'])
  have h7 := DFunLike.congr_fun ((hasFDerivAt_id p).unique h6) v
  refine ⟨fderiv ℝ (fun q => ‖pair.symm q‖) p v * ‖pair.symm p‖⁻¹, h7.trans ?_⟩
  rw [mul_smul, ← pair_point hp]
  exact add_eq_right.2 ((congrArg (‖pair.symm p‖ • ·) h4).trans (smul_zero _))

variable {h : ℂ → ℝ}

/-- The coordinates of a disk whose boundary is the circle where the second one vanishes. -/
private def leaf (h : ℂ → ℝ) (w : ℂ) : ℂ × ℂ :=
  (w, ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-h w * Complex.I))

private theorem leaf_ne_zero (h : ℂ → ℝ) (w : ℂ) : leaf h w ≠ 0 := fun e => by
  have h1 : w = 0 := congrArg Prod.fst e
  have h2 : (leaf h w).2 = 0 := congrArg Prod.snd e
  simp [leaf, h1] at h2

private theorem contDiff_leaf (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (leaf h) :=
  contDiff_id.prodMk ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
    (contDiff_norm_sq ℝ))).mul (((Complex.ofRealCLM.contDiff.comp hh).neg.mul contDiff_const).cexp))

/-- The disk is transverse to the rays. -/
private theorem eq_zero_of_fderiv_leaf (hh : ContDiff ℝ ∞ h) {w v : ℂ} {r : ℝ}
    (e : fderiv ℝ (leaf h) w v = r • leaf h w) : v = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have h2 : HasFDerivAt (leaf h) (fderiv ℝ (leaf h) w) w :=
    ((contDiff_leaf hh).differentiable (by simp) w).hasFDerivAt
  have h3 (u : ℂ) : (fderiv ℝ (leaf h) w u).1 = u :=
    DFunLike.congr_fun (h2.fst.unique (hasFDerivAt_id w)) u
  have h4 : v = r • w := (h3 v).symm.trans (congrArg Prod.fst e)
  by_contra hv
  have hr : r ≠ 0 := fun hr => hv (by rw [h4, hr, zero_smul])
  rw [h4, map_smul, (smul_right_injective _ hr).eq_iff] at e
  have h5 : HasDerivAt (fun s : ℝ => leaf h (s • w)) (leaf h w) 1 := by
    have h5 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • w) (l := leaf h) (1 : ℝ)
      (by rwa [one_smul]) h1
    rwa [e] at h5
  have h6 := (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • w) (l := h) (1 : ℝ)
    ((hh.differentiable (by simp) _).hasFDerivAt) h1)
  have h7 : HasDerivAt (fun s : ℝ => (leaf h (s • w)).2) _ 1 :=
    ((h1.norm_sq.const_sub 1).ofReal_comp).mul ((h6.ofReal_comp.neg.mul_const Complex.I).cexp)
  have h8 := h7.unique (hasFDerivAt_snd.comp_hasDerivAt (1 : ℝ) h5)
  generalize fderiv ℝ h ((1 : ℝ) • w) w = l at h8
  simp only [one_smul, real_inner_self_eq_norm_sq, comp_apply, Pi.neg_apply] at h8
  replace h8 : _ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-h w * Complex.I) := h8
  have h9 := Complex.exp_ne_zero (-h w * Complex.I)
  generalize Complex.exp (-h w * Complex.I) = E at h8 h9
  have h10 : E * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ) + ((1 - ‖w‖ ^ 2) * l : ℝ) * Complex.I) = 0 := by
    push_cast at h8 ⊢
    linear_combination -h8
  have h11 := congrArg Complex.re ((mul_eq_zero.1 h10).resolve_left h9)
  simp at h11
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] at h11
  nlinarith [sq_nonneg ‖w‖]

/-- A disk in the sphere. -/
private def disk (h : ℂ → ℝ) (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := point (leaf h w)

private theorem contMDiff_disk (hh : ContDiff ℝ ∞ h) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (disk h) :=
  fun w => (contMDiffAt_point (leaf_ne_zero h w)).comp w (contDiff_leaf hh).contMDiff.contMDiffAt

private theorem mfderiv_disk (hh : ContDiff ℝ ∞ h) (w v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (disk h) w v =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) point (leaf h w) (fderiv ℝ (leaf h) w v) := by
  refine (DFunLike.congr_fun (mfderiv_comp w ((contMDiffAt_point
    (leaf_ne_zero h w)).mdifferentiableAt (by simp))
      ((contDiff_leaf hh).differentiable (by simp) w).mdifferentiableAt) v).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

private theorem unknot_eq (j : Fin 1) (t : ℝ) :
    Knot.unknot.toSphere j t = point (0, Complex.exp (t * Complex.I)) := by
  rw [← point_pair (Knot.unknot.toSphere j t), coe_unknot_toSphere, greatCircle_zero, pair_apply]
  congr 2
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem exp_ne_zero (t : ℝ) : ((0, Complex.exp (t * Complex.I)) : ℂ × ℂ) ≠ 0 := fun h =>
  Complex.exp_ne_zero _ (congrArg Prod.snd h)

/-- The normal vector of a disk. -/
private def normal (h : ℂ → ℝ) : TangentSpace (𝓡 3) (Knot.unknot.toSphere 0 0) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (disk h) 0 (1 : ℂ)

/-- The disks are meridian disks of the unknot. -/
private def meridian (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0) :
    MeridianDisk Knot.unknot.toSphere 0 0 (normal h) where
  toFun := disk h
  contMDiff' := contMDiff_disk hh
  mfderiv_injective' w _ := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨r, hr⟩ := exists_eq_smul_of_mfderiv (leaf_ne_zero h w)
      ((mfderiv_disk hh w v).symm.trans hv)
    exact eq_zero_of_fderiv_leaf hh hr
  injOn' w hw w' hw' e := by
    obtain ⟨r, hr, e⟩ := (point_eq_iff (leaf_ne_zero h w)).1 e
    replace e : pair (point (leaf h w')) = r • leaf h w := e
    rw [pair_point (leaf_ne_zero h w'), inv_smul_eq_iff₀ (norm_symm_pos (leaf_ne_zero h w')).ne',
      smul_smul] at e
    have h1 := mul_pos (norm_symm_pos (leaf_ne_zero h w')) hr
    generalize ‖pair.symm (leaf h w')‖ * r = c at e h1
    have h2 : w' = c • w := congrArg Prod.fst e
    have h3 := congrArg (fun p : ℂ × ℂ => ‖p.2‖) e
    have h4 := mem_closedBall_zero_iff.1 hw
    have h5 := mem_closedBall_zero_iff.1 hw'
    have h6 (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖(leaf h u).2‖ = 1 - ‖u‖ ^ 2 := by
      rw [leaf, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg]
      nlinarith [norm_nonneg u]
    simp only [Prod.smul_snd, norm_smul, Real.norm_of_nonneg h1.le] at h3
    rw [h6 w h4, h6 w' h5, h2, norm_smul, Real.norm_of_nonneg h1.le] at h3
    have h7 : (1 - c) * (1 + c * ‖w‖ ^ 2) = 0 := by linear_combination h3
    have h8 : c = 1 := by
      rcases mul_eq_zero.1 h7 with h8 | h8
      · linarith
      · nlinarith [mul_nonneg h1.le (sq_nonneg ‖w‖)]
    rw [h2, h8, one_smul]
  apply_zero' := by
    rw [unknot_eq, disk, leaf]
    simp [h0]
  eq_zero_of_apply_eq' w _ j s e := by
    rw [unknot_eq, disk, point_eq_iff (leaf_ne_zero h w), pair_point (exp_ne_zero s)] at e
    obtain ⟨r, hr, e⟩ := e
    exact (smul_eq_zero.1 ((congrArg Prod.fst e).symm.trans (smul_zero _))).resolve_left hr.ne'
  mfderiv_ne' w e := by
    have h1 : leaf h 0 = (0, Complex.exp ((0 : ℝ) * Complex.I)) := by simp [leaf, h0]
    have h2 : HasDerivAt (fun t : ℝ => ((0, Complex.exp (t * Complex.I)) : ℂ × ℂ))
        (0, Complex.exp ((0 : ℝ) * Complex.I) * (1 * Complex.I)) 0 :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
    have h3 := Knot.Link.mfderiv_comp_curve_apply_one
      ((contMDiffAt_point (exp_ne_zero 0)).mdifferentiableAt (by simp)) h2
    rw [← show Knot.unknot.toSphere 0 = _ from funext fun t => unknot_eq 0 t] at h3
    let D : ℂ × ℂ → ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun p =>
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) point p
    have h4 : D (leaf h 0) (fderiv ℝ (leaf h) 0 w) = D (0, Complex.exp ((0 : ℝ) * Complex.I))
        (0, Complex.exp ((0 : ℝ) * Complex.I) * (1 * Complex.I)) :=
      (mfderiv_disk hh 0 w).symm.trans (e.trans h3)
    rw [← h1] at h4
    obtain ⟨r, hr⟩ := exists_eq_smul_of_mfderiv (leaf_ne_zero h 0)
      ((map_sub _ _ _).trans (sub_eq_zero.2 h4))
    have h5 : (fderiv ℝ (leaf h) 0 w).1 = w :=
      DFunLike.congr_fun (((contDiff_leaf hh).differentiable (by simp) 0).hasFDerivAt.fst.unique
        (hasFDerivAt_id 0)) w
    replace hr : (fderiv ℝ (leaf h) 0 w - (0, Complex.exp ((0 : ℝ) * Complex.I) * (1 * Complex.I)) :
      ℂ × ℂ) = r • leaf h 0 := hr
    have h6 : w = 0 := by
      have h6 := congrArg Prod.fst hr
      rwa [h1, Prod.fst_sub, h5, sub_zero, Prod.smul_fst, smul_zero] at h6
    have h7 := congrArg (fun p : ℂ × ℂ => p.2.im) hr
    rw [h6, map_zero, h1] at h7
    simp at h7
  mfderiv_one' := rfl

/-- The points of the sphere on one of the two circles. -/
private theorem mem_carrier_iff (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∈ (meridian hh h0).arcLink.link.carrier ↔ (pair y).1 = 0 ∨ (pair y).2 = 0 := by
  rw [SingularCube.carrier_arcLink]
  refine or_congr ⟨fun hy => ?_, fun hy => ?_⟩ ⟨?_, fun hy => ?_⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    rw [unknot_eq, pair_point (exp_ne_zero t)]
    exact smul_zero _
  · have h1 : (pair y).2 ≠ 0 := fun h1 => pair_ne_zero y (Prod.ext hy h1)
    refine mem_iUnion.2 ⟨0, (pair y).2.arg, ?_⟩
    rw [unknot_eq, point_eq_iff (exp_ne_zero _)]
    refine ⟨‖(pair y).2‖, norm_pos_iff.2 h1, Prod.ext (hy.trans (smul_zero _).symm) ?_⟩
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · rintro ⟨w, hw, rfl⟩
    show (pair (point (leaf h w))).2 = 0
    rw [pair_point (leaf_ne_zero h w), Prod.smul_snd, leaf, mem_sphere_zero_iff_norm.1 hw]
    simp
  · have h1 : (pair y).1 ≠ 0 := fun h1 => pair_ne_zero y (Prod.ext h1 hy)
    have h2 : ‖‖(pair y).1‖⁻¹ • (pair y).1‖ = 1 := norm_smul_inv_norm h1
    refine ⟨‖(pair y).1‖⁻¹ • (pair y).1, mem_sphere_zero_iff_norm.2 h2, ?_⟩
    refine (point_eq_iff (leaf_ne_zero h _)).2 ⟨‖(pair y).1‖, norm_pos_iff.2 h1, Prod.ext ?_ ?_⟩
    · exact (smul_inv_smul₀ (norm_ne_zero_iff.2 h1) _).symm
    · rw [hy, Prod.smul_snd, leaf, h2]
      simp

/-- The radius of a disk. -/
private theorem leaf_ofReal {s : ℝ} (h0 : h s = 0) :
    leaf h s = ((s : ℂ), ((1 - s ^ 2 : ℝ) : ℂ)) := by
  simp [leaf, h0]

/-- The points of the sphere on the arc. -/
private theorem mem_arc_iff (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, h s = 0)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} : y ∈ (meridian hh h0).arcLink.arc '' Icc 0 1 ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ pair y = ((a : ℂ), (b : ℂ)) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h2 := inv_pos.2 (norm_symm_pos (leaf_ne_zero h s))
    refine ⟨_, _, mul_nonneg h2.le hs.1, mul_nonneg h2.le (b := 1 - s ^ 2) ?_, ?_⟩
    · nlinarith [hs.1, hs.2]
    show pair (point (leaf h s)) = _
    rw [pair_point (leaf_ne_zero h s), leaf_ofReal (h1 s hs)]
    simp
  · rintro ⟨a, b, ha, hb, h2⟩
    obtain ⟨s, hs, h3⟩ : ∃ s ∈ Icc (0 : ℝ) 1, b * s - a * (1 - s ^ 2) = 0 :=
      intermediate_value_Icc zero_le_one (f := fun s => b * s - a * (1 - s ^ 2))
        (by fun_prop) ⟨by simpa, by simpa⟩
    have h4 : ∃ r : ℝ, 0 < r ∧ a = r * s ∧ b = r * (1 - s ^ 2) := by
      rcases hs.1.eq_or_lt with rfl | h4
      · have h5 : a = 0 := by linarith
        refine ⟨b, hb.lt_of_ne' fun h6 => pair_ne_zero y ?_, by linarith, by ring⟩
        rw [h2, h5, h6]
        simp
      · refine ⟨a / s, div_pos (ha.lt_of_ne' fun h5 => pair_ne_zero y ?_) h4,
          (div_mul_cancel₀ _ h4.ne').symm, ?_⟩
        · rw [h5, zero_mul, sub_zero] at h3
          rw [h2, h5, (mul_eq_zero.1 h3).resolve_right h4.ne']
          simp
        · rw [div_mul_eq_mul_div, eq_div_iff h4.ne']
          linarith
    obtain ⟨r, hr, rfl, rfl⟩ := h4
    refine ⟨s, hs, (point_eq_iff (leaf_ne_zero h s)).2 ⟨r, hr, ?_⟩⟩
    rw [h2, leaf_ofReal (h1 s hs)]
    simp

/-- The two coordinates of a quaternion. -/
private def quaternionPair : ℍ[ℝ] →L[ℝ] ℂ × ℂ :=
  (pair : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ).comp
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] _)

private theorem quaternionPair_toQuaternion (x : EuclideanSpace ℝ (Fin 4)) :
    quaternionPair (toQuaternion x) = pair x :=
  congrArg pair (Quaternion.linearIsometryEquivTuple.apply_symm_apply x)

private theorem surjective_quaternionPair : Surjective quaternionPair :=
  pair.surjective.comp Quaternion.linearIsometryEquivTuple.surjective

/-- Two tangent vectors of the sphere in the kernel of a linear map are proportional. -/
private theorem exists_eq_smul_of_apply_eq_zero {L : ℍ[ℝ] →L[ℝ] ℂ} (hL : Surjective L)
    {c : ℝ → ℍ[ℝ]} {u v : ℍ[ℝ]} {s : ℝ} (hc : HasDerivAt c u s) (hu : u ≠ 0) (hn : ∀ r, ‖c r‖ = 1)
    (h0 : ∀ᶠ r in 𝓝 s, L (c r) = 0) (hv : inner ℝ (c s) v = 0) (hv' : L v = 0) :
    ∃ l : ℝ, v = l • u := by
  refine SingularModel.IsSubmersive.exists_eq_smul (ζ := L) (fun z => ?_) (hn s) hu
    (inner_deriv_eq_zero_of_norm_eq_one hn hc) ?_ hv ?_
  · obtain ⟨w, rfl⟩ := hL z
    refine ⟨w - (inner ℝ (c s) w : ℝ) • c s, ?_, ?_⟩
    · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
        sub_self]
    · rw [L.fderiv, map_sub, map_smul, h0.self_of_nhds, smul_zero, sub_zero]
  · rw [L.fderiv]
    exact (L.hasFDerivAt.comp_hasDerivAt s hc).unique
      ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq h0)
  · rw [L.fderiv, hv']

/-- The two coordinates describe the link and the arc. -/
private theorem mem_twoCone (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, h s = 0) {q : ℍ[ℝ]} (hq : q ∈ (meridian hh h0).arcLink.complement) :
    quaternionPair q ∈ twoCone := by
  obtain ⟨y, rfl⟩ := exists_toQuaternion_eq hq.1
  rw [quaternionPair_toQuaternion]
  have h2 : y ∉ (meridian hh h0).arcLink.link.carrier := fun h => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    exact hq.2 (.inl ⟨i, t, rfl⟩)
  have h3 : y ∉ (meridian hh h0).arcLink.arc '' Icc 0 1 := fun ⟨s, hs, h⟩ =>
    hq.2 (.inr ⟨s, hs, congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      toQuaternion y) h.symm⟩)
  rw [mem_carrier_iff, not_or] at h2
  rw [mem_arc_iff hh h0 h1] at h3
  refine ⟨h2.1, h2.2, ?_⟩
  by_contra! h4
  exact h3 ⟨(pair y).1.re, (pair y).2.re, h4.2.1, h4.2.2.2, Prod.ext (Complex.ext rfl h4.1)
    (Complex.ext rfl h4.2.2.1)⟩

private theorem isModelMap (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, h s = 0) :
    SingularModel.IsModelMap (meridian hh h0).arcLink quaternionPair where
  contDiff := quaternionPair.contDiff
  ne_zero x hx := by
    rcases hx with ⟨i, t, rfl⟩ | ⟨s, -, rfl⟩ <;> rw [quaternionPair_toQuaternion]
    · exact pair_ne_zero _
    · exact pair_ne_zero ((meridian hh h0).arcLink.arc s)
  eventually_mem x _ := .of_forall fun y hy => mem_twoCone hh h0 h1 hy
  link i t := by
    obtain ⟨T, hT, hT', h2⟩ : ∃ T : ℂ × ℂ →L[ℝ] ℂ,
        (T = ContinuousLinearMap.snd ℝ ℂ ℂ ∨ T = ContinuousLinearMap.fst ℝ ℂ ℂ) ∧ Surjective T ∧
          ∀ s, T (pair ((meridian hh h0).arcLink.link i s)) = 0 := by
      refine Fin.lastCases ⟨_, .inl rfl, Prod.snd_surjective, fun s => ?_⟩
        (fun j => ⟨_, .inr rfl, Prod.fst_surjective, fun s => ?_⟩) i
      · rw [MeridianDisk.arcLink_link_last, MeridianDisk.circle_apply]
        show (pair (point (leaf h _))).2 = 0
        rw [pair_point (leaf_ne_zero h _), Prod.smul_snd, leaf, Complex.norm_exp_ofReal_mul_I]
        simp
      · rw [MeridianDisk.arcLink_link_castSucc, unknot_eq, pair_point (exp_ne_zero s)]
        exact smul_zero (_ : ℝ)
    have h3 (s) : T (quaternionPair (toQuaternion ((meridian hh h0).arcLink.link i s))) = 0 := by
      rw [quaternionPair_toQuaternion, h2]
    refine ⟨T, hT, h3 t, fun v hv hv' => ?_⟩
    rw [quaternionPair.fderiv] at hv'
    have h4 := SingularModel.hasDerivAt_link (Γ := (meridian hh h0).arcLink) i t
    exact exists_eq_smul_of_apply_eq_zero (L := T.comp quaternionPair)
      (hT'.comp surjective_quaternionPair) h4 (h4.deriv ▸ SingularModel.deriv_link_ne_zero i t)
        (norm_link i) (.of_forall h3) hv hv'
  arc s hs := by
    have h2 (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        quaternionPair (toQuaternion ((meridian hh h0).arcLink.arcCoe r)) = ((a : ℂ), (b : ℂ)) := by
      have h2 := inv_pos.2 (norm_symm_pos (leaf_ne_zero h r))
      refine ⟨_, _, mul_pos h2 hr.1, mul_pos h2 (b := 1 - r ^ 2) (by nlinarith [hr.1, hr.2]), ?_⟩
      rw [quaternionPair_toQuaternion]
      show pair (point (leaf h r)) = _
      rw [pair_point (leaf_ne_zero h r), leaf_ofReal (h1 r (Ioo_subset_Icc_self hr))]
      simp
    let L : ℍ[ℝ] →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      (SingularModel.imPair.comp quaternionPair)
    have hL (x : ℍ[ℝ]) (hx : SingularModel.imPair (quaternionPair x) = 0) : L x = 0 :=
      (congrArg Complex.equivRealProdCLM.symm hx).trans (map_zero _)
    obtain ⟨a, b, ha, hb, h3⟩ := h2 s hs
    rw [h3]
    refine ⟨⟨ha, hb⟩, rfl, fun v hv hv' => ?_⟩
    rw [quaternionPair.fderiv] at hv'
    refine exists_eq_smul_of_apply_eq_zero (L := L) ?_ (hasDerivAt_toQuaternion
      ((meridian hh h0).arcLink.contDiff_arcCoe.differentiable (by simp) s).hasDerivAt) ?_ norm_arc
        ?_ hv (hL v hv')
    · have h4 : Surjective SingularModel.imPair := fun p =>
        ⟨(p.1 * Complex.I, p.2 * Complex.I), by simp [SingularModel.imPair_apply]⟩
      exact Complex.equivRealProdCLM.symm.surjective.comp (h4.comp surjective_quaternionPair)
    · exact fun e => ArcLink.deriv_arcCoe_ne_zero _ (Ioo_subset_Icc_self hs)
        (Quaternion.linearIsometryEquivTuple.symm.injective (e.trans (map_zero _).symm))
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      obtain ⟨a, b, -, -, h3⟩ := h2 r hr
      exact hL _ (congrArg _ h3)

/-- The complement of the second circle as a solid torus. -/
private def torus (x : Circle × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := point (x.2, x.1)

private theorem torus_ne_zero (x : Circle × ℂ) : ((x.2, x.1) : ℂ × ℂ) ≠ 0 := fun h =>
  x.1.coe_ne_zero (congrArg Prod.snd h)

/-- The coordinates of the solid torus. -/
private def torusInv (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle × ℂ :=
  (PlanarDomain.dir (pair y).2, ‖(pair y).2‖⁻¹ • (pair y).1)

private theorem torusInv_torus (x : Circle × ℂ) : torusInv (torus x) = x := by
  have h1 := inv_pos.2 (norm_symm_pos (torus_ne_zero x))
  have h2 : pair (torus x) = _ := pair_point (torus_ne_zero x)
  rw [torusInv, h2]
  generalize ‖pair.symm (x.2, (x.1 : ℂ))‖⁻¹ = c at h1
  refine Prod.ext ?_ ?_
  · show PlanarDomain.dir (c • (x.1 : ℂ)) = x.1
    rw [Complex.real_smul, PlanarDomain.dir_mul_coe h1]
  · show ‖c • (x.1 : ℂ)‖⁻¹ • c • x.2 = x.2
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h1.le, inv_smul_smul₀ h1.ne']

private theorem isLocalDiffeomorph_torus :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ torus := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ torus := fun x =>
    (contMDiffAt_point (torus_ne_zero x)).comp x (contMDiff_snd.prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffAt
  intro x
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞
      fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => pair y :=
    pair.contDiff.contMDiff.comp contMDiff_coe_sphere
  have h3 : (pair (torus x)).2 ≠ 0 := by
    have h3 : pair (torus x) = _ := pair_point (torus_ne_zero x)
    rw [h3]
    exact smul_ne_zero (inv_ne_zero (norm_symm_pos (torus_ne_zero x)).ne') x.1.coe_ne_zero
  have h4 : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ torusInv (torus x) :=
    have h5 := (contDiff_snd.contMDiff.comp h2).contMDiffAt (x := torus x)
    ((PlanarDomain.contMDiffAt_dir h3).comp (torus x) h5).prodMk
      ((((contDiffAt_norm ℝ h3).inv (norm_ne_zero_iff.2 h3)).contMDiffAt.comp (torus x) h5).smul
        (contDiff_fst.contMDiff.comp h2).contMDiffAt)
  refine isLocalDiffeomorphAt_of_forall_eq_zero (by simp) h1 fun v hv => ?_
  have h5 := mfderiv_comp x (h4.mdifferentiableAt (by simp)) (h1.mdifferentiable (by simp) x)
  rw [show torusInv ∘ torus = id from funext torusInv_torus, mfderiv_id] at h5
  exact (DFunLike.congr_fun h5 v).trans
    ((congrArg (mfderiv (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) torusInv _) hv).trans (map_zero _))

/-- The disks do not meet the pole. -/
private theorem disk_mem_range {w : ℂ} (hw : ‖w‖ ≤ 1) :
    disk (fun _ => 0) w ∈ range Knot.stereoInv := by
  rw [Knot.range_stereoInv]
  intro h1
  have h2 := EuclideanSpace.norm_sq_eq (disk (fun _ => 0) w).1
  have h3 := congrArg (fun p : ℂ × ℂ => p.2.re) (pair_point (leaf_ne_zero (fun _ => 0) w))
  have h4 := inv_pos.2 (norm_symm_pos (leaf_ne_zero (fun _ => 0) w))
  replace h3 : (disk (fun _ => 0) w).1 0 - (disk (fun _ => 0) w).1 3 =
      (‖pair.symm (leaf (fun _ => 0) w)‖⁻¹ • (leaf (fun _ => 0) w).2).re := h3
  simp only [mem_sphere_zero_iff_norm.1 (disk (fun _ => 0) w).2, Fin.sum_univ_four, h1,
    Real.norm_eq_abs, sq_abs] at h2
  have h5 : (disk (fun _ => 0) w).1 0 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    nlinarith [sq_nonneg ((disk (fun _ => 0) w).1 0), sq_nonneg ((disk (fun _ => 0) w).1 1),
      sq_nonneg ((disk (fun _ => 0) w).1 2)]
  have h6 : (leaf (fun _ => 0) w).2 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by simp [leaf]
  rw [h1, h5, h6, Complex.smul_re, Complex.ofReal_re, smul_eq_mul] at h3
  have h7 := mul_nonneg h4.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg w) hw : ‖w‖ ^ 2 ≤ 1))
  linarith

/-- **A Hopf link with a large solid torus.**  The solid torus `τ` is the complement of a circle.
It goes round the unknot, which has a meridian disk `D` with this circle as its boundary.  The disk
can be turned away from a compact set off the arc. -/
theorem exists_isRingTube_unknot : ∃ (v : TangentSpace (𝓡 3) (Knot.unknot.toSphere 0 0))
    (D : MeridianDisk Knot.unknot.toSphere 0 0 v) (Ψ : ℍ[ℝ] → ℂ × ℂ)
    (τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    SingularModel.IsRingTube D.arcLink Ψ τ ∧ (∀ w : ℂ, ‖w‖ ≤ 1 → D w ∈ range Knot.stereoInv) ∧
    (range fun a => τ (a, 0)) = Knot.unknot.toSphere.carrier ∧
    ∀ {X : Set (Circle × ℂ)}, IsCompact X →
      (∀ x ∈ X, 0 < (x.1 : ℂ).im ∨ 0 ≤ (x.1 : ℂ).re ∧ ∀ r : ℝ, 0 ≤ r → x.2 ≠ r) →
      ∃ (v' : TangentSpace (𝓡 3) (Knot.unknot.toSphere 0 0))
        (D' : MeridianDisk Knot.unknot.toSphere 0 0 v'),
        D'.arcLink.link.carrier = D.arcLink.link.carrier ∧
        D'.arcLink.arc '' Icc 0 1 = D.arcLink.arc '' Icc 0 1 ∧
        Disjoint (D' '' closedBall 0 1) (τ '' X) := by
  obtain ⟨σ, hσ⟩ := SingularCube.exists_preserves_tonguePoint (sphereOrientation 3)
    isLocalDiffeomorph_torus
  let R : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
      σ.toLinearEquiv.toContinuousLinearEquiv.toDiffeomorph
  have hR (x) : R x = (x.1, σ x.2) := rfl
  have hσr (z : ℂ) (r : ℝ) : σ z = r ↔ z = r := by
    have h1 := σ.injective.eq_iff (a := z) (b := (r : ℂ))
    rwa [show σ (r : ℂ) = r from σ.commutes r] at h1
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, (fun _ : ℂ => (0 : ℝ)) s = 0 := fun _ _ => rfl
  let b (x : Circle × ℂ) : ℝ := ‖pair.symm (σ x.2, (x.1 : ℂ))‖⁻¹
  have hb (x) : 0 < b x := inv_pos.2 (norm_symm_pos (torus_ne_zero (R x)))
  have hbR (x) : pair (torus (R x)) = (b x * σ x.2, b x * (x.1 : ℂ)) :=
    (pair_point (torus_ne_zero (R x))).trans (Prod.ext Complex.real_smul Complex.real_smul)
  have hbs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ b := fun x => by
    have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun x : Circle × ℂ => pair.symm (σ x.2, (x.1 : ℂ))) x :=
      (pair.symm.contDiff.contMDiff.comp ((contMDiff_snd.prodMk_space (contMDiff_coe_sphere.comp
        contMDiff_fst)).comp R.contMDiff)) x
    have h2 := norm_symm_pos (torus_ne_zero (R x))
    exact ContMDiffAt.comp (g := fun y => ‖y‖⁻¹) x
      ((contDiffAt_norm ℝ (norm_pos_iff.1 h2)).inv h2.ne').contMDiffAt h1
  refine ⟨_, meridian contDiff_const rfl, quaternionPair, torus ∘ R,
    ⟨isModelMap _ _ h0, fun x => (R.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorph_torus _),
      (LeftInverse.injective torusInv_torus).comp R.injective, hσ, fun x => ?_, fun x => ?_,
      .of_forall fun y => mem_twoCone _ _ h0, σ, b, b, hbs, hbs, fun x => ⟨hb x, hb x, ?_⟩⟩,
    fun w => disk_mem_range, ?_, fun {X} hX hX' => ?_⟩
  · rw [comp_apply, mem_carrier_iff, hbR]
    simp [(hb x).ne']
  · rw [comp_apply, mem_arc_iff _ _ h0, hbR]
    constructor
    · rintro ⟨r, s, hr, hs, h1⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h1
      have h3 := congrArg norm h2
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs,
        Real.norm_of_nonneg (hb x).le] at h3
      refine ⟨Circle.ext ?_, r / b x, div_nonneg hr (hb x).le, (hσr _ _).1 ?_⟩
      · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hb x).ne')
          (h2.trans (by rw [Circle.coe_one, mul_one, h3]))
      · rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 (hb x).ne'), mul_comm]
        exact h1
    · rintro ⟨h1, r, hr, h2⟩
      refine ⟨b x * r, b x, mul_nonneg (hb x).le hr, (hb x).le, ?_⟩
      rw [h1, (hσr _ _).2 h2]
      simp
  · exact (quaternionPair_toQuaternion _).trans (hbR x)
  · ext y
    constructor
    · rintro ⟨a, rfl⟩
      refine mem_iUnion.2 ⟨0, (a : ℂ).arg, ?_⟩
      show _ = torus (R (a, 0))
      rw [unknot_eq, hR, map_zero, torus]
      have h1 := Complex.norm_mul_exp_arg_mul_I (a : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
      rw [h1]
    · intro hy
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
      refine ⟨Circle.exp t, ?_⟩
      show torus (R _) = _
      rw [unknot_eq, hR, map_zero, torus, Circle.coe_exp]
  -- the disk is turned
  let S : Set ℂ := (fun x : Circle × ℂ => σ x.2) '' (X ∩ {x | (x.1 : ℂ).im ≤ 0})
  let B : Set ℂ := Prod.fst '' ((closedBall (0 : ℂ) 1 ×ˢ S) ∩ {p | p.1 = (1 - ‖p.1‖ ^ 2 : ℝ) * p.2})
  have hσc : Continuous σ := σ.toLinearEquiv.toContinuousLinearEquiv.continuous
  have hS : IsCompact S :=
    (hX.inter_right (isClosed_le (by fun_prop) continuous_const)).image (hσc.comp continuous_snd)
  have hB : IsClosed B := ((((isCompact_closedBall (0 : ℂ) 1).prod hS).inter_right (isClosed_eq
    continuous_fst (by fun_prop))).image continuous_fst).isClosed
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞))
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (isClosed_Ici (a := 0))) hB (by
      refine disjoint_left.2 ?_
      rintro _ ⟨r, hr, rfl⟩ ⟨⟨w, z⟩, ⟨⟨hw, x, hx, rfl⟩, h1⟩, h2⟩
      obtain rfl : w = r := h2
      replace h1 : (r : ℂ) = (1 - ‖(r : ℂ)‖ ^ 2 : ℝ) * σ x.2 := h1
      have h3 : ‖(r : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
      rw [Complex.norm_real, Real.norm_of_nonneg hr] at h1 h3
      have h4 : 0 < 1 - r ^ 2 := by
        refine (by nlinarith [show 0 ≤ r from hr] : 0 ≤ 1 - r ^ 2).lt_of_ne fun h4 => ?_
        rw [← h4, Complex.ofReal_zero, zero_mul, Complex.ofReal_eq_zero] at h1
        norm_num [h1] at h4
      refine ((hX' x hx.1).resolve_left hx.2.not_gt).2 (r / (1 - r ^ 2)) (div_nonneg hr h4.le)
        ((hσr _ _).1 ?_)
      rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 h4.ne'), mul_comm]
      exact h1.symm)
  have hh : ContDiff ℝ ∞ fun w => Real.pi * f w := contDiff_const.mul f.contMDiff.contDiff
  have hh0 (s : ℝ) (hs : 0 ≤ s) : Real.pi * f s = 0 := by
    rw [hf0 (mem_image_of_mem _ hs), Pi.zero_apply, mul_zero]
  refine ⟨_, meridian hh (hh0 0 le_rfl), ?_, ?_, ?_⟩
  · ext y
    rw [mem_carrier_iff, mem_carrier_iff]
  · ext y
    rw [mem_arc_iff _ _ fun s hs => hh0 s hs.1, mem_arc_iff _ _ h0]
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨x, hx, h1⟩
  replace h1 : pair (torus (R x)) = _ := (congrArg
    (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => pair y) h1).trans
      (pair_point (leaf_ne_zero _ w))
  have h2 := inv_pos.2 (norm_symm_pos (leaf_ne_zero (fun w => Real.pi * f w) w))
  rw [hbR] at h1
  generalize ‖pair.symm (leaf (fun w => Real.pi * f w) w)‖⁻¹ = c at h1 h2
  obtain ⟨h3, h4⟩ : b x * σ x.2 = c * w ∧ b x * (x.1 : ℂ) = c * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp ((-(Real.pi * f w) : ℝ) * Complex.I)) := by
    refine ⟨(congrArg Prod.fst h1).trans Complex.real_smul, (congrArg Prod.snd h1).trans ?_⟩
    rw [Complex.ofReal_neg]
    exact Complex.real_smul
  have h5 : 0 ≤ 1 - ‖w‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw))
  have h6 : b x = c * (1 - ‖w‖ ^ 2) := by
    have h6 := congrArg norm h4
    simpa only [norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg h5, Real.norm_of_nonneg (hb x).le,
      Real.norm_of_nonneg h2.le] using h6
  have h7 : (x.1 : ℂ) = Complex.exp ((-(Real.pi * f w) : ℝ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hb x).ne') (h4.trans (by
      rw [h6, Complex.ofReal_mul, mul_assoc]))
  have h8 : (x.1 : ℂ).im ≤ 0 := by
    rw [h7, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hf w).1)
      (mul_le_of_le_one_right Real.pi_pos.le (hf w).2))
  have h9 : w = (1 - ‖w‖ ^ 2 : ℝ) * σ x.2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2.ne')
    (h3.symm.trans (by rw [h6, Complex.ofReal_mul, mul_assoc]))
  have h10 := ((hX' x hx).resolve_left h8.not_gt).1
  rw [h7, hf1 ⟨(w, σ x.2), ⟨⟨hw, x, ⟨hx, h8⟩, rfl⟩, h9⟩, rfl⟩, Pi.one_apply, mul_one,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi] at h10
  linarith

end FurtherProofs.SkeinTriangle
