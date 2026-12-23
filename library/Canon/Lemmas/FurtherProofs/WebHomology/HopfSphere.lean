/-
The Hopf link of a ball as the two great circles of the 3-sphere.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.SphereParts
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions

/-!
# The Hopf link of a ball in the 3-sphere

The 3-sphere without a point is space, and a chart carries its two great circles to the Hopf link of
a ball.  The two functions of this link are the complex coordinates of the sphere up to a positive
factor, with one of them reflected so that the chart preserves the orientation.

## Main result

* `FurtherProofs.WebHomology.exists_isHopfBall_sphere`: the chart.
-/

open scoped Manifold ContDiff ComplexConjugate RealInnerProductSpace
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonWeb (hopfLink ThreeSphere)
open Lasagna.SphereSquare SingularDetection TightWeb

private theorem hopfFunctions_ne_zero (x : Space) : hopfFunctions x ≠ 0 :=
  isHopfMap_hopfFunctions.ne_zero x

/-- The distance of a ray from the one which the functions do not take. -/
private def gap (z : ℂ × ℂ) : ℝ :=
  √(((z.2.re - z.1.re) / 2) ^ 2 +
    3 / 16 * (4 * (z.1.re + z.2.re) ^ 2 + z.1.im ^ 2 + z.2.im ^ 2)) - (z.2.re - z.1.re) / 2

/-- The point at which the functions are a positive multiple of `z`. -/
private def hopfPoint (z : ℂ × ℂ) : Space :=
  (3 / 32 / gap z) • !₂[-(2 * (z.1.re + z.2.re)), z.2.im, z.1.im]

private theorem hopfFunctions_hopfPoint {z : ℂ × ℂ} (hz : 0 < gap z) :
    hopfFunctions (hopfPoint z) = (3 / 32 / gap z) • z := by
  obtain ⟨p, hp⟩ : ∃ p, p = (z.2.re - z.1.re) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * (z.1.re + z.2.re) ^ 2 + z.1.im ^ 2 + z.2.im ^ 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 3 / 32 / gap z := ⟨_, rfl⟩
  have h1 : q * k ^ 2 = p * k + 3 / 64 := by
    have h2 : (gap z + p) ^ 2 = p ^ 2 + 3 / 16 * q := by
      rw [gap, ← hp, ← hq, sub_add_cancel, Real.sq_sqrt (by rw [hq]; positivity)]
    rw [hk]
    field_simp
    nlinarith
  have h0 : hopfPoint z 0 = -(2 * k * (z.1.re + z.2.re)) := by
    simp [hopfPoint, hk]
    ring
  have h1' : hopfPoint z 1 = k * z.2.im := by simp [hopfPoint, hk]
  have h2' : hopfPoint z 2 = k * z.1.im := by simp [hopfPoint, hk]
  rw [← hk]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · simp only [hopfFunctions, h0, h1', h2', Prod.smul_fst, Complex.smul_re, smul_eq_mul]
    rw [hq, hp] at h1
    linear_combination -h1
  · simp [hopfFunctions, h2']
  · simp only [hopfFunctions, h0, h1', h2', Prod.smul_snd, Complex.smul_re, smul_eq_mul]
    rw [hq, hp] at h1
    linear_combination h1
  · simp [hopfFunctions, h1']

private theorem gap_smul_hopfFunctions {t : ℝ} (ht : 0 < t) (x : Space) :
    gap (t • hopfFunctions x) = t * (3 / 32) := by
  have h1 : ((t • hopfFunctions x).2.re - (t • hopfFunctions x).1.re) / 2 =
      t * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 3 / 64) := by
    simp [hopfFunctions]
    ring
  have h2 : 4 * ((t • hopfFunctions x).1.re + (t • hopfFunctions x).2.re) ^ 2 +
      (t • hopfFunctions x).1.im ^ 2 + (t • hopfFunctions x).2.im ^ 2 =
        t ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    simp [hopfFunctions]
    ring
  have h3 : √((t * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 3 / 64)) ^ 2 +
      3 / 16 * (t ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))) =
        t * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 3 / 64) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    ring
  rw [gap, h1, h2, h3]
  ring

private theorem hopfPoint_smul_hopfFunctions {t : ℝ} (ht : 0 < t) (x : Space) :
    hopfPoint (t • hopfFunctions x) = x := by
  rw [hopfPoint, gap_smul_hopfFunctions ht]
  ext i
  fin_cases i <;> simp [hopfFunctions] <;> field_simp
  ring

private theorem gap_pos {z : ℂ × ℂ} (hz : z ≠ 0) (h : z.1 = 0 ∨ z.2 = 0) : 0 < gap z := by
  refine sub_pos.2 (Real.lt_sqrt_of_sq_lt ?_)
  have h1 : 0 < 4 * (z.1.re + z.2.re) ^ 2 + z.1.im ^ 2 + z.2.im ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => hz ?_
    have h2 : z.1.re + z.2.re = 0 := by nlinarith
    have h3 : z.1.im = 0 := by nlinarith
    have h4 : z.2.im = 0 := by nlinarith
    rcases h with h | h <;> rw [h, Complex.zero_re] at h2
    · exact Prod.ext h (Complex.ext (by simpa using h2) h4)
    · exact Prod.ext (Complex.ext (by simpa using h2) h3) h
  linarith

private theorem contDiffAt_hopfPoint {z : ℂ × ℂ} (hz : 0 < gap z) : ContDiffAt ℝ ∞ hopfPoint z := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have h1 : ContDiffAt ℝ ∞ gap z := by
    refine ContDiffAt.sub (ContDiffAt.sqrt (by fun_prop) fun h => hz.ne' ?_) (by fun_prop)
    have h2 : (z.2.re - z.1.re) / 2 = 0 := by nlinarith
    rw [gap, h, h2, Real.sqrt_zero, sub_zero]
  refine (contDiffAt_const.div h1 hz.ne').smul
    (ContDiff.contDiffAt (contDiff_euclidean.2 fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

private theorem continuous_gap : Continuous gap := by
  unfold gap
  fun_prop

/-- The second coordinate is reflected. -/
private def flip (s : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := (z.1, s • conj z.2)

private theorem flip_smul (s t : ℝ) (z : ℂ × ℂ) : flip s (t • z) = t • flip s z :=
  Prod.ext rfl (by simp [flip, mul_left_comm])

private theorem contDiff_flip (s : ℝ) : ContDiff ℝ ∞ (flip s) :=
  contDiff_fst.prodMk ((Complex.conjCLE.contDiff.comp contDiff_snd).const_smul s)

variable {s : ℝ} (hs : s ^ 2 = 1)

include hs in
private theorem flip_flip (z : ℂ × ℂ) : flip s (flip s z) = z := by
  refine Prod.ext rfl ?_
  simp only [flip, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, hs, Complex.ofReal_one, one_mul]

include hs in
private theorem flip_ne_zero {z : ℂ × ℂ} (hz : z ≠ 0) : flip s z ≠ 0 := fun h =>
  hz ((flip_flip hs z).symm.trans (by rw [h]; simp [flip]))

include hs in
private theorem flip_complexCoords (v : Space) :
    ∃ r : ℝ, 0 < r ∧ flip s (complexCoords (unitPoint (flip s (hopfFunctions v)))) =
      r • hopfFunctions v := by
  have h1 := flip_ne_zero hs (hopfFunctions_ne_zero v)
  exact ⟨_, inv_norm_pos h1, by rw [complexCoords_unitPoint h1, flip_smul, flip_flip hs]⟩

/-- The chart of the 3-sphere in which the functions are the complex coordinates, one of them
reflected. -/
private def hopfChart : OpenPartialHomeomorph ThreeSphere Space where
  toFun x := hopfPoint (flip s (complexCoords x))
  invFun v := unitPoint (flip s (hopfFunctions v))
  source := {x | 0 < gap (flip s (complexCoords x))}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' v _ := by
    obtain ⟨r, hr, h⟩ := flip_complexCoords hs v
    rw [mem_ofPred_eq, h, gap_smul_hopfFunctions hr]
    exact mul_pos hr (by norm_num)
  left_inv' x hx := by
    rw [hopfFunctions_hopfPoint hx, flip_smul, flip_flip hs,
      unitPoint_smul (div_pos (by norm_num) hx), unitPoint_complexCoords]
  right_inv' v _ := by
    obtain ⟨r, hr, h⟩ := flip_complexCoords hs v
    rw [h, hopfPoint_smul_hopfFunctions hr]
  open_source := isOpen_lt continuous_const (continuous_gap.comp
    ((contDiff_flip s).continuous.comp (complexCoords.continuous.comp continuous_subtype_val)))
  open_target := isOpen_univ
  continuousOn_toFun x hx := ((contDiffAt_hopfPoint hx).continuousAt.comp
    (f := fun x : ThreeSphere => flip s (complexCoords x)) ((contDiff_flip s).continuous.comp
      (complexCoords.continuous.comp continuous_subtype_val)).continuousAt).continuousWithinAt
  continuousOn_invFun := contMDiffOn_unitPoint.continuousOn.comp
    ((contDiff_flip s).continuous.comp isHopfMap_hopfFunctions.contMDiff.continuous).continuousOn
      fun v _ => flip_ne_zero hs (hopfFunctions_ne_zero v)

private theorem contMDiffOn_hopfChart :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (hopfChart hs) (hopfChart hs).source := fun x hx => by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (ContMDiffAt.comp (f := fun x : ThreeSphere => flip s (complexCoords x)) x
    (contDiffAt_hopfPoint hx).contMDiffAt ((contDiff_flip s).contMDiff.comp
      (complexCoords.contDiff.contMDiff.comp contMDiff_coe_sphere)).contMDiffAt).contMDiffWithinAt

private theorem contMDiff_hopfChart_symm : ContMDiff (𝓡 3) (𝓡 3) ∞ (hopfChart hs).symm := fun v =>
  (contMDiffOn_unitPoint.contMDiffAt (isOpen_ne.mem_nhds
    (flip_ne_zero hs (hopfFunctions_ne_zero v)))).comp (f := fun v => flip s (hopfFunctions v)) v
      ((contDiff_flip s).contMDiff.comp isHopfMap_hopfFunctions.contMDiff).contMDiffAt

/-- The derivative of a map to the sphere. -/
private theorem fderiv_inv_norm_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F} {g' : E →L[ℝ] F} {x v : E}
    (hg : HasFDerivAt g g' x) (h0 : g x ≠ 0) (hv : ⟪g x, g' v⟫ = 0) :
    fderiv ℝ (fun y => ‖g y‖⁻¹ • g y) x v = ‖g x‖⁻¹ • g' v := by
  have h1 := hg.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 := ((hasDerivAt_inv (norm_ne_zero_iff.2 h0)).comp_hasFDerivAt x h1).smul hg
  refine (DFunLike.congr_fun h2.fderiv v).trans ?_
  simp [hv]

private theorem preservesAt_hopfChart_symm : (Manifold.Orientation.euclidean 3).PreservesAt
    (Manifold.sphereOrientation 3) (hopfChart hs).symm 0 := by
  refine (Manifold.preservesAt_euclidean_sphereOrientation_iff 3
    ((contMDiff_hopfChart_symm hs).mdifferentiableAt (by simp))).2 ?_
  let G (v : Space) : EuclideanSpace ℝ (Fin 4) := complexCoords.symm (flip s (hopfFunctions v))
  have hG (v : Space) : G v = !₂[1 / 16 - ((v 0 + 1 / 8) ^ 2 + v 1 ^ 2 + v 2 ^ 2), v 2,
      s * ((v 0 - 1 / 8) ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1 / 16), -(s * v 1)] := by
    change !₂[_, _, _, _] = _
    simp [flip, hopfFunctions]
  have h0 : G 0 = (3 / 64 : ℝ) • !₂[1, 0, -s, 0] := by
    rw [hG]
    ext i
    fin_cases i <;> simp <;> ring
  have h0' : G 0 ≠ 0 := fun h => by
    have h1 := congrArg (· 0) (h0.symm.trans h)
    simp at h1
  have hd : DifferentiableAt ℝ G 0 := (complexCoords.symm.differentiable.comp
    (((contDiff_flip s).comp isHopfMap_hopfFunctions.contMDiff.contDiff).differentiable
      (by simp))).differentiableAt
  have h1 (v : Space) : fderiv ℝ G 0 v = !₂[-(v 0 / 4), v 2, -(s * v 0 / 4), -(s * v 1)] := by
    set w : EuclideanSpace ℝ (Fin 4) := !₂[-(v 0 / 4), v 2, -(s * v 0 / 4), -(s * v 1)] with hw
    have e1 := (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (G 0)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) •
        (!₂[-1, 0, s, 0] : EuclideanSpace ℝ (Fin 4))))
    refine HasDerivAt.unique (hd.hasFDerivAt.hasLineDerivAt v)
      ((e1.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_))
    ext i
    fin_cases i <;> simp [hG, hw] <;> ring
  have h2 (v : Space) : fderiv ℝ (fun y => ((hopfChart hs).symm y : EuclideanSpace ℝ (Fin 4))) 0 v =
      ‖G 0‖⁻¹ • fderiv ℝ G 0 v := by
    have e1 : (fun y => ((hopfChart hs).symm y : EuclideanSpace ℝ (Fin 4))) =
        fun y => ‖G y‖⁻¹ • G y :=
      funext fun y => coe_unitPoint_eq (flip_ne_zero hs (hopfFunctions_ne_zero y))
    rw [e1]
    refine fderiv_inv_norm_smul hd.hasFDerivAt h0' ?_
    rw [h0, h1]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    linear_combination (3 / 256 * v 0) * hs
  have h3 : (Fin.cons ((hopfChart hs).symm 0 : EuclideanSpace ℝ (Fin 4)) fun j : Fin 3 => fderiv ℝ
      (fun y => ((hopfChart hs).symm y : EuclideanSpace ℝ (Fin 4))) 0 (EuclideanSpace.single j 1) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) = fun i => ‖G 0‖⁻¹ • (![(3 / 64 : ℝ) • !₂[1, 0, -s, 0],
          !₂[-(1 / 4), 0, -(s / 4), 0], !₂[0, 0, 0, -s], !₂[0, 1, 0, 0]] :
            Fin 4 → EuclideanSpace ℝ (Fin 4)) i := by
    refine funext (Fin.cases ?_ fun j => ?_)
    · exact (coe_unitPoint_eq (flip_ne_zero hs (hopfFunctions_ne_zero 0))).trans
        (congrArg (‖G 0‖⁻¹ • ·) h0)
    · rw [Fin.cons_succ, h2, h1]
      fin_cases j <;> simp
  have h4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det.toMultilinearMap.map_smul_univ
    (fun _ => ‖G 0‖⁻¹) ![(3 / 64 : ℝ) • !₂[1, 0, -s, 0], !₂[-(1 / 4), 0, -(s / 4), 0],
      !₂[0, 0, 0, -s], !₂[0, 1, 0, 0]]
  rw [h3]
  refine lt_of_lt_of_eq ?_ h4.symm
  refine mul_pos (by positivity) ?_
  change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det _
  rw [Module.Basis.det_apply, Matrix.det_succ_row_zero]
  have h5 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  simp [Module.Basis.toMatrix_apply, Matrix.det_fin_three, Fin.sum_univ_succ, h5]
  linarith

/-- **The Hopf link of a ball** in the 3-sphere is that of the great circles: the two functions are
the complex coordinates of the sphere, one of them reflected, up to a positive factor. -/
theorem exists_isHopfBall_sphere (hs : s ^ 2 = 1) : ∃ φ : OpenPartialHomeomorph ThreeSphere Space,
    IsHopfBall (Manifold.sphereOrientation 3) ∅ φ ∧ φ.target = univ ∧
      (∀ v, ∃ r : ℝ, 0 < r ∧ complexCoords (φ.symm v) =
        r • ((hopfFunctions v).1, s • conj (hopfFunctions v).2)) ∧
      φ.symm '' hopfLink 1 =
        {x : ThreeSphere | (complexCoords x).1 = 0 ∨ (complexCoords x).2 = 0} := by
  have hl (v : Space) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hopfChart hs).symm v :=
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (hopfChart hs).symm
      (contMDiff_hopfChart_symm hs).contMDiffOn (contMDiffOn_hopfChart hs) (mem_univ v)
  have h1 (v : Space) : ∃ r : ℝ, 0 < r ∧ complexCoords ((hopfChart hs).symm v) =
      r • flip s (hopfFunctions v) := by
    have h2 := flip_ne_zero hs (hopfFunctions_ne_zero v)
    exact ⟨_, inv_norm_pos h2, complexCoords_unitPoint h2⟩
  refine ⟨hopfChart hs, ⟨contMDiffOn_hopfChart hs, (contMDiff_hopfChart_symm hs).contMDiffOn,
    fun {v} _ => (preservesAt_hopfChart_symm hs).of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ (fun v _ => hl v) (mem_univ 0) (mem_univ v),
    subset_univ _, disjoint_empty _⟩, rfl, h1, Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, -, h2⟩ := h1 v
    rw [mem_ofPred_eq, h2]
    exact (mem_hopfLink_iff.1 hv).imp (fun h => by simp [flip, h]) fun h => by simp [flip, h]
  · have h2 : x ∈ (hopfChart hs).source := gap_pos (flip_ne_zero hs fun h =>
      ne_zero_of_mem_unit_sphere x (complexCoords.map_eq_zero_iff.1 h))
        (hx.imp id fun h => by simp [flip, h])
    refine ⟨_, mem_hopfLink_iff.2 ?_, (hopfChart hs).left_inv h2⟩
    have h3 : hopfFunctions (hopfChart hs x) = _ := hopfFunctions_hopfPoint h2
    rw [h3]
    exact hx.imp (fun h => by simp [flip, h]) fun h => by simp [flip, h]

end FurtherProofs.WebHomology
