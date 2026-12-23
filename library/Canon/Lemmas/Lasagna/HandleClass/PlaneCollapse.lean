/-
The plane collapsed outside a disc onto the 2-sphere.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.Orientation
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Kirby.DottedConnected
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The collapse of the plane onto the sphere

The map `Lasagna.planeCollapse` sends the disc of radius `2` of the complex plane diffeomorphically
onto the sphere without its north pole, by the inverse stereographic projection of `u / (2 - |u|)`,
and everything else to the north pole.

## Main definitions and results

* `Lasagna.planeCollapse`: the map.
* `Lasagna.exists_collapseOrientation`: an orientation of the sphere for which it preserves the
  standard orientation of the plane at the nonzero points of the open disc.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace Lasagna

/-- The 2-sphere. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The orientation of the complex plane as a manifold over itself, `1, i` positive. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (_root_.Orientation.reindex ℝ ℂ
    (finCongr Complex.finrank_real_complex.symm) Complex.basisOneI.orientation)

/-- The distance inside the circle of radius `2`, cut off at zero. -/
def collapseGap (u : ℂ) : ℝ := max (2 - ‖u‖) 0

theorem collapseGap_pos {u : ℂ} (h : ‖u‖ < 2) : 0 < collapseGap u :=
  lt_max_of_lt_left (sub_pos.2 h)

theorem denom_pos (u : ℂ) : 0 < ‖u‖ ^ 2 + collapseGap u ^ 2 := by
  rcases lt_or_ge ‖u‖ 2 with h | h
  · have := collapseGap_pos h
    positivity
  · have : 0 < ‖u‖ := zero_lt_two.trans_le h
    positivity

/-- The collapse in coordinates. -/
def collapseVec (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (‖u‖ ^ 2 + collapseGap u ^ 2)⁻¹ •
    !₂[2 * collapseGap u * u.re, 2 * collapseGap u * u.im, ‖u‖ ^ 2 - collapseGap u ^ 2]

theorem norm_collapseVec (u : ℂ) : ‖collapseVec u‖ = 1 := by
  have h := denom_pos u
  have hn : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [collapseVec, norm_smul, norm_inv, Real.norm_of_nonneg h.le, EuclideanSpace.norm_eq,
    inv_mul_eq_one₀ h.ne', eq_comm, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      h.le]
  simp [Fin.sum_univ_three, sq_abs]
  rw [hn]
  ring

theorem continuous_collapseVec : Continuous collapseVec := by
  have hg : Continuous collapseGap := (continuous_const.sub continuous_norm).max continuous_const
  refine ((continuous_norm.pow 2).add (hg.pow 2)).inv₀ (fun u => (denom_pos u).ne') |>.smul ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The plane collapsed outside the disc of radius `2` onto the sphere, the outside going to the
north pole. -/
def planeCollapse : C(ℂ, S2) where
  toFun u := ⟨collapseVec u, mem_sphere_zero_iff_norm.2 (norm_collapseVec u)⟩
  continuous_toFun := continuous_collapseVec.subtype_mk _

/-- The north pole. -/
def northPole : S2 := planeCollapse 2

theorem planeCollapse_of_two_le {u : ℂ} (h : 2 ≤ ‖u‖) : planeCollapse u = northPole := by
  have h0 : ∀ v : ℂ, 2 ≤ ‖v‖ → collapseVec v = !₂[0, 0, 1] := fun v hv => by
    have hg : collapseGap v = 0 := max_eq_right (sub_nonpos.2 hv)
    have hp : ‖v‖ ≠ 0 := (zero_lt_two.trans_le hv).ne'
    rw [collapseVec, hg]
    ext i
    fin_cases i <;> simp [hp]
  exact Subtype.ext ((h0 u h).trans (h0 2 (by simp)).symm)

/-- The inverse of the collapse on the sphere without the north pole. -/
def collapseInv (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  let v : ℂ := (⟨x 0, x 1⟩ : ℂ) / ((1 - x 2 : ℝ) : ℂ)
  (2 / (1 + ‖v‖) : ℝ) • v

theorem collapseVec_two_of_lt {u : ℂ} (h : ‖u‖ < 2) :
    collapseVec u 2 < 1 ∧
      (⟨collapseVec u 0, collapseVec u 1⟩ : ℂ) / ((1 - collapseVec u 2 : ℝ) : ℂ) =
        (1 / collapseGap u) • u := by
  have hg := collapseGap_pos h
  have hd := denom_pos u
  have e0 : collapseVec u 0 = 2 * collapseGap u * u.re / (‖u‖ ^ 2 + collapseGap u ^ 2) := by
    simp [collapseVec, div_eq_inv_mul]
  have e1 : collapseVec u 1 = 2 * collapseGap u * u.im / (‖u‖ ^ 2 + collapseGap u ^ 2) := by
    simp [collapseVec, div_eq_inv_mul]
  have e2 : collapseVec u 2 =
      (‖u‖ ^ 2 - collapseGap u ^ 2) / (‖u‖ ^ 2 + collapseGap u ^ 2) := by
    simp [collapseVec, div_eq_inv_mul]
  have e3 : 1 - collapseVec u 2 = 2 * collapseGap u ^ 2 / (‖u‖ ^ 2 + collapseGap u ^ 2) := by
    rw [e2]; field_simp; ring
  refine ⟨by nlinarith [show 0 < 1 - collapseVec u 2 by rw [e3]; positivity], ?_⟩
  apply Complex.ext <;>
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, e0, e1, e3] <;> field_simp

theorem collapseInv_planeCollapse {u : ℂ} (h : ‖u‖ < 2) :
    collapseInv (planeCollapse u : EuclideanSpace ℝ (Fin 3)) = u := by
  have hg := collapseGap_pos h
  have hv := (collapseVec_two_of_lt h).2
  show (2 / (1 + ‖_‖) : ℝ) • _ = u
  simp only [planeCollapse, ContinuousMap.coe_mk]
  rw [hv, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
  have : collapseGap u = 2 - ‖u‖ := max_eq_left (sub_nonneg.2 h.le)
  convert one_smul ℝ u using 2
  rw [this] at hg ⊢
  field_simp
  exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)

theorem planeCollapse_ne_northPole {u : ℂ} (h : ‖u‖ < 2) : planeCollapse u ≠ northPole := by
  intro he
  have h2 : collapseVec u 2 = collapseVec 2 2 :=
    congrArg (fun p : S2 => (p : EuclideanSpace ℝ (Fin 3)) 2) he
  have := (collapseVec_two_of_lt h).1
  rw [h2] at this
  simp [collapseVec, collapseGap] at this

/-- In the open disc the collapse is one to one, and takes values found nowhere else. -/
theorem eq_of_planeCollapse_eq {u v : ℂ} (hu : ‖u‖ < 2) (h : planeCollapse v = planeCollapse u) :
    v = u := by
  have hv : ‖v‖ < 2 := lt_of_not_ge fun hv =>
    planeCollapse_ne_northPole hu (h.symm.trans (planeCollapse_of_two_le hv))
  rw [← collapseInv_planeCollapse hv, h, collapseInv_planeCollapse hu]

theorem contMDiffAt_planeCollapse {u : ℂ} (h0 : u ≠ 0) (h : ‖u‖ < 2) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeCollapse u := by
  let w : ℂ → EuclideanSpace ℝ (Fin 3) := fun v =>
    !₂[2 * (2 - ‖v‖) * v.re, 2 * (2 - ‖v‖) * v.im, ‖v‖ ^ 2 - (2 - ‖v‖) ^ 2]
  have hw : ContDiffAt ℝ ∞ w u := by
    have hn : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖) u := contDiffAt_norm ℝ h0
    have hre : ContDiffAt ℝ ∞ (fun v : ℂ => v.re) u := Complex.reCLM.contDiff.contDiffAt
    have him : ContDiffAt ℝ ∞ (fun v : ℂ => v.im) u := Complex.imCLM.contDiff.contDiffAt
    refine (PiLp.contDiff_toLp).contDiffAt.comp u (contDiffAt_pi.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hev : ∀ᶠ v in 𝓝 u, w v ≠ 0 ∧ planeCollapse v = Schoenflies.sphereRetraction 2 (w v) := by
    filter_upwards [(isOpen_ne.inter (isOpen_ball (x := (0 : ℂ)) (ε := 2))).mem_nhds
      (show u ∈ {v : ℂ | v ≠ 0} ∩ ball 0 2 from ⟨h0, mem_ball_zero_iff.2 h⟩)] with v hv0
    have hv := hv0.2
    rw [mem_ball_zero_iff] at hv
    have hg : collapseGap v = 2 - ‖v‖ := max_eq_left (sub_nonneg.2 hv.le)
    have hd := denom_pos v
    have e : collapseVec v = (‖v‖ ^ 2 + collapseGap v ^ 2)⁻¹ • w v := by
      simp only [collapseVec, w, hg]
    have hnw : ‖w v‖ = ‖v‖ ^ 2 + collapseGap v ^ 2 := by
      have := norm_collapseVec v
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_eq_one₀ hd.ne'] at this
      exact this.symm
    have hne : w v ≠ 0 := norm_ne_zero_iff.1 (hnw ▸ hd.ne')
    refine ⟨hne, Subtype.ext ?_⟩
    rw [Schoenflies.coe_sphereRetraction hne, hnw, ← e]
    rfl
  have hu := hev.self_of_nhds
  exact (((Manifold.contMDiffAt_sphereRetraction hu.1).comp u hw.contMDiffAt)).congr_of_eventuallyEq
    (hev.mono fun v hv => hv.2)

theorem injective_mfderiv_planeCollapse {u : ℂ} (h0 : u ≠ 0) (h : ‖u‖ < 2) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeCollapse u) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hval : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) := contMDiff_coe_sphere
  set x := (planeCollapse u : EuclideanSpace ℝ (Fin 3)) with hx
  have hx2 : x 2 < 1 := (collapseVec_two_of_lt h).1
  have hv0 : (⟨x 0, x 1⟩ : ℂ) / ((1 - x 2 : ℝ) : ℂ) ≠ 0 := by
    rw [show (⟨x 0, x 1⟩ : ℂ) / ((1 - x 2 : ℝ) : ℂ) = (1 / collapseGap u) • u from
      (collapseVec_two_of_lt h).2]
    exact smul_ne_zero (one_div_ne_zero (collapseGap_pos h).ne') h0
  have hinv : DifferentiableAt ℝ collapseInv x := by
    have hp : ∀ i, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y i) x := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        ((1 - y 2)⁻¹ : ℝ) • ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)) x :=
      (((differentiableAt_const 1).sub (hp 2)).inv (by simp; linarith)).smul
        ((Complex.ofRealCLM.differentiableAt.comp x (hp 0)).add
          ((Complex.ofRealCLM.differentiableAt.comp x (hp 1)).mul_const _))
    have e : ∀ y : EuclideanSpace ℝ (Fin 3), ((1 - y 2)⁻¹ : ℝ) • ((y 0 : ℂ) + (y 1 : ℂ) *
        Complex.I) = (⟨y 0, y 1⟩ : ℂ) / ((1 - y 2 : ℝ) : ℂ) := fun y => by
      rw [← Complex.mk_eq_add_mul_I, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    rw [funext e] at h1
    exact ((differentiableAt_const (2 : ℝ)).mul (((differentiableAt_const (1 : ℝ)).add
      (h1.norm ℝ hv0)).inv (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne')).smul h1
  have hcomp : (collapseInv ∘ (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3))) ∘ planeCollapse
      =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with v hv
    exact collapseInv_planeCollapse (mem_ball_zero_iff.1 hv)
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) planeCollapse u :=
    (contMDiffAt_planeCollapse h0 h).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ)
      (collapseInv ∘ (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3))) (planeCollapse u) :=
    hinv.mdifferentiableAt.comp (planeCollapse u) ((hval _).mdifferentiableAt (by simp))
  intro a b hab
  have hc := mfderiv_comp u hd2 hd1
  rw [hcomp.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc a).trans ((congrArg _ hab).trans (DFunLike.congr_fun hc b).symm)

/-- An orientation of the sphere for which the collapse preserves orientation at the nonzero
points of the open disc. -/
theorem exists_collapseOrientation : ∃ o : Manifold.Orientation (𝓡 2) S2,
    ∀ u : ℂ, u ≠ 0 → ‖u‖ < 2 → planeOrientation.PreservesAt o planeCollapse u := by
  have hset : {u : ℂ | 0 < ‖u - 0‖ ∧ ‖u - 0‖ < 2} = {u : ℂ | u ≠ 0} ∩ ball 0 2 := by
    ext u; simp
  have hU : IsOpen ({u : ℂ | u ≠ 0} ∩ ball (0 : ℂ) 2) := isOpen_ne.inter isOpen_ball
  have hc : IsPreconnected ({u : ℂ | u ≠ 0} ∩ ball (0 : ℂ) 2) := by
    have he : {u : ℂ | u ≠ 0} ∩ ball (0 : ℂ) 2 =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 2 ×ˢ univ) := by
      ext u
      constructor
      · rintro ⟨hu0, hu⟩
        exact ⟨(‖u‖, u.arg), ⟨⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩, trivial⟩,
          Complex.norm_mul_exp_arg_mul_I u⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, -⟩, rfl⟩
        refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') (Complex.exp_ne_zero _), ?_⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg ha.le]
        exact ha'
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) 1 planeCollapse ({u : ℂ | u ≠ 0} ∩ ball 0 2) :=
    fun u hu => ((contMDiffAt_planeCollapse hu.1 (mem_ball_zero_iff.1 hu.2)).of_le
      (by simp)).contMDiffWithinAt
  have hbij : ∀ u ∈ {u : ℂ | u ≠ 0} ∩ ball (0 : ℂ) 2,
      Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeCollapse u) := fun u hu => by
    have hi := injective_mfderiv_planeCollapse hu.1 (mem_ball_zero_iff.1 hu.2)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeCollapse u).toLinearMap)
      (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1 hi⟩
  have h1 : (1 : ℂ) ∈ {u : ℂ | u ≠ 0} ∩ ball (0 : ℂ) 2 := ⟨one_ne_zero, by simp⟩
  rcases Manifold.Orientation.preservesAt_or_neg planeOrientation (Manifold.sphereOrientation 2)
    (hbij 1 h1) with h | h
  · exact ⟨_, fun u h0 hu => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      hU hc hf hbij h1 h ⟨h0, mem_ball_zero_iff.2 hu⟩⟩
  · exact ⟨_, fun u h0 hu => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      hU hc hf hbij h1 h ⟨h0, mem_ball_zero_iff.2 hu⟩⟩

end Lasagna

end
