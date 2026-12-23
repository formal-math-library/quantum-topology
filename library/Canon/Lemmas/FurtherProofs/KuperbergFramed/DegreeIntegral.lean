/-
The three-form of a map of three-space into the endomorphisms which factors through three-space.
-/
import Canon.Lemmas.Analysis.JacobianDegree
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.EndIntegral
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy

/-!
# The three-form of a map which factors through three-space

Let `T` be a smooth map of three-space into the invertible endomorphisms which is one off the unit
ball, and `F` a smooth map of an open set to three-space with large values off a compact set.
The integral of the three-form `tr (a ∧ a ∧ a)` of `T ∘ F` is that of `T` times the signed count
of the preimages of zero under `F`.

## Main results

* `FurtherProofs.KuperbergFramed.contDiff_composeOn`: the composite, one elsewhere, is smooth.
* `FurtherProofs.KuperbergFramed.integral_cubeTraceForm_composeOn`: the integral.
-/

open Set Filter Module Manifold Manifold3.KKT MeasureTheory Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

open Classical in
/-- The composite of `T` and the map `F` of an open set, with one value elsewhere. -/
def composeOn {Y : Type*} (y₀ : Y) (U : Set VecThree) (F : VecThree → VecThree)
    (T : VecThree → Y) (x : VecThree) : Y :=
  if x ∈ U then T (F x) else y₀

variable {U K : Set VecThree} {F : VecThree → VecThree} {T : VecThree → EndThree} {r : ℝ}
  {Y : Type*} {y₀ : Y} {S : VecThree → Y}

/-- Off the compact set the composite has the one value. -/
theorem composeOn_eq (hS : ∀ y, r ≤ ‖y‖ → S y = y₀) (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    {x : VecThree} (hx : x ∉ K) : composeOn y₀ U F S x = y₀ := by
  unfold composeOn
  split_ifs with h
  · exact hS _ (hbig x h hx)
  · rfl

/-- In the open set the composite is the composite. -/
theorem composeOn_eventuallyEq (hU : IsOpen U) {x : VecThree} (hx : x ∈ U) :
    composeOn y₀ U F S =ᶠ[𝓝 x] S ∘ F := by
  filter_upwards [hU.mem_nhds hx] with z hz
  exact if_pos hz

/-- **The composite, with one value elsewhere, is smooth.** -/
theorem contDiff_composeOn [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) (hS : ContDiff ℝ ∞ S)
    (hS1 : ∀ y, r ≤ ‖y‖ → S y = y₀) (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖) :
    ContDiff ℝ ∞ (composeOn y₀ U F S) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hS.contDiffAt.comp x (hF.contDiffAt (hU.mem_nhds hx))).congr_of_eventuallyEq
      (composeOn_eventuallyEq hU hx)
  · refine (contDiffAt_const (c := y₀)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKU h)] with z hz
    exact composeOn_eq hS1 hbig hz

/-- The three-form of a smooth map on the standard basis is smooth. -/
theorem contDiff_cubeTraceForm (hT : ContDiff ℝ ∞ T) (hdet : ∀ y, 0 < (T y).det) :
    ContDiff ℝ ∞ fun y => cubeTraceForm T y fun i => EuclideanSpace.single i 1 := by
  have hi : ContDiff ℝ ∞ fun y => Ring.inverse (T y) := contDiff_iff_contDiffAt.2 fun y => by
    obtain ⟨u, hu⟩ := isUnit_of_det_pos (hdet y)
    exact (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (T y)).comp y
      hT.contDiffAt
  have hd : ∀ v : VecThree, ContDiff ℝ ∞ fun y => fderiv ℝ T y v := fun v =>
    (hT.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hm : ∀ v : VecThree, ContDiff ℝ ∞ fun y => maurerCartan T y v := fun v => by
    have h : (fun y => maurerCartan T y v) = fun y => Ring.inverse (T y) * fderiv ℝ T y v :=
      funext fun y => (maurerCartan_apply T y v).trans (congrArg (Ring.inverse (T y) * ·)
        (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := T) (x := y)) v))
    rw [h]
    exact hi.clm_comp (hd v)
  have h : (fun y => cubeTraceForm T y fun i => EuclideanSpace.single i 1) = fun y =>
      ∑ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) *
        traceThree (maurerCartan T y (EuclideanSpace.single (e 0) 1) *
          maurerCartan T y (EuclideanSpace.single (e 1) 1) *
            maurerCartan T y (EuclideanSpace.single (e 2) 1)) :=
    funext fun y => cubeTraceForm_apply T y _
  rw [h]
  refine ContDiff.sum fun e _ => contDiff_const.mul (traceThree.contDiff.comp ?_)
  exact ((hm _).clm_comp (hm _)).clm_comp (hm _)

/-- A form of top degree on the image of a basis. -/
theorem apply_comp_eq_det_mul (α : VecThree [⋀^Fin 3]→L[ℝ] ℝ) (L : VecThree →L[ℝ] VecThree) :
    (α fun i => L (EuclideanSpace.single i 1)) =
      L.det * α fun i => EuclideanSpace.single i 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h1 : ∀ v, α v = α b * b.det v := fun v => by
    simpa using DFunLike.congr_fun (α.toAlternatingMap.eq_smul_basis_det b) v
  have hb : (b : Fin 3 → VecThree) = fun i => EuclideanSpace.single i 1 := funext fun i => by
    simp [b]
  have h2 : (fun i => L (EuclideanSpace.single i 1)) = (L : VecThree →ₗ[ℝ] VecThree) ∘ b := by
    rw [hb]
    rfl
  rw [h1, h2, Basis.det_comp, Basis.det_self, mul_one, hb, mul_comm]

/-- The three-form of the composite is the density of the degree. -/
theorem cubeTraceForm_composeOn (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hT : ContDiff ℝ ∞ T)
    (hK : IsCompact K) (hKU : K ⊆ U) (hT1 : ∀ y, r ≤ ‖y‖ → T y = 1)
    (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖) (x : VecThree) :
    (cubeTraceForm (composeOn 1 U F T) x fun i => EuclideanSpace.single i 1) =
      Degree.density U F (fun y => cubeTraceForm T y fun i => EuclideanSpace.single i 1) x := by
  by_cases hx : x ∈ U
  · have hFx : DifferentiableAt ℝ F x := (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have h1 := cubeTraceForm_comp (M := VecThree) (g := T) (f := F) (z := x)
      (hT.contMDiff.mdifferentiableAt (by simp)) hFx.mdifferentiableAt
      fun i => EuclideanSpace.single i 1
    rw [cubeTraceForm_congr (composeOn_eventuallyEq hU hx), ← h1, Degree.density,
      indicator_of_mem hx]
    refine Eq.trans ?_ (apply_comp_eq_det_mul (cubeTraceForm T (F x)) (fderiv ℝ F x))
    exact congrArg (cubeTraceForm T (F x)) (funext fun i =>
      DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := F) (x := x)) _)
  · rw [Degree.density, indicator_of_notMem hx, cubeTraceForm_eventually_one (by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKU h)] with z hz
      exact composeOn_eq hT1 hbig hz)]
    rfl

/-- **The integral of the three-form of the composite** is the signed count of the preimages of
zero times that of the map. -/
theorem integral_cubeTraceForm_composeOn (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hT : ContDiff ℝ ∞ T) (hdet : ∀ y, 0 < (T y).det) (hK : IsCompact K) (hKU : K ⊆ U)
    (hT1 : ∀ y, 1 ≤ ‖y‖ → T y = 1) (hbig : ∀ x ∈ U, x ∉ K → 4 ≤ ‖F x‖)
    (hreg : ∀ x ∈ U, F x = 0 → (fderiv ℝ F x).det ≠ 0) :
    (∫ x, cubeTraceForm (composeOn 1 U F T) x fun i => EuclideanSpace.single i 1) =
      ((∑ᶠ x ∈ K ∩ F ⁻¹' {0}, (SignType.sign (fderiv ℝ F x).det : ℤ) : ℤ) : ℝ) *
        ∫ y, cubeTraceForm T y fun i => EuclideanSpace.single i 1 := by
  have h4 : ∀ y : VecThree, 4 ≤ ‖y‖ → T y = 1 := fun y hy => hT1 y (by linarith)
  obtain ⟨φ, hφ, hφs, hφ0, hφN⟩ := Degree.exists_bump_sum_sign (μ := volume) hU hK hKU hF hbig
    (y₀ := 0) (mem_ball_self (by norm_num)) fun x hx => hreg x (hKU hx.1) hx.2
  have hsupp : tsupport (fun y => cubeTraceForm T y fun i => EuclideanSpace.single i 1) ⊆
      closedBall 0 1 := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hy1
    have h0 : cubeTraceForm T y = 0 := cubeTraceForm_eventually_one (by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy1] with z hz
      exact hT1 z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
    exact hy (congrArg (fun α => α fun i => EuclideanSpace.single i 1) h0)
  have h := Degree.integral_density_mul_integral (μ := volume) hU hK hKU hF hbig
    (contDiff_cubeTraceForm hT hdet) hφ hsupp (σ := 1) (by simpa using hφs) (by norm_num)
  rw [hφN] at h
  simp only [cubeTraceForm_composeOn hU hF hT hK hKU h4 hbig]
  refine mul_right_cancel₀ hφ0.ne' ?_
  linarith

end FurtherProofs.KuperbergFramed

end
