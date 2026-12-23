/-
The disc coordinate and the angle of a tube in Euclidean 3-space, as smooth functions.
-/
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Coordinates of a tube in `ℝ³`

A tube `T` around a link in `ℝ³ = EuclideanSpace ℝ (Fin 3)` parametrizes an open neighbourhood
of each component by `ℝ × ℂ`.  This file makes the disc coordinate `w` of the point `T i (t, w)`
a function on `ℝ³` and shows that it is smooth on the image of the parametrization, with the
expected differential; the same is done for the angle `arg w`, which has smooth local branches
away from the core.

## Main definitions

* `Knot.Tube.discCoordE T i`: the function on `ℝ³` that is `w` at `T i (t, w)` and `0` off the
  image of `T i`.

## Main results

* `Knot.Tube.isOpen_range`, `Knot.Tube.isOpen_image_prod`: the image of `T i`, and the image of
  the points with disc coordinate in an open set, are open.
* `Knot.Tube.contDiffOn_discCoordE`: the disc coordinate is smooth on the image of `T i`.
* `Knot.Tube.fderiv_discCoordE_apply`: its differential at `T i p` sends the image of a vector
  `v` under the differential of `T i` to the disc component of `v`.
* `Complex.exists_contDiffOn_arg_branch`: near a point `w₀ ≠ 0` the argument has a smooth branch
  `A`, with `A w - arg w` an integer multiple of `2π` and differential `v ↦ im (v / w)`.
* `Knot.Tube.exists_contDiffOn_arg_discCoordE`: near a point of the image of `T i` off the core
  the angle of the disc coordinate has a smooth branch, with the expected differential, which
  does not vanish.
* `Knot.Tube.isCompact_image_prod`: the image of the points with disc coordinate in a compact
  set is compact.
* `Knot.Tube.coe_two_mul_int_mul_eq`: passing from a branch of the angle to classes modulo
  `4π`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Complex

/-- **A smooth branch of the argument.**  Near a complex number `w₀ ≠ 0` there is a smooth real
function `A` that differs from the argument by integer multiples of `2π` and whose differential
at `w` is `v ↦ im (v / w)`. -/
theorem exists_contDiffOn_arg_branch {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ (V : Set ℂ) (A : ℂ → ℝ), IsOpen V ∧ w₀ ∈ V ∧ (∀ w ∈ V, w ≠ 0) ∧ ContDiffOn ℝ ∞ A V ∧
      (∀ w ∈ V, ∃ k : ℤ, A w - arg w = 2 * Real.pi * k) ∧
      ∀ w ∈ V, ∀ v : ℂ, fderiv ℝ A w v = (v / w).im := by
  set V : Set ℂ := {w | w / w₀ ∈ slitPlane} with hV
  have hVopen : IsOpen V :=
    isOpen_slitPlane.preimage (continuous_id.div_const w₀)
  have hne : ∀ w ∈ V, w ≠ 0 := by
    intro w hw h0
    rw [hV, mem_ofPred_eq, h0, zero_div] at hw
    exact slitPlane_ne_zero hw rfl
  have hlog : ∀ w ∈ V, HasFDerivAt (fun z : ℂ => (log (z / w₀)).im)
      (imCLM.comp ((w⁻¹ : ℂ) • (1 : ℂ →L[ℝ] ℂ))) w := by
    intro w hw
    have h1 : HasDerivAt (fun z : ℂ => log (z / w₀)) (w⁻¹) w := by
      have h2 : HasDerivAt (fun z : ℂ => z / w₀) (1 / w₀) w := (hasDerivAt_id w).div_const w₀
      have h3 := (hasDerivAt_log hw).comp w h2
      have h4 : (w / w₀)⁻¹ * (1 / w₀) = w⁻¹ := by
        field_simp
      rw [h4] at h3
      exact h3
    exact imCLM.hasFDerivAt.comp w h1.complexToReal_fderiv
  refine ⟨V, fun w => (log (w / w₀)).im + arg w₀, hVopen, ?_, hne, ?_, ?_, ?_⟩
  · rw [hV, mem_ofPred_eq, div_self hw₀]
    exact one_mem_slitPlane
  · refine ContDiffOn.add ?_ contDiffOn_const
    intro w hw
    have h0 : ContDiffAt ℝ ∞ log (w / w₀) :=
      (contDiffAt_log (n := ∞) hw).restrict_scalars ℝ
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => log (z / w₀)) w :=
      h0.comp w (contDiffAt_id.div_const w₀)
    exact (imCLM.contDiff.contDiffAt.comp w h1).contDiffWithinAt
  · intro w hw
    have hw0 := hne w hw
    have h1 : ((arg (w / w₀ * w₀) : ℝ) : Real.Angle) = arg (w / w₀) + arg w₀ :=
      arg_mul_coe_angle (div_ne_zero hw0 hw₀) hw₀
    rw [div_mul_cancel₀ w hw₀] at h1
    have h2 : (((log (w / w₀)).im + arg w₀ : ℝ) : Real.Angle) = (arg w : ℝ) := by
      rw [h1, log_im]
      rfl
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
  · intro w hw v
    have h1 : HasFDerivAt (fun z : ℂ => (log (z / w₀)).im + arg w₀)
        (imCLM.comp ((w⁻¹ : ℂ) • (1 : ℂ →L[ℝ] ℂ))) w := (hlog w hw).add_const _
    rw [h1.fderiv]
    simp [div_eq_mul_inv, mul_comm]

end Complex

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The image of a parametrization of a tube is open. -/
theorem isOpen_range (T : Tube L) (i : Fin n) : IsOpen (range (T i)) :=
  (T.isOpenMap i).isOpen_range

/-- The disc coordinate of a tube in `ℝ³`, as a function on `ℝ³`: it is `w` at the point
`T i (t, w)` and `0` off the image of `T i`. -/
noncomputable def discCoordE (T : Tube L) (i : Fin n) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  open Classical in if h : x ∈ range (T i) then T.discCoord i ⟨x, h⟩ else 0

/-- The disc coordinate of the point `T i (t, w)` is `w`. -/
@[simp]
theorem discCoordE_apply (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.discCoordE i (T i (t, w)) = w := by
  have h : T i (t, w) ∈ range (T i) := mem_range_self _
  rw [discCoordE, dif_pos h]
  exact T.discCoord_rangeMap i (t, w)

/-- The disc coordinate of the point `T i p` is the second component of `p`. -/
theorem discCoordE_apply' (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    T.discCoordE i (T i p) = p.2 := T.discCoordE_apply i p.1 p.2

/-- The image under a parametrization of a tube of the points with disc coordinate in an open
set is open. -/
theorem isOpen_image_prod (T : Tube L) (i : Fin n) {S : Set ℂ} (hS : IsOpen S) :
    IsOpen (T i '' (univ ×ˢ S)) :=
  T.isOpenMap i _ (isOpen_univ.prod hS)

/-- The disc coordinate of a tube in `ℝ³` is smooth on the image of the parametrization. -/
theorem contDiffOn_discCoordE (T : Tube L) (i : Fin n) :
    ContDiffOn ℝ ∞ (T.discCoordE i) (range (T i)) := by
  rintro _ ⟨p₀, rfl⟩
  obtain ⟨g, hg1, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self i) p₀) (T.mfderiv_self_bijective i p₀)
  have hg : ContDiffAt ℝ ∞ g (T i p₀) := contMDiffAt_iff_contDiffAt.1 hg2
  have h1 : ContDiffAt ℝ ∞ (fun x => (g x).2) (T i p₀) := contDiffAt_snd.comp _ hg
  refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hg3] with x hx
  rw [← T.discCoordE_apply' i (g x), hx]

/-- The differential of the disc coordinate of a tube in `ℝ³`: at the point `T i p` it sends the
image of a vector `v` under the differential of `T i` to the disc component of `v`. -/
theorem fderiv_discCoordE_apply (T : Tube L) (i : Fin n) (p v : ℝ × ℂ) :
    fderiv ℝ (T.discCoordE i) (T i p) (fderiv ℝ (T i) p v) = v.2 := by
  have hT : DifferentiableAt ℝ (T i) p :=
    ((T.contDiff_apply i).differentiable (by simp)) p
  have hW : DifferentiableAt ℝ (T.discCoordE i) (T i p) :=
    ((T.contDiffOn_discCoordE i).contDiffAt ((T.isOpen_range i).mem_nhds (mem_range_self p))
      ).differentiableAt (by simp)
  have h1 : (T.discCoordE i) ∘ (T i) = Prod.snd := funext fun q => T.discCoordE_apply' i q
  have h2 := fderiv_comp p hW hT
  rw [h1] at h2
  have h3 : fderiv ℝ (Prod.snd : ℝ × ℂ → ℂ) p = ContinuousLinearMap.snd ℝ ℝ ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.fderiv
  rw [h3] at h2
  have := congrArg (fun φ : ℝ × ℂ →L[ℝ] ℂ => φ v) h2
  simpa using this.symm

/-- The differential of the disc coordinate of a tube in `ℝ³` is onto at every point of the
image of the parametrization. -/
theorem exists_fderiv_discCoordE_eq (T : Tube L) (i : Fin n) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ range (T i)) (z : ℂ) :
    ∃ v : EuclideanSpace ℝ (Fin 3), fderiv ℝ (T.discCoordE i) x v = z := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨fderiv ℝ (T i) p (0, z), T.fderiv_discCoordE_apply i p (0, z)⟩

/-- The image under a parametrization of a tube of the points with disc coordinate in a compact
set is compact. -/
theorem isCompact_image_prod (T : Tube L) (i : Fin n) {S : Set ℂ} (hS : IsCompact S) :
    IsCompact (T i '' (univ ×ˢ S)) := by
  have h : T i '' (univ ×ˢ S) = T i '' (Icc 0 (2 * Real.pi) ×ˢ S) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t 0
      refine ⟨(t + k • (2 * Real.pi), w), ⟨⟨?_, ?_⟩, hw⟩, ?_⟩
      · simpa using hk.1
      · have := hk.2
        simp only [zero_add] at this
        exact this.le
      · rw [zsmul_eq_mul]
        exact T.apply_add_int_mul i t k w
    · exact image_mono (prod_mono (subset_univ _) Subset.rfl)
  rw [h]
  exact (isCompact_Icc.prod hS).image (T.continuous i)

/-- Two real numbers that differ by an integer multiple of `2π` give, after multiplication by
twice an integer, the same class modulo `4π`. -/
theorem coe_two_mul_int_mul_eq {a b : ℝ} {k : ℤ} (h : a - b = 2 * Real.pi * k) (σ : ℤ) :
    ((2 * σ * a : ℝ) : AddCircle (4 * Real.pi)) = ((2 * σ * b : ℝ) : AddCircle (4 * Real.pi)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨σ * k, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  linear_combination (-(2 : ℝ) * σ) * h

/-- **A smooth branch of the angle of a tube.**  Near a point `T i (t₀, w₀)` of a tube in `ℝ³`
off the core, `w₀ ≠ 0`, there is a smooth real function `α` that differs from the argument of
the disc coordinate by integer multiples of `2π`; its differential at `T i (t, w)` sends the
image of a vector `v` under the differential of `T i` to `im (v.2 / w)`, and it vanishes nowhere
on the domain of `α`. -/
theorem exists_contDiffOn_arg_discCoordE (T : Tube L) (i : Fin n) (t₀ : ℝ) {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (α : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U ∧
      T i (t₀, w₀) ∈ U ∧ U ⊆ T i '' (univ ×ˢ {w : ℂ | w ≠ 0}) ∧ ContDiffOn ℝ ∞ α U ∧
      (∀ x ∈ U, ∃ k : ℤ, α x - Complex.arg (T.discCoordE i x) = 2 * Real.pi * k) ∧
      (∀ (t : ℝ) (w : ℂ), T i (t, w) ∈ U → ∀ v : ℝ × ℂ,
        fderiv ℝ α (T i (t, w)) (fderiv ℝ (T i) (t, w) v) = (v.2 / w).im) ∧
      ∀ x ∈ U, fderiv ℝ α x ≠ 0 := by
  obtain ⟨V, A, hV, hw₀V, hVne, hA, hAarg, hAd⟩ := Complex.exists_contDiffOn_arg_branch hw₀
  have hU : IsOpen (T i '' (univ ×ˢ V)) := T.isOpen_image_prod i hV
  have hUr : T i '' (univ ×ˢ V) ⊆ range (T i) := image_subset_range _ _
  have hWV : ∀ x ∈ T i '' (univ ×ˢ V), T.discCoordE i x ∈ V := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    simpa using hw
  have key : ∀ (t : ℝ) (w : ℂ), T i (t, w) ∈ T i '' (univ ×ˢ V) → ∀ v : ℝ × ℂ,
      fderiv ℝ (fun x => A (T.discCoordE i x)) (T i (t, w)) (fderiv ℝ (T i) (t, w) v) =
        (v.2 / w).im := by
    intro t w htw v
    have hwV : w ∈ V := by simpa using hWV _ htw
    have hW : DifferentiableAt ℝ (T.discCoordE i) (T i (t, w)) :=
      ((T.contDiffOn_discCoordE i).contDiffAt ((T.isOpen_range i).mem_nhds (mem_range_self _))
        ).differentiableAt (by simp)
    have hAw : DifferentiableAt ℝ A (T.discCoordE i (T i (t, w))) := by
      rw [T.discCoordE_apply]
      exact (hA.contDiffAt (hV.mem_nhds hwV)).differentiableAt (by simp)
    have h1 : fderiv ℝ (fun x => A (T.discCoordE i x)) (T i (t, w)) =
        (fderiv ℝ A (T.discCoordE i (T i (t, w)))).comp (fderiv ℝ (T.discCoordE i) (T i (t, w))) :=
      fderiv_comp (T i (t, w)) hAw hW
    rw [h1, ContinuousLinearMap.comp_apply, T.fderiv_discCoordE_apply i (t, w) v,
      T.discCoordE_apply, hAd w hwV]
  refine ⟨T i '' (univ ×ˢ V), fun x => A (T.discCoordE i x), hU,
    ⟨(t₀, w₀), ⟨mem_univ _, hw₀V⟩, rfl⟩, image_mono (prod_mono Subset.rfl hVne), ?_, ?_, key, ?_⟩
  · exact hA.comp ((T.contDiffOn_discCoordE i).mono hUr) hWV
  · intro x hx
    exact hAarg _ (hWV x hx)
  · rintro _ ⟨⟨t, w⟩, hp, rfl⟩ h0
    have hw : w ≠ 0 := hVne w hp.2
    have h1 := key t w ⟨(t, w), hp, rfl⟩ (0, Complex.I * w)
    rw [h0] at h1
    simp [mul_div_assoc, div_self hw] at h1

end Knot.Tube
