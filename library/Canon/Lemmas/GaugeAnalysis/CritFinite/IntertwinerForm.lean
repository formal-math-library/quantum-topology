/-
The gauged form of a carried connection on a patch, from that of the connection.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Patch
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Mathlib.Tactic.NoncommRing

/-!
# The carried form in the frames of a patch

If an isomorphism of bundles carries one connection to another and its components in two fields of
frames on a patch are `v`, the second form in its frames is the gauge transform of the first form
in its frames by `star v`.

## Main results

* `GaugeAnalysis.Patch.gaugedForm_of_carries`.
* `GaugeAnalysis.Patch.gaugedForm_of_carries_of_eqOn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Gauge.RadialGauge
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {P Q : BifoldBundle A} {B B' : FrameOneForm A}

/-- The algebra of the carried form. -/
theorem carried_algebra {R : Type*} [Ring R] {u du w dw T dT su sw sT α α' : R}
    (huu : u * su = 1) (hTT : T * sT = 1)
    (hc : α' * T = T * α - dT) :
    sw * α' * w + sw * dw =
      sw * T * u * (su * α * u + su * du) * (su * sT * w) +
        sw * T * u * (-(su * du * su) * sT * w + su * -(sT * dT * sT) * w + su * sT * dw) := by
  have h1 : α' = T * α * sT - dT * sT :=
    calc α' = α' * (T * sT) := by rw [hTT, mul_one]
      _ = (α' * T) * sT := (mul_assoc _ _ _).symm
      _ = T * α * sT - dT * sT := by rw [hc, sub_mul]
  subst h1
  have k1 : ∀ z, u * (su * z) = z := fun z => by rw [← mul_assoc, huu, one_mul]
  have k2 : ∀ z, T * (sT * z) = z := fun z => by rw [← mul_assoc, hTT, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_assoc, k1, k2]
  abel

namespace Patch

variable (a : Patch A) {u w : Coord 3 → End3}

/-- **The gauged form of a carried connection.** -/
theorem gaugedForm_of_carries {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ)
    (hc : Carries τ B B') (hu : ContDiffOn ℝ ∞ u (cube 3 1))
    (huR : ∀ y ∈ cube 3 1, IsRotation (u y)) (hw : ContDiffOn ℝ ∞ w (cube 3 1))
    (μ : Fin 3) {x : Coord 3} (hx : x ∈ cube 3 1) :
    a.gaugedForm B' w μ x =
      transformed (fun y => star (star (w y) * τ a.index (a.toFun y) * u y))
        (a.gaugedForm B u μ) (EuclideanSpace.single μ 1) x := by
  set e : Coord 3 := EuclideanSpace.single μ 1
  have ho := isOpen_cube (n := 3) 1
  have hxs := a.cube_subset le_rfl hx
  have hdom : ∀ y ∈ cube 3 1, a.toFun y ∈ A.domain a.index := fun y hy =>
    (a.mapsTo (a.cube_subset le_rfl hy)).1
  have hdu : DifferentiableAt ℝ u x := (hu.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)
  have hdw : DifferentiableAt ℝ w x := (hw.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)
  have hdf : DifferentiableAt ℝ a.toFun x := (a.contDiffOn_toFun.differentiableOn (by simp)
    ).differentiableAt (a.isOpen_source.mem_nhds hxs)
  have hdτ : DifferentiableAt ℝ (τ a.index) (a.toFun x) := ((hτ.1 a.index).differentiableOn
    (by simp)).differentiableAt ((A.isOpen_domain a.index).mem_nhds (hdom x hx))
  set T : Coord 3 → End3 := fun y => τ a.index (a.toFun y)
  have hdT : DifferentiableAt ℝ T x := hdτ.comp x hdf
  have hTR : ∀ y ∈ cube 3 1, IsRotation (T y) := fun y hy => hτ.2.1 a.index _ (hdom y hy)
  have hcar : a.pullForm B' μ x * T x = T x * a.pullForm B μ x - fderiv ℝ T x e := by
    have hT : fderiv ℝ T x e =
        ∑ ν, fderiv ℝ a.toFun x e ν • pderiv ν (τ a.index) (a.toFun x) := by
      rw [show T = τ a.index ∘ a.toFun from rfl, fderiv_comp x hdτ hdf,
        ContinuousLinearMap.comp_apply]
      conv_lhs => rw [show fderiv ℝ a.toFun x e =
        ∑ ν, fderiv ℝ a.toFun x e ν • EuclideanSpace.single ν (1 : ℝ) by
          ext i; simp [Pi.single_apply]]
      simp [map_sum, pderiv]
    rw [hT]
    simp only [pullForm, formPotential_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hc a.index _ (hdom x hx) ν]
    exact smul_sub _ _ _
  have hsu := fderiv_star_apply_of_unitary ho hdu
    (fun y hy => mem_unitary_of_isRotation (huR y hy)) hx e
  have hsT := fderiv_star_apply_of_unitary ho hdT
    (fun y hy => mem_unitary_of_isRotation (hTR y hy)) hx e
  have hprod : (fun y => star (star (w y) * τ a.index (a.toFun y) * u y)) =
      fun y => star (u y) * star (T y) * w y := by
    funext y
    simp [T, mul_assoc]
  rw [hprod]
  simp only [transformed, gaugedForm, star_mul, star_star]
  rw [fderiv_mul_apply (hdu.star.fun_mul hdT.star) hdw, fderiv_mul_apply hdu.star hdT.star, hsu,
    hsT]
  refine (carried_algebra (du := fderiv ℝ u x e) (mul_star_of_isRotation (huR x hx))
    (mul_star_of_isRotation (hTR x hx)) hcar).trans ?_
  simp only [mul_add, add_mul, mul_assoc]
  abel

/-- The same through any field that agrees with the components of the isomorphism near the
point. -/
theorem gaugedForm_of_carries_of_eqOn {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ)
    (hc : Carries τ B B') (hu : ContDiffOn ℝ ∞ u (cube 3 1))
    (huR : ∀ y ∈ cube 3 1, IsRotation (u y)) (hw : ContDiffOn ℝ ∞ w (cube 3 1))
    {U : Set (Coord 3)} (hU : IsOpen U)
    (hU1 : U ⊆ cube 3 1) {v : Coord 3 → End3}
    (hv : ∀ y ∈ U, star (w y) * τ a.index (a.toFun y) * u y = v y) (μ : Fin 3) {x : Coord 3}
    (hx : x ∈ U) :
    a.gaugedForm B' w μ x = transformed (fun y => star (v y))
      (a.gaugedForm B u μ) (EuclideanSpace.single μ 1) x := by
  rw [a.gaugedForm_of_carries hτ hc hu huR hw μ (hU1 hx)]
  have he : (fun y => star (star (w y) * τ a.index (a.toFun y) * u y)) =ᶠ[𝓝 x]
      fun y => star (v y) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => congrArg star (hv y hy)
  simp only [transformed, he.fderiv_eq, he.eq_of_nhds]

end Patch

end GaugeAnalysis

end
