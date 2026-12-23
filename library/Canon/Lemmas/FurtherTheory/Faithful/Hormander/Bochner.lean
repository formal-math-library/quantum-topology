import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Adjoint
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Gradient

/-!
# Bochner's field

For a field `W` of type `(1, 0)` and a section `h` with values in a power of a positive line bundle
the vectors `∂̄_W W + h̄ W`, scaled by the weight of the line bundle, do not depend on the chart. By
Bochner's identity the divergence of this field compares the square norms of `∂̄* W` and of `W`.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.bochnerField`: the field.

## Main results

* `FurtherTheory.Faithful.PositiveLine.IsField.bochnerField`: it is a field on the manifold.
-/

open MeasureTheory Set Matrix
open scoped Manifold ContDiff Topology ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} {k : ℕ}

variable (L k) in
/-- The field `∂̄_W W + h̄ W`, scaled by the weight of the line bundle. -/
def bochnerField (W : M → (Fin m → ℂ) → Fin m → ℂ) (h : P → ℂ) (x : M) (z : Fin m → ℂ) :
    Fin m → ℂ :=
  (Real.exp (-(k * L.weight x z)) : ℂ) •
    (dBar (W x z) (W x) z + conj (L.coeff k h x z) • W x z)

variable {W : M → (Fin m → ℂ) → Fin m → ℂ} {h : P → ℂ}

/-- Bochner's field does not depend on the charts. -/
theorem IsField.bochnerField (hW : L.IsField k W) (hh : h ∈ L.smoothSections k) :
    L.IsField 0 (L.bochnerField k W h) where
  contDiffOn x z hz := by
    have hz' := (L.chart x).open_target.mem_nhds hz
    have hWz := (hW.contDiffOn x).contDiffAt hz'
    have h1 : ContDiffAt ℝ ∞ (fun z => (Real.exp (-(k * L.weight x z)) : ℂ)) z :=
      contDiffAt_ofReal_comp (contDiffAt_const.mul
        ((L.contDiffOn_weight x).contDiffAt hz')).neg.exp
    exact (h1.smul ((contDiffAt_dBar_self hWz).add
      ((contDiffAt_conj ((hh.2 x).contDiffAt hz')).smul hWz))).contDiffWithinAt
  change {x y G} hGd hG {z} hz := by
    have hU := ((L.chart x).symm.trans (L.chart y)).open_source
    have hUz := hU.mem_nhds hz
    have hg0 : ∀ w ∈ ((L.chart x).symm.trans (L.chart y)).source, G w ^ k ≠ 0 :=
      fun w hw => pow_ne_zero k (frame_change_ne_zero hG hw)
    have hτ := differentiableAt_change hz
    set τ := L.chart y ∘ (L.chart x).symm with hτdef
    have hy : τ z ∈ (L.chart y).target := (L.chart y).map_source hz.2
    have hWy : DifferentiableAt ℝ (W y) (τ z) :=
      ((hW.contDiffOn y).contDiffAt
        ((L.chart y).open_target.mem_nhds hy)).differentiableAt (by simp)
    have hWx : DifferentiableAt ℝ (W x) z := ((hW.contDiffOn x).contDiffAt
      ((L.chart x).open_target.mem_nhds hz.1)).differentiableAt (by simp)
    -- the coordinates of `W` in the two charts differ by the holomorphic family `A` of linear maps
    let A : (Fin m → ℂ) → (Fin m → ℂ) →L[ℂ] Fin m → ℂ := fun w => (G w ^ k)⁻¹ • fderiv ℂ τ w
    have hA : DifferentiableAt ℂ A z :=
      (((hGd.differentiableAt hUz).fun_pow k).fun_inv (hg0 z hz)).fun_smul
        ((StableMappingClass.Moduli.differentiableOn_fderiv hU
          (L.differentiableOn_change x y)).differentiableAt hUz)
    have hWA : ∀ w ∈ ((L.chart x).symm.trans (L.chart y)).source, W y (τ w) = A w (W x w) :=
      fun w hw => by
        rw [_root_.smul_apply, hW.change hGd hG hw, inv_smul_smul₀ (hg0 w hw)]
        rfl
    have hX : dBar (W y (τ z)) (W y) (τ z) = conj (G z ^ k)⁻¹ • A z (dBar (W x z) (W x) z) := by
      have h1 : W y (τ z) = fderiv ℂ τ z ((G z ^ k)⁻¹ • W x z) := by
        rw [hWA z hz, map_smul]
        rfl
      conv_lhs => rw [h1]
      rw [dBar, ← wirtinger_comp hWy hτ, wirtinger_congr (f' := fun w => A w (W x w))
        (by filter_upwards [hUz] with w hw using hWA w hw), ← dBar, dBar_clm_apply hA hWx,
        dBar_smul, map_smul]
    have hc : L.coeff k h y (τ z) = (G z ^ k)⁻¹ * L.coeff k h x z := by
      rw [coeff_eq k hG h hz, inv_mul_cancel_left₀ (hg0 z hz)]
      rfl
    have he : (Real.exp (-(k * L.weight x z)) : ℂ) = Real.exp (-(k * L.weight y (τ z))) *
        (conj (G z ^ k)⁻¹ * (G z ^ k)⁻¹) := by
      have h2 : (Real.exp (-(k * L.weight y (τ z))) : ℂ) = _ := exp_weight_eq k hG hz
      rw [h2, map_inv₀, mul_comm (conj _)⁻¹, mul_assoc, mul_mul_mul_comm,
        mul_inv_cancel₀ (hg0 z hz), mul_inv_cancel₀ ((map_ne_zero _).2 (hg0 z hz)), mul_one,
        mul_one]
    change fderiv ℂ τ z (L.bochnerField k W h x z) = G z ^ 0 • L.bochnerField k W h y (τ z)
    rw [PositiveLine.bochnerField, PositiveLine.bochnerField, hX, hWA z hz, hc, he, map_smul,
      map_add, map_smul, map_mul, pow_zero]
    simp only [A, _root_.smul_apply]
    module

end FurtherTheory.Faithful.PositiveLine
