/-
The metric of the product of a sphere, a circle and an interval in the coordinates of its charts.
-/
import Canon.Lemmas.Gauge.NahmPole.SphereCircle.Equations
import Canon.Lemmas.Gauge.NahmPole.SphereCircle.Space
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The coordinates of the standard charts

In a standard chart of the product of a sphere, a circle and an interval the metric is
`|dx|² / (K |x|²) + dy²`, with `x` in `ℝ³` without the origin.

## Main results

* `KapustinWitten.SphereCircle.IsStandardChart.gram_metric`: the metric.
* `KapustinWitten.SphereCircle.IsStandardChart.divCoeff_metric`: the coefficients of its divergence.
* `KapustinWitten.SphereCircle.IsStandardChart.isProductChart`: standard charts are product charts.
-/

open Set Filter Matrix
open FurtherTheory.IntervalProduct (tangential)
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KapustinWitten

/-- The coordinates of a chart restricted to an open set. -/
theorem domain_restr {W : Type*} [TopologicalSpace W]
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) {N : Set W} (hN : IsOpen N) :
    domain (φ.restr N) = domain φ ∩ param φ ⁻¹' N := by
  ext w
  simp [domain, param, OpenPartialHomeomorph.extend, hN.interior_eq, and_assoc]

/-- The normal coordinate of a boundary point is zero. -/
theorem coords_boundary {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {p : W} (hp : p ∈ φ.source)
    (hb : p ∈ (𝓡∂ 4).boundary W) : coords φ p 3 = 0 := by
  have hz := coords_mem_domain hp
  refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hz)
  rw [← param_mem_interior_iff hφ hz, param_coords hp] at h
  rw [← ModelWithCorners.compl_interior] at hb
  exact hb h

namespace SphereCircle

/-- The products of tangential coordinates. -/
theorem inner_tangential (z w : Coord) :
    ⟪tangential z, tangential w⟫ = (Fin.init z : Fin 3 → ℝ) ⬝ᵥ Fin.init w := by
  rw [dotProduct_comm]
  rfl

/-- The length of the tangential coordinates. -/
theorem norm_tangential (z : Coord) : ‖tangential z‖ = √(Fin.init z ⬝ᵥ Fin.init z) := by
  rw [← inner_tangential, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The product of a coordinate vector with the direction of the tangential coordinates. -/
theorem inner_direction (z : Coord) (μ : Fin 4) :
    ‖tangential z‖⁻¹ * ⟪‖tangential z‖⁻¹ • tangential z, tangential (Pi.single μ 1)⟫ =
      (Fin.init z ⬝ᵥ tangent μ) * (Fin.init z ⬝ᵥ Fin.init z)⁻¹ := by
  rw [real_inner_smul_left, inner_tangential, ← inner_tangential z z, real_inner_self_eq_norm_sq,
    ← mul_assoc, ← mul_inv, ← pow_two, mul_comm]

namespace IsStandardChart

variable {φ : OpenPartialHomeomorph Space (EuclideanHalfSpace 4)} {s : ℝ} {z : Coord}
  (h : IsStandardChart s φ)

include h

/-- The restriction of a standard chart to an open set is one. -/
theorem restr {N : Set Space} (hN : IsOpen N) : IsStandardChart s (φ.restr N) := by
  have hdom : domain (φ.restr N) ⊆ domain φ := (domain_restr φ hN).subset.trans inter_subset_left
  exact {
    mem := restr_mem_maximalAtlas _ h.mem hN
    sign := h.sign
    ne_zero z hz := h.ne_zero z (hdom hz)
    lt_one z hz := h.lt_one z (hdom hz)
    point_param z hz := h.point_param z (hdom hz)
    phase_param z hz := h.phase_param z (hdom hz)
    height_param z hz := h.height_param z (hdom hz) }

/-- The tangential coordinates do not vanish. -/
theorem dotProduct_pos (hz : z ∈ domain φ) : 0 < (Fin.init z : Fin 3 → ℝ) ⬝ᵥ Fin.init z := by
  rw [← inner_tangential]
  exact real_inner_self_pos.2 (h.ne_zero z hz)

variable {K : ℝ} (hK : 0 < K)

/-- **The metric in a standard chart** is `|dx|² / (K |x|²) + dy²`. -/
theorem gram_metric (hz : z ∈ domain φ) : gram (metric K hK) φ z =
    diagonal ![(√(K * (Fin.init z ⬝ᵥ Fin.init z)))⁻¹ ^ 2,
      (√(K * (Fin.init z ⬝ᵥ Fin.init z)))⁻¹ ^ 2,
      (√(K * (Fin.init z ⬝ᵥ Fin.init z)))⁻¹ ^ 2, 1] := by
  rw [inv_pow, Real.sq_sqrt (mul_pos hK (h.dotProduct_pos hz)).le, mul_inv]
  ext μ ν
  rw [h.gram_eq hK hz, ← real_inner_self_eq_norm_sq, inner_tangential, inner_tangential]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.init, dotProduct, Fin.sum_univ_three]

/-- Standard charts are product charts. -/
theorem isProductChart : IsProductChart (metric K hK) φ := by
  refine ⟨h.mem, fun z hz => ?_, fun z hz z' hz' he => ?_⟩
  · rw [h.gram_metric hK hz]
    exact ⟨by simp, fun a => diagonal_apply_ne _ (Fin.castSucc_lt_last a).ne⟩
  · rw [h.gram_metric hK hz, h.gram_metric hK hz', he]

/-- The coefficients of the divergence in a standard chart. -/
theorem divCoeff_metric (hz : z ∈ domain φ) :
    divCoeff (gram (metric K hK) φ) (domain φ) z =
      ![-(K * Fin.init z 0), -(K * Fin.init z 1), -(K * Fin.init z 2), 0] := by
  let r : Coord → ℝ := fun w => (√(K * (Fin.init w ⬝ᵥ Fin.init w)))⁻¹
  have hx := h.dotProduct_pos hz
  have hpos : ∀ w ∈ domain φ, 0 < r w := fun w hw =>
    inv_pos.2 (Real.sqrt_pos.2 (mul_pos hK (h.dotProduct_pos hw)))
  have hr : ∀ μ, HasLineDerivAt ℝ r (-(r z * ((Fin.init z ⬝ᵥ tangent μ) *
      (Fin.init z ⬝ᵥ Fin.init z)⁻¹))) z (Pi.single μ 1) := fun μ => hasDerivAt_scale hK hx _
  have hd : DifferentiableAt ℝ r z := by
    have h1 : DifferentiableAt ℝ (fun w : Coord => K * (Fin.init w ⬝ᵥ Fin.init w)) z := by
      simp only [dotProduct, Fin.init]
      fun_prop
    exact (h1.sqrt (mul_pos hK hx).ne').inv (Real.sqrt_pos.2 (mul_pos hK hx)).ne'
  have hval : ∀ μ ν, ∀ w ∈ domain φ,
      √(gram (metric K hK) φ w).det * (gram (metric K hK) φ w)⁻¹ μ ν =
        if μ = ν then if μ = 3 then r w ^ 3 else r w else 0 := fun μ ν w hw => by
    have h0 := hpos w hw
    rw [h.gram_metric hK hw, sqrt_det_diagonal h0, inv_diagonal h0, diagonal_apply]
    have e : r w ^ 3 * (r w ^ 2)⁻¹ = r w := by field_simp
    show r w ^ 3 * (if μ = ν then ![(r w ^ 2)⁻¹, (r w ^ 2)⁻¹, (r w ^ 2)⁻¹, 1] μ else 0) = _
    fin_cases μ <;> simp [e]
  have hsum : ∀ μ ν, fderivWithin ℝ
      (fun w => √(gram (metric K hK) φ w).det * (gram (metric K hK) φ w)⁻¹ μ ν) (domain φ) z
        (Pi.single μ 1) = if μ = ν then -(r z * ((Fin.init z ⬝ᵥ tangent μ) *
          (Fin.init z ⬝ᵥ Fin.init z)⁻¹)) else 0 := fun μ ν => by
    have hu := uniqueDiffOn_domain φ z hz
    rw [fderivWithin_congr (hval μ ν) (hval μ ν z hz)]
    split_ifs with h1 h2
    · subst h2
      rw [(hd.fun_pow 3).fderivWithin hu]
      refine (hd.fun_pow 3).lineDeriv_eq_fderiv.symm.trans
        ((HasDerivAt.fun_pow (hr 3) 3).congr_deriv ?_).deriv
      rw [tangent_three]
      simp
    · rw [hd.fderivWithin hu]
      exact hd.lineDeriv_eq_fderiv.symm.trans (hr μ).lineDeriv
    · simp
  funext ν
  simp only [divCoeff, hsum]
  rw [Finset.sum_eq_single ν (fun μ _ hμ => if_neg hμ) (by simp), if_pos rfl]
  have hr3 : √(gram (metric K hK) φ z).det = r z ^ 3 := by
    rw [h.gram_metric hK hz, sqrt_det_diagonal (hpos z hz)]
  have hrK : (r z ^ 2)⁻¹ = K * (Fin.init z ⬝ᵥ Fin.init z) := by
    rw [inv_pow, inv_inv, Real.sq_sqrt (mul_pos hK hx).le]
  have h0 := hpos z hz
  have e : ∀ c : ℝ, (r z ^ 3)⁻¹ * -(r z * (c * (Fin.init z ⬝ᵥ Fin.init z)⁻¹)) = -(K * c) :=
    fun c => by
      have e1 : (r z ^ 3)⁻¹ * r z = (r z ^ 2)⁻¹ := by field_simp
      rw [mul_neg, ← mul_assoc, e1, hrK]
      field_simp
  rw [hr3, e]
  fin_cases ν <;> simp [tangent, Fin.init, dotProduct, Fin.sum_univ_three]

end IsStandardChart

end SphereCircle

end KapustinWitten

end
