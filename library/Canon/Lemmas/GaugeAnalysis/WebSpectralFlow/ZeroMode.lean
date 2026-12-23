/-
The zero mode of the operator along the path.
-/
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Operator

/-!
# The zero mode

The zero mode of the operator along the path is `m ↦ m' + slope tanh t • bracketMap m` on paths
of quadruples of triples.  Its decaying kernel is four-dimensional, spanned by
`(cosh t) ^ (-2 slope)` times the eigenvectors for the eigenvalue `2`, and a right-hand side is an
image exactly when the part of its weighted integral in the eigenspace for `-1` vanishes.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.IsPathQuad`, `GaugeAnalysis.WebSpectralFlow.weighted`,
  `GaugeAnalysis.WebSpectralFlow.fallingPart`.

## Main results

* `GaugeAnalysis.WebSpectralFlow.exists_zeroMode_solution`,
  `GaugeAnalysis.WebSpectralFlow.fallingPart_weighted_eq_zero`: the image.
* `GaugeAnalysis.WebSpectralFlow.zeroMode_kernel`: the kernel.
-/

open MeasureTheory Filter
open scoped ContDiff
open GaugeAnalysis.WebObstructed (IsPath)

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

variable {δ : ℝ}

/-- A slower rate is allowed. -/
theorem _root_.GaugeAnalysis.WebObstructed.IsPath.mono {m : ℝ → ℝ} (hm : IsPath δ m) {δ' : ℝ}
    (h : δ' ≤ δ) : IsPath δ' m :=
  ⟨hm.smooth, fun k => by
    obtain ⟨C, hC⟩ := hm.decay k
    refine ⟨C, fun t => (hC t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])) ?_)⟩
    simpa using (norm_nonneg _).trans (hC 0)⟩

/-- Constant multiples keep the rate. -/
theorem _root_.GaugeAnalysis.WebObstructed.IsPath.const_mul {m : ℝ → ℝ} (hm : IsPath δ m)
    (r : ℝ) : IsPath δ fun t => r * m t := by
  refine ⟨contDiff_const.mul hm.smooth, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hm.decay k
  refine ⟨|r| * C, fun t => ?_⟩
  rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg r)

/-- Finite sums keep the rate. -/
theorem _root_.GaugeAnalysis.WebObstructed.IsPath.sum {β : Type*} (s : Finset β) {m : β → ℝ → ℝ}
    (hm : ∀ j, IsPath δ (m j)) :
    IsPath δ fun t => ∑ j ∈ s, m j t := by
  refine ⟨ContDiff.sum fun j _ => (hm j).smooth, fun k => ?_⟩
  choose C hC using fun j => (hm j).decay k
  refine ⟨∑ j ∈ s, C j, fun t => ?_⟩
  rw [iteratedDeriv_fun_sum fun j _ =>
    ((hm j).smooth.contDiffAt).of_le (by exact_mod_cast le_top), Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hC j t)

/-- A path of quadruples of triples with decaying entries. -/
def IsPathQuad (δ : ℝ) (m : ℝ → Fin 4 → Fin 3 → ℝ) : Prop :=
  ∀ k l, IsPath δ fun t => m t k l

variable {m g : ℝ → Fin 4 → Fin 3 → ℝ}

/-- Linear maps keep the rate. -/
theorem IsPathQuad.map (hm : IsPathQuad δ m)
    (T : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] Fin 4 → Fin 3 → ℝ) : IsPathQuad δ fun t => T (m t) := by
  intro k l
  rw [show (fun t => T (m t) k l) = fun t => ∑ j : Fin 4 × Fin 3, m t j.1 j.2 * T (unitQuad ℝ j) k l
    from funext fun t => map_apply_eq_sum T (m t) k l]
  refine IsPath.sum _ fun j => ?_
  simpa [mul_comm] using (hm j.1 j.2).const_mul (T (unitQuad ℝ j) k l)

/-- Sums keep the rate. -/
theorem IsPathQuad.add (hm : IsPathQuad δ m) (hg : IsPathQuad δ g) :
    IsPathQuad δ fun t => m t + g t := fun k l => by
  have := IsPath.sum (δ := δ) Finset.univ (m := ![fun t => m t k l, fun t => g t k l]) fun j => by
    fin_cases j
    exacts [hm k l, hg k l]
  simpa [Fin.sum_univ_two] using this

/-- Such paths are differentiable. -/
theorem IsPathQuad.hasDerivAt (hm : IsPathQuad δ m) (t : ℝ) :
    HasDerivAt m (fun k l => deriv (fun s => m s k l) t) t :=
  hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun l =>
    ((hm k l).smooth.differentiable (by simp) t).hasDerivAt

/-- The part in the eigenspace for `2`. -/
def risingPart : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] Fin 4 → Fin 3 → ℝ :=
  (1 / 3 : ℝ) • (bracketLin ℝ + LinearMap.id)

/-- The part in the eigenspace for `-1`. -/
def fallingPart : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] Fin 4 → Fin 3 → ℝ :=
  (1 / 3 : ℝ) • ((2 : ℝ) • LinearMap.id - bracketLin ℝ)

variable (v : Fin 4 → Fin 3 → ℝ)

/-- The two parts add up to the value. -/
theorem risingPart_add_fallingPart : risingPart v + fallingPart v = v := by
  simp [risingPart, fallingPart]
  module

/-- The rising part is an eigenvector. -/
theorem bracketMap_risingPart : bracketMap (risingPart v) = (2 : ℝ) • risingPart v := by
  simp only [risingPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, bracketLin,
    LinearMap.coe_mk, AddHom.coe_mk, bracketMap_smul, bracketMap_add, bracketMap_bracketMap]
  module

/-- The falling part is an eigenvector. -/
theorem bracketMap_fallingPart : bracketMap (fallingPart v) = -fallingPart v := by
  have e : fallingPart v = v - risingPart v := by
    rw [eq_sub_iff_add_eq, add_comm, risingPart_add_fallingPart]
  rw [e, show v - risingPart v = v + (-1 : ℝ) • risingPart v by module, bracketMap_add,
    bracketMap_smul, bracketMap_risingPart]
  simp only [risingPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, bracketLin,
    LinearMap.coe_mk, AddHom.coe_mk]
  module

/-- The rising part commutes with the bracket part. -/
theorem risingPart_bracketMap : risingPart (bracketMap v) = (2 : ℝ) • risingPart v := by
  simp only [risingPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, bracketLin,
    LinearMap.coe_mk, AddHom.coe_mk, bracketMap_bracketMap]
  module

/-- The falling part commutes with the bracket part. -/
theorem fallingPart_bracketMap : fallingPart (bracketMap v) = -fallingPart v := by
  simp only [fallingPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, bracketLin,
    LinearMap.coe_mk, AddHom.coe_mk, bracketMap_bracketMap]
  module

/-- The falling part fixes the eigenvectors for `-1`. -/
theorem fallingPart_of_eigen (h : bracketMap v = -v) : fallingPart v = v := by
  simp only [fallingPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, bracketLin,
    LinearMap.coe_mk, AddHom.coe_mk, h]
  module

variable {v}

/-- The weighted integral of a right-hand side. -/
def weighted (g : ℝ → Fin 4 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  fun k l => ∫ t, coshPow (-slope) t * g t k l

/-- The weighted entries are integrable. -/
theorem integrable_weighted (hδ : 0 ≤ δ) (hg : IsPathQuad δ g) (k : Fin 4) (l : Fin 3) :
    Integrable fun t => coshPow (-slope) t * g t k l := by
  have h := (isPath_coshPow (-slope)).mul (hg k l)
  obtain ⟨C, hC⟩ := h.decay 0
  simp only [iteratedDeriv_zero] at hC
  exact WebObstructed.integrable_of_le_exp (by linarith [slope_pos]) h.smooth.continuous hC

/-- Linear maps commute with the weighted integral. -/
theorem weighted_map (hδ : 0 ≤ δ) (hg : IsPathQuad δ g)
    (T : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] Fin 4 → Fin 3 → ℝ) :
    weighted (fun t => T (g t)) = T (weighted g) := by
  funext k l
  rw [map_apply_eq_sum T (weighted g)]
  simp only [weighted]
  rw [show (fun t => coshPow (-slope) t * T (g t) k l) =
      fun t => ∑ j : Fin 4 × Fin 3, coshPow (-slope) t * g t j.1 j.2 * T (unitQuad ℝ j) k l from
    funext fun t => by rw [map_apply_eq_sum T (g t), Finset.mul_sum]; simp [mul_assoc],
    integral_finsetSum _ fun j _ => (integrable_weighted hδ hg j.1 j.2).mul_const _]
  simp only [integral_mul_const]

/-- The equation of the zero mode. -/
def IsZeroModeSolution (m g : ℝ → Fin 4 → Fin 3 → ℝ) : Prop :=
  ∀ t, HasDerivAt m (g t - (slope * Real.tanh t) • bracketMap (m t)) t

/-- A part of a solution solves the scalar equation with the eigenvalue in place of the bracket
part. -/
theorem scalar_equation_of_part (hs : IsZeroModeSolution m g)
    {T : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] Fin 4 → Fin 3 → ℝ} {r : ℝ}
    (hT : ∀ w, T (bracketMap w) = r • T w) (k : Fin 4) (l : Fin 3) (t : ℝ) :
    deriv (fun s => T (m s) k l) t + r * slope * Real.tanh t * T (m t) k l = T (g t) k l := by
  have h := (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hs t))
  have h' : deriv (fun s => T (m s) k l) t =
      T (g t - (slope * Real.tanh t) • bracketMap (m t)) k l :=
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 h k) l).deriv
  rw [h', map_sub, map_smul, hT]
  simp
  ring

/-- **The solvable right-hand sides.** -/
theorem exists_zeroMode_solution (hδ : 0 ≤ δ) (hδ' : δ ≤ slope) (hg : IsPathQuad δ g)
    (h0 : fallingPart (weighted g) = 0) : ∃ m, IsPathQuad δ m ∧ IsZeroModeSolution m g := by
  choose a ha hae using fun k l => exists_solution_of_pos (c := 2 * slope) (δ := δ)
    (g := fun t => g t k l) (by linarith [slope_pos]) (hg k l)
  choose b hb hbe using fun k l => exists_solution_of_neg (c := -slope) (δ := δ)
    (g := fun t => fallingPart (g t) k l) (by linarith [slope_pos]) hδ (hg.map fallingPart k l) (by
      have h := congrFun (congrFun (weighted_map hδ hg fallingPart) k) l
      rw [h0] at h
      simpa [weighted] using h)
  have hA : IsPathQuad δ fun t k l => a k l t := ha
  have hB : IsPathQuad δ fun t k l => b k l t := hb
  refine ⟨fun t => risingPart (fun k l => a k l t) + fallingPart (fun k l => b k l t),
    (hA.map _).add (hB.map _), fun t => ?_⟩
  have da : (fun k l => deriv (a k l) t) =
      g t - (2 * slope * Real.tanh t) • fun k l => a k l t := by
    funext k l
    have := hae k l t
    simp
    linarith
  have db : (fun k l => deriv (b k l) t) =
      fallingPart (g t) - (-slope * Real.tanh t) • fun k l => b k l t := by
    funext k l
    have := hbe k l t
    simp at this ⊢
    linarith
  refine ((risingPart.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hA.hasDerivAt t)).add
    (fallingPart.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hB.hasDerivAt t))).congr_deriv ?_
  simp only [LinearMap.coe_toContinuousLinearMap', da, db, map_sub, map_smul, bracketMap_add,
    bracketMap_risingPart, bracketMap_fallingPart,
    fallingPart_of_eigen (fallingPart (g t)) (bracketMap_fallingPart _)]
  conv_rhs => rw [← risingPart_add_fallingPart (g t)]
  module

/-- **An image has no weighted falling part.** -/
theorem fallingPart_weighted_eq_zero (hδ : 0 ≤ δ) (hm : IsPathQuad δ m) (hg : IsPathQuad δ g)
    (hs : IsZeroModeSolution m g) : fallingPart (weighted g) = 0 := by
  rw [← weighted_map hδ hg fallingPart]
  funext k l
  refine integral_eq_zero_of_solution (c := -slope) (δ := δ) (u := fun t => fallingPart (m t) k l)
    (by linarith [slope_pos]) hδ (hm.map fallingPart k l) fun t => ?_
  simpa using scalar_equation_of_part hs (T := fallingPart) (r := -1)
    (fun w => by rw [fallingPart_bracketMap, neg_one_smul]) k l t

/-- **The kernel.** -/
theorem zeroMode_kernel (hδ : 0 ≤ δ) (hm : IsPathQuad δ m) (hs : IsZeroModeSolution m 0) (t : ℝ) :
    m t = coshPow (-(2 * slope)) t • risingPart (m 0) := by
  funext k l
  have h1 := eq_of_homogeneous (c := 2 * slope) (δ := δ) (u := fun t => risingPart (m t) k l)
    (hm.map risingPart k l) (fun s => by
      simpa using
        scalar_equation_of_part hs (T := risingPart) (r := 2) risingPart_bracketMap k l s) t
  have h2 := eq_zero_of_homogeneous (c := -slope) (δ := δ) (u := fun t => fallingPart (m t) k l)
    (by linarith [slope_pos]) hδ (hm.map fallingPart k l) fun s => by
      simpa using scalar_equation_of_part hs (T := fallingPart) (r := -1)
        (fun w => by rw [fallingPart_bracketMap, neg_one_smul]) k l s
  conv_lhs => rw [← risingPart_add_fallingPart (m t)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, congrFun h2 t, Pi.zero_apply, add_zero]
  ring

end GaugeAnalysis.WebSpectralFlow

end
