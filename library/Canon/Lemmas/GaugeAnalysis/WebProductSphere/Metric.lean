/-
The product metric and the orientation of the four charts of the circle times the sphere.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.WebProductSphere.Atlas

/-!
# The product metric on the circle times the sphere

In each of the four charts the metrics of the factors are conformal to the Euclidean ones, with
the factors `4 / (t² + 1)²` and `4 / (u² + v² + 1)²`.

## Main results

* `GaugeAnalysis.WebProductSphere.isOriented_atlas`: the changes of charts preserve orientation.
* `GaugeAnalysis.WebProductSphere.metric`: the metric.
-/

noncomputable section

namespace GaugeAnalysis.WebProductSphere

open scoped Manifold ContDiff Topology Matrix
open Set Filter
open InstantonWeb InstantonWeb.FlatModel

/-- The change from the chart `i` to the chart `j`. -/
def change (i j : Bool × Bool) (x : Coord 3) : Coord 3 :=
  pt (if i.1 = j.1 then x 0 else -(x 0)⁻¹)
    (if i.2 = j.2 then x 1 else -(x 1 * (x 1 ^ 2 + x 2 ^ 2)⁻¹))
    (if i.2 = j.2 then x 2 else x 2 * (x 1 ^ 2 + x 2 ^ 2)⁻¹)

/-- The points of the chart `i` over the chart `j`. -/
def overlap (i j : Bool × Bool) : Set (Coord 3) :=
  {x | (i.1 = j.1 ∨ x 0 ≠ 0) ∧ (i.2 = j.2 ∨ x 1 ^ 2 + x 2 ^ 2 ≠ 0)}

theorem incl_chart_mem_iff (i j : Bool × Bool) (x : Coord 3) :
    incl (chart i x) ∈ half j ↔ x ∈ overlap i j := by
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := j
  refine and_congr ?_ ?_
  · rcases Bool.eq_or_eq_not a' a with rfl | rfl
    · exact iff_of_true (incl_chart_mem (a', b) x).1 (Or.inl rfl)
    · show sgn (!a) * ringVal a x 0 < 1 ↔ _
      have hp : (0 : ℝ) < x 0 ^ 2 + 1 := by positivity
      cases a <;> simp [ringVal, sgn] <;>
        (first | rw [div_lt_one hp] | rw [← neg_div, div_lt_one hp]) <;>
        exact ⟨fun h h0 => by simp [h0] at h, fun h => by
          have := sq_pos_of_ne_zero h; linarith⟩
  · rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact iff_of_true (incl_chart_mem (a, b') x).2 (Or.inl rfl)
    · show sgn (!b) * ballVal b x 2 < 1 ↔ _
      have hp : (0 : ℝ) < x 1 ^ 2 + x 2 ^ 2 + 1 := by positivity
      cases b <;> simp [ballVal, sgn] <;>
        (first | rw [div_lt_one hp] | rw [← neg_div, div_lt_one hp]) <;>
        exact ⟨fun h h0 => by linarith, fun h => by
          have := lt_of_le_of_ne (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))) (Ne.symm h)
          linarith⟩

theorem coords_chart_eq {i j : Bool × Bool} {x : Coord 3} (h : x ∈ overlap i j) :
    coords j (incl (chart i x)) = change i j x := by
  refine coord_ext fun k => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := j
  obtain ⟨h1, h2⟩ := h
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    simp at h1 h2 <;> fin_cases k <;>
    simp [coords, incl, chart, ringVal, ballVal, change, sgn] <;> field_simp <;> ring_nf
  all_goals field_simp
  all_goals ring_nf
  all_goals
    have h2' : x 2 ^ 2 + x 1 ^ 2 ≠ 0 := by rwa [add_comm]
    field_simp
    ring

/-- The factors of the metric. -/
def factor (x : Coord 3) : Fin 3 → ℝ :=
  ![4 / (x 0 ^ 2 + 1) ^ 2, 4 / (x 1 ^ 2 + x 2 ^ 2 + 1) ^ 2, 4 / (x 1 ^ 2 + x 2 ^ 2 + 1) ^ 2]

/-- The differential of the change of charts. -/
def changeMatrix (i j : Bool × Bool) (x : Coord 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![if i.1 = j.1 then 1 else (x 0 ^ 2)⁻¹, 0, 0;
    0, if i.2 = j.2 then 1 else (x 1 ^ 2 - x 2 ^ 2) * ((x 1 ^ 2 + x 2 ^ 2) ^ 2)⁻¹,
      if i.2 = j.2 then 0 else 2 * x 1 * x 2 * ((x 1 ^ 2 + x 2 ^ 2) ^ 2)⁻¹;
    0, if i.2 = j.2 then 0 else -(2 * x 1 * x 2) * ((x 1 ^ 2 + x 2 ^ 2) ^ 2)⁻¹,
      if i.2 = j.2 then 1 else (x 1 ^ 2 - x 2 ^ 2) * ((x 1 ^ 2 + x 2 ^ 2) ^ 2)⁻¹]

theorem jacobian_change {i j : Bool × Bool} {x : Coord 3} (h : x ∈ overlap i j) :
    jacobian (change i j) x = changeMatrix i j x := by
  obtain ⟨h1, h2⟩ := h
  let p : Fin 3 → (Coord 3 →L[ℝ] ℝ) := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  have hp : ∀ k, HasFDerivAt (fun y : Coord 3 => y k) (p k) x := fun k => (p k).hasFDerivAt
  have hq := ((hp 1).pow 2).add ((hp 2).pow 2)
  have d0 : i.1 ≠ j.1 → HasFDerivAt (fun y : Coord 3 => -(y 0)⁻¹)
      (-((-(x 0 ^ 2)⁻¹) • p 0)) x := fun he =>
    ((hasDerivAt_inv (h1.resolve_left he)).comp_hasFDerivAt x (hp 0)).neg
  have d1 := fun he : i.2 ≠ j.2 => ((hp 1).mul
    ((hasDerivAt_inv (h2.resolve_left he)).comp_hasFDerivAt x hq))
  have d2 := fun he : i.2 ≠ j.2 => ((hp 2).mul
    ((hasDerivAt_inv (h2.resolve_left he)).comp_hasFDerivAt x hq))
  by_cases ha : i.1 = j.1 <;> by_cases hb : i.2 = j.2
  all_goals
    have hd : ∀ k, ∃ L : Coord 3 →L[ℝ] ℝ, HasFDerivAt (fun y => change i j y k) L x ∧
        ∀ μ, L (EuclideanSpace.single μ 1) = changeMatrix i j x k μ := fun k => ?_
    · ext k μ
      obtain ⟨L, hL, hv⟩ := hd k
      have hF : DifferentiableAt ℝ (change i j) x :=
        (differentiableAt_piLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)).2 fun l => (hd l).choose_spec.1.differentiableAt
      have e := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hF.hasFDerivAt).unique hL
      exact (DFunLike.congr_fun e (EuclideanSpace.single μ 1)).trans (hv μ)
  all_goals fin_cases k
  all_goals simp only [change, ha, hb, if_true, if_false, pt_zero, pt_one, pt_two, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | refine ⟨_, hp _, fun μ => ?_⟩
    | refine ⟨_, d0 ha, fun μ => ?_⟩
    | refine ⟨_, (d1 hb).neg, fun μ => ?_⟩
    | refine ⟨_, d2 hb, fun μ => ?_⟩
  all_goals fin_cases μ <;> simp [changeMatrix, ha, hb, p]
  all_goals field_simp [h2.resolve_left hb]
  all_goals ring

/-- A change of charts of the bifold is `change` near each point. -/
theorem lift_spec {i j : atlas.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : atlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    r ∈ overlap i j ∧ ψ r = change i j r ∧ jacobian ψ r = changeMatrix i j r := by
  have e : ∀ q ∈ U, q ∈ overlap i j ∧ ψ q = change i j q := fun q hq => by
    have h : chart j (ψ q) = chart i q := hl.2.2.2.2 q hq
    have hm : q ∈ overlap i j := (incl_chart_mem_iff i j q).1 (h ▸ incl_chart_mem j (ψ q))
    exact ⟨hm, ((coords_chart j (ψ q)).symm.trans (by rw [h])).trans (coords_chart_eq hm)⟩
  have he : ψ =ᶠ[𝓝 r] change i j :=
    Filter.eventually_of_mem (hl.1.mem_nhds hr) fun q hq => (e q hq).2
  refine ⟨(e r hr).1, (e r hr).2, ?_⟩
  rw [← jacobian_change (e r hr).1]
  simp [jacobian, he.fderiv_eq]

/-- The changes of charts preserve orientation. -/
theorem isOriented_atlas : atlas.IsOriented := fun i j U ψ hl r hr => by
  obtain ⟨⟨h1, h2⟩, -, hJ⟩ := lift_spec hl hr
  rw [hJ, Matrix.det_fin_three]
  simp only [changeMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  by_cases ha : i.1 = j.1 <;> by_cases hb : i.2 = j.2 <;> simp [ha, hb]
  all_goals try have h0 := sq_pos_of_ne_zero (h1.resolve_left ha)
  all_goals try have hq := sq_pos_of_ne_zero (h2.resolve_left hb)
  all_goals field_simp
  all_goals first
    | exact h0
    | rw [show (r 1 ^ 2 - r 2 ^ 2) ^ 2 + r 1 ^ 2 * r 2 ^ 2 * 2 ^ 2 = (r 1 ^ 2 + r 2 ^ 2) ^ 2 by ring,
        show (r 1 ^ 2 + r 2 ^ 2) ^ 4 = ((r 1 ^ 2 + r 2 ^ 2) ^ 2) ^ 2 by ring]
      first
        | exact div_pos hq (pow_pos hq 2)
        | exact div_pos hq (mul_pos h0 (pow_pos hq 2))

/-- The metric, the product of the round metrics. -/
def metric : BifoldMetric atlas where
  gram _ x := Matrix.diagonal (factor x)
  contDiffOn_gram i μ ν := by
    have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
      contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
    refine ContDiff.contDiffOn ?_
    by_cases h : μ = ν
    · subst h
      fin_cases μ <;> simp [factor] <;>
        exact contDiff_const.div (by fun_prop) fun x => by positivity
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact contDiff_const
  posDef_gram i x _ := Matrix.posDef_diagonal_iff.2 fun k => by
    fin_cases k <;> simp [factor] <;> positivity
  gram_lift i j U ψ hl r hr := by
    obtain ⟨⟨h1, h2⟩, hψ, hJ⟩ := lift_spec hl hr
    rw [hJ, hψ]
    obtain ⟨a, b⟩ := i
    obtain ⟨a', b'⟩ := j
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, Fin.sum_univ_three, changeMatrix,
      factor, change]
    all_goals by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
    all_goals try have h0 := h1.resolve_left ha
    all_goals try have hq := h2.resolve_left hb
    all_goals field_simp
    all_goals ring

end GaugeAnalysis.WebProductSphere

end
