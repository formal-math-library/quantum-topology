import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Parameters of coordinates near a double locus

The parameters of the coordinates and the derivatives depend continuously on the roots.
-/

open Polynomial FurtherProofs.SeidelSmith
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

section Parameters

variable {P W V E : Type*} [TopologicalSpace P] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] {F : W × V → E}
  (hF : ContDiff ℂ ω F) {w : P → W} {p₀ : P} (hw : ContinuousAt w p₀) (v₀ : V)
include hF hw

theorem continuousAt_right : ContinuousAt (fun x : P × V => F (w x.1, x.2)) (p₀, v₀) :=
  hF.continuous.continuousAt.comp
    ((ContinuousAt.comp (f := Prod.fst) hw continuousAt_fst).prodMk continuousAt_snd)

/-- The derivatives in one variable depend continuously on parameters. -/
theorem continuousAt_fderiv_right :
    ContinuousAt (fun x : P × V => fderiv ℂ (fun v => F (w x.1, v)) x.2) (p₀, v₀) := by
  have h1 : ∀ x : P × V, fderiv ℂ (fun v => F (w x.1, v)) x.2 =
      (fderiv ℂ F (w x.1, x.2)).comp (.inr ℂ W V) := fun x =>
    ((hF.differentiable (by simp) (w x.1, x.2)).hasFDerivAt.comp x.2
      (hasFDerivAt_prodMk_right (w x.1) x.2)).fderiv
  simp_rw [h1]
  have h2 : ContinuousAt (fun x : P × V => (w x.1, x.2)) (p₀, v₀) :=
    (ContinuousAt.comp (f := Prod.fst) hw continuousAt_fst).prodMk continuousAt_snd
  exact ((hF.continuous_fderiv (by simp)).continuousAt.comp h2).clm_comp continuousAt_const

end Parameters

variable {n : ℕ}

/-- The place of the double root depends continuously on the other roots. -/
theorem continuous_place : Continuous (place (n := n)) := by
  unfold place
  fun_prop

/-- The weight of a simple root depends continuously on the roots. -/
theorem continuousAt_rootWeight {c₀ : Fin (2 * n) → ℂ} (hc₀ : Function.Injective c₀)
    (k₀ : Fin (2 * n)) :
    ContinuousAt (rootWeight · k₀) c₀ := by
  refine ContinuousAt.inv₀ (by fun_prop) (Finset.prod_ne_zero_iff.2 fun k hk => ?_)
  exact sub_ne_zero.2 (hc₀.ne (Finset.ne_of_mem_erase hk).symm)

/-- The coefficients of products depend continuously on the roots. -/
theorem continuous_toFn_prod {N : ℕ} (s : Finset (Fin (2 * n))) :
    Continuous fun c : Fin (2 * n) → ℂ => toFn N (∏ j ∈ s, (X - C (c j + place c))) :=
  continuous_pi fun i => (contDiff_coeff_prod (𝕜 := ℂ) (m := 0) s (fun j => by
    unfold place
    fun_prop) i).continuous

end SeidelSmith
