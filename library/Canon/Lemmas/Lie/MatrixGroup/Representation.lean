/-
Representations of connected closed groups of matrices and their differentials.
-/
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Continuation from the exponentials

A function on a connected closed group that is analytic in every translated exponential chart and
vanishes on the exponentials vanishes everywhere.

## Main results

* `Gauge.eq_zero_of_forall_analyticOnNhd`: the continuation.
-/

open Filter Topology NormedSpace Set
open scoped Matrix.Norms.L2Operator

namespace Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}

/-- **Continuation from the exponentials.**  A function on a connected closed group that is
analytic in each translated chart and vanishes on the exponentials of the Lie algebra vanishes. -/
theorem eq_zero_of_forall_analyticOnNhd [PreconnectedSpace G] (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) {𝔤 : Submodule ℝ 𝔸}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ lieAlgebra G) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G → F)
    (hf : ∀ x : G, AnalyticOnNhd ℝ (fun X : 𝔤 => f (x * ⟨exp (X : 𝔸),
      JonesRep.exp_mem_of_mem_lieSet ((h𝔤 _).1 X.2) (H := (G : Set 𝔸))⟩)) univ)
    (h : ∀ X : 𝔤, f ⟨exp (X : 𝔸),
      JonesRep.exp_mem_of_mem_lieSet ((h𝔤 _).1 X.2) (H := (G : Set 𝔸))⟩ = 0) (x : G) : f x = 0 := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let E : G → 𝔤 → G := fun x X => x * ⟨exp (X : 𝔸),
    JonesRep.exp_mem_of_mem_lieSet ((h𝔤 _).1 X.2) (H := (G : Set 𝔸))⟩
  have hE : ∀ x, Continuous (E x) := fun x =>
    (continuous_const.mul (exp_continuous.comp continuous_subtype_val)).subtype_mk _
  have hnhds : ∀ x, range (E x) ∈ 𝓝 x := fun x =>
    mem_of_superset (image_mul_exp_mem_nhds hcl hinv h𝔤 x univ_mem) (image_subset_range _ _)
  let Z : Set G := {x | ∀ᶠ y in 𝓝 x, f y = 0}
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hZc : IsClosed Z := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨_, hz, X, rfl⟩ := mem_closure_iff_nhds.1 hx _ (hnhds x) |>.imp fun z hz => And.symm hz
    have hzero : ∀ Y : 𝔤, f (E x Y) = 0 := fun Y =>
      (hf x).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ X)
        ((hE x).tendsto X |>.eventually hz) (mem_univ Y)
    filter_upwards [hnhds x] with y hy
    obtain ⟨Y, rfl⟩ := hy
    exact hzero Y
  have h1 : (1 : G) ∈ Z := by
    filter_upwards [hnhds 1] with y hy
    obtain ⟨X, rfl⟩ := hy
    show f (1 * _) = 0
    rw [one_mul]
    exact h X
  have := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨1, h1⟩
  exact (this.ge (mem_univ x) : x ∈ Z).self_of_nhds

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹]

end Gauge
