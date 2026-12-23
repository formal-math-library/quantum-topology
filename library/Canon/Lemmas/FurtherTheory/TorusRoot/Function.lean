/-
A function on the square torus that a translation inverts.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.SquareTorus
import Canon.Lemmas.FloerAnalysis.MINUS.PairCoordinate

/-!
# A function on the square torus that a translation inverts

On `ℂ / (ℤ + iℤ)` the product of `℘ z - ℘ (1 / 2)` and `℘ (z + 1 / 2) - ℘ (1 / 2)` is a constant, so
that a multiple of the first function is inverted by the translation by `1 / 2`.

## Main definitions

* `FurtherTheory.TorusRoot.shiftedP`: the function `℘ - ℘ (1 / 2)`.
* `FurtherTheory.TorusRoot.x`: its multiple that the translation inverts.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology

namespace FurtherTheory.TorusRoot

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus

/-- The function `℘ - ℘ (1 / 2)`. -/
def shiftedP (z : ℂ) : ℂ :=
  periods.weierstrassP z - periods.weierstrassP (1 / 2)

/-- A point of order two. -/
theorem half_notMem : (1 / 2 : ℂ) ∉ periods.lattice :=
  periods.ω₁_div_two_notMem_lattice

/-- The number `1` is a period. -/
theorem one_mem : (1 : ℂ) ∈ periods.lattice :=
  periods.ω₁_mem_lattice

/-- The function is periodic. -/
theorem shiftedP_add {l : ℂ} (hl : l ∈ periods.lattice) (z : ℂ) : shiftedP (z + l) = shiftedP z := by
  rw [shiftedP, shiftedP, periods.weierstrassP_add_coe z ⟨l, hl⟩]

/-- The function is even. -/
theorem shiftedP_neg (z : ℂ) : shiftedP (-z) = shiftedP z := by
  rw [shiftedP, shiftedP, periods.weierstrassP_neg]

/-- It vanishes at `1 / 2` only. -/
theorem shiftedP_eq_zero_iff {z : ℂ} (hz : z ∉ periods.lattice) :
    shiftedP z = 0 ↔ z + 1 / 2 ∈ periods.lattice := by
  rw [shiftedP, sub_eq_zero, eq_comm, periods.weierstrassP_eq_iff half_notMem hz]
  refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
  convert add_mem h one_mem using 1
  ring

/-- It is analytic off its poles. -/
theorem analyticAt_shiftedP {z : ℂ} (hz : z ∉ periods.lattice) : AnalyticAt ℂ shiftedP z :=
  (periods.analyticOnNhd_weierstrassP z hz).sub analyticAt_const

/-- Near a pole of the one factor the other has a double zero. -/
theorem exists_extension_zero : ∃ g, AnalyticAt ℂ g 0 ∧
    (fun z => shiftedP (z + 1 / 2) * shiftedP z) =ᶠ[𝓝[≠] 0] g := by
  have h1 : AnalyticAt ℂ (fun z => shiftedP (z + 1 / 2)) 0 :=
    AnalyticAt.comp (g := shiftedP) (f := fun z => z + 1 / 2)
      (by simpa using analyticAt_shiftedP half_notMem) (by fun_prop)
  obtain ⟨R, hR, hA⟩ := h1.exists_eq_sum_add_pow_mul 2
  have h2 : deriv (fun z => shiftedP (z + 1 / 2)) 0 = 0 := by
    rw [deriv_comp_add_const, zero_add]
    show deriv (fun z => periods.weierstrassP z - _) _ = 0
    rw [deriv_sub_const, periods.deriv_weierstrassP]
    exact (periods.derivWeierstrassP_eq_zero_iff half_notMem).2
      (by convert one_mem using 1; norm_num)
  have h3 : ∀ z, shiftedP (z + 1 / 2) = z ^ 2 * R z := fun z => by
    rw [hA z, Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_one, h2]
    simp [shiftedP]
  refine ⟨fun z => R z * (1 + z ^ 2 * (periods.weierstrassPExcept 0 z -
    periods.weierstrassP (1 / 2))), ?_, ?_⟩
  · have := periods.analyticAt_weierstrassPExcept 0
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    have h4 := periods.weierstrassPExcept_add 0 z
    simp only [Submodule.coe_zero, sub_zero] at h4
    rw [h3, shiftedP, ← h4]
    field_simp
    ring

/-- The product of the function and its translate is a constant. -/
theorem exists_product : ∃ K : ℂ, K ≠ 0 ∧ ∀ z, z ∉ periods.lattice → z + 1 / 2 ∉ periods.lattice →
    shiftedP (z + 1 / 2) * shiftedP z = K := by
  set E : ℂ → ℂ := fun z => shiftedP (z + 1 / 2) * shiftedP z with hE
  have hper : ∀ z, ∀ l ∈ periods.lattice, E (z + l) = E z := fun z l hl => by
    simp only [hE]
    rw [add_right_comm, shiftedP_add hl, shiftedP_add hl]
  have hhalf : ∀ z, E (z + 1 / 2) = E z := fun z => by
    simp only [hE]
    rw [show z + 1 / 2 + 1 / 2 = z + 1 by ring, shiftedP_add one_mem, mul_comm]
  have han : ∀ z, z ∉ periods.lattice → z + 1 / 2 ∉ periods.lattice → AnalyticAt ℂ E z :=
    fun z hz hz' => (AnalyticAt.comp (g := shiftedP) (f := fun z => z + 1 / 2)
      (analyticAt_shiftedP hz') (by fun_prop)).mul (analyticAt_shiftedP hz)
  have shift : ∀ x c : ℂ, (∀ z, E (z + c) = E z) → (∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g) →
      ∃ g, AnalyticAt ℂ g (x - c) ∧ E =ᶠ[𝓝[≠] (x - c)] g := by
    rintro x c hc ⟨g, hg, he⟩
    have ht : Tendsto (fun t => t + c) (𝓝[≠] (x - c)) (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto' (x - c) x
        (by simp)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x - c)
          simpa [eq_sub_iff_add_eq] using ht⟩
    refine ⟨fun t => g (t + c), AnalyticAt.comp (g := g) (by simpa using hg) (by fun_prop), ?_⟩
    filter_upwards [he.comp_tendsto ht] with t ht'
    rw [← hc]
    exact ht'
  have hloc : ∀ x, ∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g := by
    have h0 : ∀ x ∈ periods.lattice, ∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g := fun x hx => by
      have := shift 0 (-x) (fun z => hper z _ (neg_mem hx)) exists_extension_zero
      rwa [sub_neg_eq_add, zero_add] at this
    intro x
    by_cases h1 : x ∈ periods.lattice
    · exact h0 x h1
    by_cases h2 : x + 1 / 2 ∈ periods.lattice
    · simpa using shift _ _ hhalf (h0 _ h2)
    · exact ⟨E, han x h1 h2, .rfl⟩
  obtain ⟨K, hK⟩ := FloerAnalysis.PairFunction.exists_eq_of_periodic_of_extends hper hloc
  refine ⟨K, ?_, fun z hz hz' => hK z E (han z hz hz') .rfl⟩
  have h1 : (Complex.I / 2 : ℂ) ∉ periods.lattice := periods.ω₂_div_two_notMem_lattice
  have h2 : (Complex.I / 2 + 1 / 2 : ℂ) ∉ periods.lattice := fun h => by
    obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 h
    have h3 := congrArg Complex.re h
    simp [periods] at h3
    have h4 : ((2 * a : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h5 : 2 * a = 1 := by exact_mod_cast h4
    omega
  rw [← hK _ E (han _ h1 h2) .rfl]
  refine mul_ne_zero (fun h => h1 ?_) fun h => h2 ((shiftedP_eq_zero_iff h1).1 h)
  have h3 := (shiftedP_eq_zero_iff h2).1 h
  convert sub_mem h3 one_mem using 1
  ring

end FurtherTheory.TorusRoot

end
