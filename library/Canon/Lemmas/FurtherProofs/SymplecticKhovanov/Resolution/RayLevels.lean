/-
Level sets of functions that grow along rays.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# Level sets of functions that grow along rays

Let a function of a vector, with parameters, be negative at the origin and grow along rays where it
is not negative.  Then each ray of a cone has one point of a given level, which depends continuously
on the ray, and a level set has the homotopy type of the cone.

## Main results

* `SymplecticKhovanov.exists_continuous_root`: roots that depend continuously on parameters.
* `SymplecticKhovanov.nonempty_homotopyEquiv_level`: the homotopy type of a level set.
-/

open Set Filter Topology Function
open scoped unitInterval

noncomputable section

namespace SymplecticKhovanov

/-- A function that is negative at the origin, and grows where it is not negative, has a root that
depends continuously on parameters. -/
theorem exists_continuous_root {Z : Type*} [TopologicalSpace Z] {h : Z → ℝ → ℝ}
    (hh : Continuous (uncurry h)) (h0 : ∀ z, h z 0 < 0) (h1 : ∀ z, ∃ r, 0 ≤ r ∧ 0 ≤ h z r)
    (hm : ∀ z r r', 0 ≤ r → r < r' → 0 ≤ h z r → h z r < h z r') :
    ∃ μ : Z → ℝ, Continuous μ ∧ ∀ z, 0 < μ z ∧ h z (μ z) = 0 ∧
      ∀ r, 0 ≤ r → h z r = 0 → μ z = r := by
  have hex : ∀ z, ∃ r, 0 ≤ r ∧ h z r = 0 := fun z => by
    obtain ⟨R, hR, hR'⟩ := h1 z
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hR
      (hh.comp (by fun_prop : Continuous fun r => (z, r))).continuousOn ⟨(h0 z).le, hR'⟩
    exact ⟨r, hr.1, hr'⟩
  choose μ hμ hμ' using hex
  have hneg : ∀ z r, 0 ≤ r → r < μ z → h z r < 0 := fun z r hr hrμ => by
    by_contra! h2
    linarith [hm z r _ hr hrμ h2, hμ' z]
  have hpos : ∀ z r, μ z < r → 0 < h z r := fun z r hrμ => by
    linarith [hm z _ r (hμ z) hrμ (hμ' z).ge, hμ' z]
  have hcont : ∀ r, Continuous fun z => h z r := fun r =>
    hh.comp (by fun_prop : Continuous fun z => (z, r))
  refine ⟨μ, continuous_iff_continuousAt.2 fun z₀ => tendsto_order.2 ⟨fun a ha => ?_,
    fun a ha => ?_⟩, fun z => ⟨(hμ z).lt_of_ne fun h2 => ?_, hμ' z, fun r hr hr' => ?_⟩⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun z => ha0.trans_le (hμ z)
    · filter_upwards [(hcont a).continuousAt.eventually_lt_const (hneg z₀ a ha0 ha)] with z hz
      by_contra! h2
      rcases h2.lt_or_eq with h3 | h3
      · linarith [hpos z a h3]
      · linarith [h3 ▸ hμ' z]
  · filter_upwards [(hcont a).continuousAt.eventually_const_lt (hpos z₀ a ha)] with z hz
    by_contra! h2
    rcases h2.lt_or_eq with h3 | h3
    · linarith [hneg z a ((hμ z₀).trans ha.le) h3]
    · linarith [h3.symm ▸ hμ' z]
  · have h3 := hμ' z
    rw [← h2] at h3
    linarith [h0 z]
  · rcases lt_trichotomy r (μ z) with h2 | h2 | h2
    · linarith [hneg z r hr h2]
    · exact h2.symm
    · linarith [hpos z r h2]

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `H` be negative at the origins and grow along rays where it is not negative.  The points of
a cone over which `H` has the value `ρ z` have the homotopy type of the cone. -/
theorem nonempty_homotopyEquiv_level {S : Set (P × E)}
    (hS : ∀ x ∈ S, ∀ r : ℝ, 0 < r → (x.1, r • x.2) ∈ S) {H : P × E → ℝ} (hH : Continuous H)
    (h0 : ∀ p, H (p, 0) < 0) (h1 : ∀ x ∈ S, ∃ r : ℝ, 0 ≤ r ∧ 0 ≤ H (x.1, r • x.2))
    (hm : ∀ (x : P × E) (r r' : ℝ), 0 ≤ r → r < r' → 0 ≤ H (x.1, r • x.2) →
      H (x.1, r • x.2) < H (x.1, r' • x.2)) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ0 : ρ 0 = 0)
    (hρ1 : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ (t * z) ∧ ρ (t * z) ≤ ρ z) :
    Nonempty (ContinuousMap.HomotopyEquiv
      {x : P × E × ℝ | (x.1, x.2.1) ∈ S ∧ H (x.1, x.2.1) = ρ x.2.2} S) := by
  obtain ⟨μ, hμ, hμ'⟩ := exists_continuous_root (Z := S) (h := fun x r => H (x.1.1, r • x.1.2))
    (hH.comp (by fun_prop)) (fun x => by simpa using h0 x.1.1) (fun x => h1 x x.2)
    fun x => hm x
  obtain ⟨m, hmc, hm'⟩ := exists_continuous_root
    (Z := I × {x : P × E × ℝ | (x.1, x.2.1) ∈ S ∧ H (x.1, x.2.1) = ρ x.2.2})
    (h := fun x r => H (x.2.1.1, r • x.2.1.2.1) - ρ (x.1 * x.2.1.2.2))
    ((hH.comp (by fun_prop)).sub (hρ.comp (by fun_prop)))
    (fun x => by
      have h2 := h0 x.2.1.1
      have h3 := (hρ1 x.2.1.2.2 x.1 x.1.2).1
      simp only [zero_smul]
      linarith)
    (fun x => ⟨1, zero_le_one, by
      have h2 := x.2.2.2
      have h3 := (hρ1 x.2.1.2.2 x.1 x.1.2).2
      simp only [one_smul]
      linarith⟩)
    fun x r r' hr hrr' h2 => by
      have h3 := (hρ1 x.2.1.2.2 x.1 x.1.2).1
      have h4 := hm (x.2.1.1, x.2.1.2.1) r r' hr hrr' (by simp only; linarith)
      simp only at h4
      linarith
  refine ⟨⟨⟨fun x => ⟨(x.1.1, x.1.2.1), x.2.1⟩, by fun_prop⟩,
    ⟨fun x => ⟨(x.1.1, μ x • x.1.2, 0), hS _ x.2 _ (hμ' x).1, (hμ' x).2.1.trans hρ0.symm⟩,
      by fun_prop⟩,
    ⟨⟨⟨fun x => ⟨(x.2.1.1, m x • x.2.1.2.1, x.1 * x.2.1.2.2), hS _ x.2.2.1 _ (hm' x).1,
      sub_eq_zero.1 (hm' x).2.1⟩, by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩,
    ⟨⟨⟨fun x => ⟨(x.2.1.1, ((1 - x.1) * μ x.2 + x.1) • x.2.1.2), hS _ x.2.2 _ ?_⟩, by fun_prop⟩,
      fun x => ?_, fun x => ?_⟩⟩⟩⟩
  · refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ (zero_mul _)))
    have h2 := hμ' ⟨(x.1.1, x.1.2.1), x.2.1⟩
    exact congrArg (· • x.1.2.1) ((hm' (0, x)).2.2 _ h2.1.le (by
      simp only [Icc.coe_zero, zero_mul, hρ0, sub_zero]
      exact h2.2.1))
  · refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ (one_mul _)))
    have h2 := (hm' (1, x)).2.2 1 zero_le_one (by
      simp only [Icc.coe_one, one_mul, one_smul, x.2.2, sub_self])
    change m (1, x) • x.1.2.1 = x.1.2.1
    rw [h2, one_smul]
  · have h2 := (hμ' x.2).1
    rcases x.1.2.1.eq_or_lt with h3 | h3
    · rw [← h3]
      simpa using h2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 x.1.2.2) h2.le) h3
  · exact Subtype.ext (Prod.ext rfl (by simp))
  · exact Subtype.ext (Prod.ext rfl (by simp))

end SymplecticKhovanov
