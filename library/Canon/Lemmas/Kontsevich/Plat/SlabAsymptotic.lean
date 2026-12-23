/-
Asymptotics of the holonomy of a slab whose forms depend on a small parameter.
-/
import Canon.Lemmas.KZAssociator.Asymptotic
import Canon.Lemmas.Kontsevich.Invariance.SlabVariation
import Canon.Lemmas.Kontsevich.Plat.IterIntBound

/-!
# Asymptotics of the holonomy of a slab

Let the forms `φ q ε` and `ψ q ε` of two connections on the interval `[b ε, a ε]` depend on a
parameter `ε > 0`.  If the integrals of their absolute values are bounded by a tempered function
of `ε` and the forms differ by functions whose absolute values have integrals bounded by a
negligible function of `ε`, the two holonomies are asymptotically equal
(`Kontsevich.Plat.asympEq_slabHol`).  This is how the holonomy of the Knizhnik–Zamolodchikov
connection along a path near a collision is replaced by the holonomy of its leading part.

A series of words whose coefficients lie in a class of functions of the parameter lies in the
class (`Kontsevich.Plat.dMem_wordSeries`).
-/

open MeasureTheory Set Filter Topology KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*} [Fintype Q]

/-- A family of series of words whose coefficients, as functions of the parameter, lie in a
class lies in the class. -/
theorem dMem_wordSeries {ι : Type*} (τ : Q → 𝒜 1) {C : Submodule ℂ (ι → ℂ)}
    {c : ι → List Q → ℂ} (h : ∀ l, (fun i => c i l) ∈ C) :
    DMem 𝒜 C fun i => wordSeries τ (c i) := fun d => by
  simp only [component_wordSeries]
  exact WMem.sum _ fun w _ => WMem.smul_const (h _) _

/-- The difference of two series of words is the series of the differences of the
coefficients. -/
theorem wordSeries_sub (τ : Q → 𝒜 1) (c c' : List Q → ℂ) :
    wordSeries τ c - wordSeries τ c' = wordSeries τ fun l => c l - c' l := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_sub, component_wordSeries, component_wordSeries, component_wordSeries,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => (sub_smul _ _ _).symm

/-- **Perturbation of the holonomy of a slab.**  If, for all small `ε > 0`, the forms `φ q ε`
and `ψ q ε` are integrable on `[b ε, a ε]`, the integrals of the absolute values of the `ψ q ε`
are at most `Λ ε`, a tempered function of `ε`, and the integrals of the absolute values of the
differences `φ q ε - ψ q ε` are at most `η ε`, a negligible function of `ε`, then the holonomies
of the slab for the forms `φ` and for the forms `ψ` are asymptotically equal. -/
theorem asympEq_slabHol (τ : Q → 𝒜 1) {φ ψ : Q → ℝ → ℝ → ℂ} {a b : ℝ → ℝ} {Λ η : ℝ → ℝ}
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε)
    (hφ : ∀ᶠ ε in 𝓝[>] 0, ∀ q, IntervalIntegrable (φ q ε) volume (b ε) (a ε))
    (hψ : ∀ᶠ ε in 𝓝[>] 0, ∀ q, IntervalIntegrable (ψ q ε) volume (b ε) (a ε))
    (hΛ : ∀ᶠ ε in 𝓝[>] 0, ∀ q, ∫ s in (b ε)..(a ε), ‖ψ q ε s‖ ≤ Λ ε)
    (hη : ∀ᶠ ε in 𝓝[>] 0, ∀ q, ∫ s in (b ε)..(a ε), ‖φ q ε s - ψ q ε s‖ ≤ η ε)
    (hΛt : (fun ε => (Λ ε : ℂ)) ∈ tempered) (hηn : (fun ε => (η ε : ℂ)) ∈ negligible) :
    AsympEq 𝒜 (slabHol τ φ a b) (slabHol τ ψ a b) := by
  have e : (fun ε => slabHol τ φ a b ε - slabHol τ ψ a b ε) = fun ε =>
      wordSeries τ fun l => iterInt (fun q => φ q ε) l (a ε) (b ε) -
        iterInt (fun q => ψ q ε) l (a ε) (b ε) := funext fun ε => wordSeries_sub τ _ _
  unfold AsympEq IsNegligible
  rw [e]
  refine dMem_wordSeries τ fun l => ?_
  -- the dominating function `m η (Λ + η) ^ (m - 1)`
  have hdom : (fun ε => (l.length : ℂ) * ((η ε : ℂ) * ((Λ ε : ℂ) + (η ε : ℂ)) ^ (l.length - 1)))
      ∈ negligible :=
    negligible.smul_mem (l.length : ℂ) (mul_mem_negligible hηn
      (pow_mem_tempered (tempered.add_mem hΛt (negligible_le_tempered hηn)) (l.length - 1)))
  refine mem_negligible_of_norm_le hdom ?_
  filter_upwards [hab, hφ, hψ, hΛ, hη] with ε h1 h2 h3 h4 h5
  have h := norm_iterInt_sub_le h2 h3 h4 h5 l (right_mem_Icc.2 h1)
  have e' : ‖(l.length : ℂ) * ((η ε : ℂ) * ((Λ ε : ℂ) + (η ε : ℂ)) ^ (l.length - 1))‖ =
      |(l.length : ℝ) * η ε * (Λ ε + η ε) ^ (l.length - 1)| := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc]
  rw [e']
  exact h.trans (le_abs_self _)

end Plat

end Kontsevich

end
