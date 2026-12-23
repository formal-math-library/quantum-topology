/-
The holonomy of a slab is the value of any solution of the equation of parallel transport.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabVariation

/-!
# The holonomy of a slab through a solution of the equation of parallel transport

The series of the iterated integrals from `b` to `t` of the words in continuous functions `h q`
on an open interval solves `H' = (∑ h_q τ_q) H` with `H(b) = 1`
(`Kontsevich.Plat.dHasDerivAt_wordSeries_iterInt`).  By the uniqueness of the solutions of this
linear equation, any solution `G` with constant term `1` gives the holonomy as
`G(a) G(b)⁻¹` (`Kontsevich.Plat.wordSeries_iterInt_eq_of_ode`).  This identifies the holonomy
of a model connection with the values of its explicit solutions.
-/

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*} [Fintype Q]

/-- The series of the iterated integrals over an interval of length zero is `1`. -/
theorem wordSeries_iterInt_self (τ : Q → 𝒜 1) (h : Q → ℝ → ℂ) (b : ℝ) :
    wordSeries τ (fun l => iterInt h l b b) = 1 := by
  rw [← wordSeries_unitCoeff τ]
  refine congrArg _ (funext fun l => ?_)
  rcases l with _ | ⟨q, l⟩
  · rfl
  · exact iterInt_cons_self h q l b

/-- The series of the iterated integrals from `b` to `t` of the words in functions `h q` that
are continuous on an open interval `I` containing `b` solves the equation of parallel transport
`H' = (∑ h_q τ_q) H` on `I`. -/
theorem dHasDerivAt_wordSeries_iterInt (τ : Q → 𝒜 1) {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {h : Q → ℝ → ℂ} (hh : ∀ q, ContinuousOn (h q) I) {b : ℝ} (hb : b ∈ I)
    {t : ℝ} (ht : t ∈ I) :
    DHasDerivAt 𝒜 (fun s => wordSeries τ fun l => iterInt h l s b)
      (GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, h q t • τ q) *
        wordSeries τ fun l => iterInt h l t b) t := by
  rw [ofHomogeneous_mul_wordSeries]
  refine dHasDerivAt_wordSeries τ fun l => ?_
  rcases l with _ | ⟨q, l⟩
  · exact hasDerivAt_const t 1
  · exact (continuousOn_iterInt_and_hasDerivAt hI hIc hh hb l).2 q t ht

/-- **The holonomy through a solution.**  Let the functions `h q` be continuous on an open
interval `I` and let `G` solve `G' = (∑ h_q τ_q) G` on `I`, with constant term `1` at the point
`b` of `I`.  Then the series of the iterated integrals from `b` to a point `a` of `I` is
`G(a) G(b)⁻¹`. -/
theorem wordSeries_iterInt_eq_of_ode (τ : Q → 𝒜 1) {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {h : Q → ℝ → ℂ} (hh : ∀ q, ContinuousOn (h q) I)
    {G : ℝ → GradedCompletion 𝒜}
    (hG : ∀ t ∈ I, DHasDerivAt 𝒜 G
      (GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, h q t • τ q) * G t) t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hG0 : GradedCompletion.component 𝒜 0 (G b) = 1) :
    wordSeries τ (fun l => iterInt h l a b) = G a * Ring.inverse (G b) := by
  have key := eq_mul_const_of_linear_ode (𝒜 := 𝒜) (s := I)
    (Ω := fun t => GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, h q t • τ q))
    (G := fun s => wordSeries τ fun l => iterInt h l s b)
    (G₂ := fun s => G s * Ring.inverse (G b)) hI hIc.isPreconnected
    (fun t _ => by
      rw [GradedCompletion.component_ofHomogeneous, if_neg (by norm_num)])
    (fun t ht => dHasDerivAt_wordSeries_iterInt τ hI hIc hh hb ht)
    (fun t ht => by
      have h1 := (hG t ht).mul_const (Ring.inverse (G b))
      rwa [mul_assoc] at h1)
    hb (c := 1) (by
      show G b * Ring.inverse (G b) = wordSeries τ (fun l => iterInt h l b b) * 1
      rw [mul_inverse hG0, wordSeries_iterInt_self, mul_one])
  have h1 := key a ha
  simp only [mul_one] at h1
  exact h1.symm

end Plat

end Kontsevich

end
