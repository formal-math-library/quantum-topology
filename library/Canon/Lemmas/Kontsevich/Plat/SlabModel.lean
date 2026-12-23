/-
The holonomy of the model connections: one form, and the three-point connection.
-/
import Canon.Lemmas.Kontsevich.Plat.SlabODE
import Canon.Lemmas.KZAssociator.ModelAsymptotic

/-!
# The holonomy of the model connections

The holonomy of a slab is the series of the iterated integrals of the words in the forms of the
connection (`Kontsevich.Invariance.slabHol`).  For two model connections it is known in closed
form.

* If all the forms are multiples `γ q θ'` of the derivative of one function `θ`, the holonomy
  from `b` to `a` is `exp ((θ a - θ b) ∑ γ_q τ_q)`
  (`Kontsevich.Plat.wordSeries_iterInt_mul_deriv`).  This is the case of a tight pair of
  strands that turn around each other, with `θ` the logarithm of their difference.
* If the forms are `α q ζ'/ζ + β q ζ'/(ζ - 1)` for a path `ζ` in the domain between `0` and `1`,
  the holonomy is `G₀(ζ a) G₀(ζ b)⁻¹` for the normalised solution `G₀` of the reduced
  Knizhnik–Zamolodchikov equation with `a = ∑ α_q τ_q`, `b = ∑ β_q τ_q`
  (`Kontsevich.Plat.wordSeries_iterInt_threePoint`).  This is the case of a strand that slides
  from a cluster of strands to another strand.  When the path runs from near `0` to near `1`,
  or back, the holonomy is asymptotically the associator `Φ(a, b)`, or its inverse, between two
  exponentials (`Kontsevich.Plat.asympEq_slabHol_threePoint_up`,
  `Kontsevich.Plat.asympEq_slabHol_threePoint_down`).
-/

open MeasureTheory Set Filter Topology KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*} [Fintype Q]

/-- **The holonomy of one form.**  If the forms of a connection are the multiples `γ q θ'` of
the derivative of one function `θ` on an open interval, its holonomy from `b` to `a` is
`exp ((θ a - θ b) ∑ γ_q τ_q)`. -/
theorem wordSeries_iterInt_mul_deriv (τ : Q → 𝒜 1) (γ : Q → ℂ) {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {θ θ' : ℝ → ℂ} (hθ : ∀ t ∈ I, HasDerivAt θ (θ' t) t)
    (hθ' : ContinuousOn θ' I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    wordSeries τ (fun l => iterInt (fun q t => γ q * θ' t) l a b) =
      expS (∑ q, γ q • τ q) (θ a - θ b) := by
  have h := wordSeries_iterInt_eq_of_ode τ hI hIc (h := fun q t => γ q * θ' t)
    (fun q => continuousOn_const.mul hθ') (G := fun t => expS (∑ q, γ q • τ q) (θ t))
    (fun t ht => by
      have h1 := dHasDerivAt_expS (𝒜 := 𝒜) (∑ q, γ q • τ q) (hθ t ht)
      have e : (∑ q, (γ q * θ' t) • τ q) = θ' t • ∑ q, γ q • τ q := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [smul_smul, mul_comm]
      rw [e, map_smul, smul_mul_assoc]
      exact h1) ha hb (component_zero_expS _ _)
  rw [h, inverse_expS, ← expS_add, sub_eq_add_neg]

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- **The holonomy of the three-point connection.**  Let `ζ` be a path in the domain between
`0` and `1`, continuously differentiable on an open interval.  The holonomy from `b` to `a` of
the connection with the forms `α q ζ'/ζ + β q ζ'/(ζ - 1)` is `G₀(ζ a) G₀(ζ b)⁻¹`, where `G₀`
is the solution normalised at `0` of the reduced Knizhnik–Zamolodchikov equation for
`∑ α_q τ_q` and `∑ β_q τ_q`. -/
theorem wordSeries_iterInt_threePoint (τ : Q → 𝒜 1) (α β : Q → ℂ) {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {ζ ζ' : ℝ → ℂ} (hζ : ∀ t ∈ I, HasDerivAt ζ (ζ' t) t)
    (hζ' : ContinuousOn ζ' I) (hlens : ∀ t ∈ I, ζ t ∈ lens) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) :
    wordSeries τ (fun l =>
        iterInt (fun q t => α q * (ζ' t / ζ t) + β q * (ζ' t / (ζ t - 1))) l a b) =
      kzG0 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ a) *
        Ring.inverse (kzG0 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ b)) := by
  have hζc : ContinuousOn ζ I := fun t ht => (hζ t ht).continuousAt.continuousWithinAt
  have h0 : ∀ t ∈ I, ζ t ≠ 0 := fun t ht =>
    Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens (hlens t ht))
  have h1 : ∀ t ∈ I, ζ t - 1 ≠ 0 := fun t ht h => by
    have h2 := Complex.slitPlane_ne_zero
      (mem_slitPlane_of_mem_lens (one_sub_mem_lens (hlens t ht)))
    exact h2 (by rw [← neg_sub, h, neg_zero])
  refine wordSeries_iterInt_eq_of_ode τ hI hIc
    (h := fun q t => α q * (ζ' t / ζ t) + β q * (ζ' t / (ζ t - 1)))
    (fun q => (continuousOn_const.mul (hζ'.div hζc h0)).add
      (continuousOn_const.mul (hζ'.div (hζc.sub continuousOn_const) h1)))
    (G := fun t => kzG0 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ t)) (fun t ht => ?_) ha hb
    (component_zero_kzG0 _ _ _)
  have h2 := dHasDerivAt_kzG0_comp_of_mem_lens (𝒜 := 𝒜) (∑ q, α q • τ q) (∑ q, β q • τ q) (hζ t ht)
    (hlens t ht)
  have e : (∑ q, (α q * (ζ' t / ζ t) + β q * (ζ' t / (ζ t - 1))) • τ q) =
      (ζ' t / ζ t) • (∑ q, α q • τ q) + (ζ' t / (ζ t - 1)) • ∑ q, β q • τ q := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by
      rw [add_smul, smul_smul, smul_smul, mul_comm (α q), mul_comm (β q)]
  have e' : GradedCompletion.ofHomogeneous 𝒜 1
        (∑ q, (α q * (ζ' t / ζ t) + β q * (ζ' t / (ζ t - 1))) • τ q) *
        kzG0 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ t) =
      ζ' t • (kzOmega (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ t) *
        kzG0 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ t)) := by
    rw [e, map_add, map_smul, map_smul, kzOmega, ← smul_mul_assoc, smul_add, smul_smul,
      smul_smul, div_eq_mul_inv, div_eq_mul_inv]
  rw [e']
  exact h2

/-- The holonomy of the three-point connection along a path in the domain between `0` and `1`,
through the solution normalised at `1` at the upper end: it is `G₁(ζ a) Φ G₀(ζ b)⁻¹`. -/
theorem wordSeries_iterInt_threePoint_up (τ : Q → 𝒜 1) (α β : Q → ℂ) {I : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) {ζ ζ' : ℝ → ℂ} (hζ : ∀ t ∈ I, HasDerivAt ζ (ζ' t) t)
    (hζ' : ContinuousOn ζ' I) (hlens : ∀ t ∈ I, ζ t ∈ lens) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) :
    wordSeries τ (fun l =>
        iterInt (fun q t => α q * (ζ' t / ζ t) + β q * (ζ' t / (ζ t - 1))) l a b) =
      kzG1 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ a) *
        kzPhi (∑ q, α q • τ q) (∑ q, β q • τ q) *
        Ring.inverse (kzG0 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ b)) := by
  rw [wordSeries_iterInt_threePoint τ α β hI hIc hζ hζ' hlens ha hb,
    kzG0_eq_kzG1_mul_kzPhi _ _ (hlens a ha)]

/-- The holonomy of the three-point connection along a path in the domain between `0` and `1`,
through the solution normalised at `1` at the lower end: it is `G₀(ζ a) Φ⁻¹ G₁(ζ b)⁻¹`, and
the inverse of `Φ(a, b)` is `Φ(b, a)`. -/
theorem wordSeries_iterInt_threePoint_down (τ : Q → 𝒜 1) (α β : Q → ℂ) {I : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) {ζ ζ' : ℝ → ℂ} (hζ : ∀ t ∈ I, HasDerivAt ζ (ζ' t) t)
    (hζ' : ContinuousOn ζ' I) (hlens : ∀ t ∈ I, ζ t ∈ lens) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) :
    wordSeries τ (fun l =>
        iterInt (fun q t => α q * (ζ' t / ζ t) + β q * (ζ' t / (ζ t - 1))) l a b) =
      kzG0 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ a) *
        kzPhi (∑ q, β q • τ q) (∑ q, α q • τ q) *
        Ring.inverse (kzG1 (∑ q, α q • τ q) (∑ q, β q • τ q) (ζ b)) := by
  rw [wordSeries_iterInt_threePoint τ α β hI hIc hζ hζ' hlens ha hb, mul_assoc]
  congr 1
  refine inverse_eq_of_component_zero_of_mul_eq_one (component_zero_kzG0 _ _ _) ?_
  rw [kzG0_eq_kzG1_mul_kzPhi _ _ (hlens b hb), mul_assoc, ← mul_assoc (kzPhi _ _),
    kzPhi_swap_mul, one_mul, mul_inverse (component_zero_kzG1 _ _ _)]

/-- **A slide from a cluster to a strand.**  Let the paths `ζ ε` run in the domain between `0`
and `1` from `u ε` at the lower level `b ε` to `1 - v ε` at the upper level `a ε`, where `u`
and `v` are negligible with tempered logarithms.  Then the holonomy of the three-point
connection with the forms `α q ζ'/ζ + β q ζ'/(ζ - 1)` is asymptotically equal to
`exp (log (v ε) b) Φ(a, b) exp (-log (u ε) a)`, with `a = ∑ α_q τ_q` and `b = ∑ β_q τ_q`. -/
theorem asympEq_slabHol_threePoint_up (τ : Q → 𝒜 1) (α β : Q → ℂ) {ζ ζ' : ℝ → ℝ → ℂ}
    {a b : ℝ → ℝ} {u v : ℝ → ℂ}
    (hpath : ∀ᶠ ε in 𝓝[>] 0, ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ a ε ∈ I ∧ b ε ∈ I ∧
      (∀ t ∈ I, HasDerivAt (ζ ε) (ζ' ε t) t) ∧ ContinuousOn (ζ' ε) I ∧ ∀ t ∈ I, ζ ε t ∈ lens)
    (hb : ∀ᶠ ε in 𝓝[>] 0, ζ ε (b ε) = u ε) (ha : ∀ᶠ ε in 𝓝[>] 0, ζ ε (a ε) = 1 - v ε)
    (hu : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hv : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq 𝒜
      (slabHol τ (fun q ε t => α q * (ζ' ε t / ζ ε t) + β q * (ζ' ε t / (ζ ε t - 1))) a b)
      fun ε => expS (∑ q, β q • τ q) (Complex.log (v ε)) *
        kzPhi (∑ q, α q • τ q) (∑ q, β q • τ q) *
        expS (∑ q, α q • τ q) (-Complex.log (u ε)) := by
  refine (AsympEq.of_eventuallyEq ?_).trans
    (asympEq_kzG1_mul_kzPhi_mul_inverse_kzG0 _ _ hu hlogu hv hlogv)
  filter_upwards [hpath, hb, ha] with ε ⟨I, hI, hIc, haI, hbI, hζ, hζ', hlens⟩ hbε haε
  show wordSeries τ (fun l => iterInt
    (fun q t => α q * (ζ' ε t / ζ ε t) + β q * (ζ' ε t / (ζ ε t - 1))) l (a ε) (b ε)) = _
  rw [wordSeries_iterInt_threePoint_up τ α β hI hIc hζ hζ' hlens haI hbI, hbε, haε]

/-- **A slide from a strand to a cluster.**  Let the paths `ζ ε` run in the domain between `0`
and `1` from `1 - v ε` at the lower level `b ε` to `u ε` at the upper level `a ε`, where `u`
and `v` are negligible with tempered logarithms.  Then the holonomy of the three-point
connection with the forms `α q ζ'/ζ + β q ζ'/(ζ - 1)` is asymptotically equal to
`exp (log (u ε) a) Φ(b, a) exp (-log (v ε) b)`, with `a = ∑ α_q τ_q` and `b = ∑ β_q τ_q`. -/
theorem asympEq_slabHol_threePoint_down (τ : Q → 𝒜 1) (α β : Q → ℂ) {ζ ζ' : ℝ → ℝ → ℂ}
    {a b : ℝ → ℝ} {u v : ℝ → ℂ}
    (hpath : ∀ᶠ ε in 𝓝[>] 0, ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ a ε ∈ I ∧ b ε ∈ I ∧
      (∀ t ∈ I, HasDerivAt (ζ ε) (ζ' ε t) t) ∧ ContinuousOn (ζ' ε) I ∧ ∀ t ∈ I, ζ ε t ∈ lens)
    (hb : ∀ᶠ ε in 𝓝[>] 0, ζ ε (b ε) = 1 - v ε) (ha : ∀ᶠ ε in 𝓝[>] 0, ζ ε (a ε) = u ε)
    (hu : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hv : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq 𝒜
      (slabHol τ (fun q ε t => α q * (ζ' ε t / ζ ε t) + β q * (ζ' ε t / (ζ ε t - 1))) a b)
      fun ε => expS (∑ q, α q • τ q) (Complex.log (u ε)) *
        kzPhi (∑ q, β q • τ q) (∑ q, α q • τ q) *
        expS (∑ q, β q • τ q) (-Complex.log (v ε)) := by
  refine (AsympEq.of_eventuallyEq ?_).trans
    (asympEq_kzG0_mul_kzPhi_mul_inverse_kzG1 _ _ hu hlogu hv hlogv)
  filter_upwards [hpath, hb, ha] with ε ⟨I, hI, hIc, haI, hbI, hζ, hζ', hlens⟩ hbε haε
  show wordSeries τ (fun l => iterInt
    (fun q t => α q * (ζ' ε t / ζ ε t) + β q * (ζ' ε t / (ζ ε t - 1))) l (a ε) (b ε)) = _
  rw [wordSeries_iterInt_threePoint_down τ α β hI hIc hζ hζ' hlens haI hbI, hbε, haε]

end Plat

end Kontsevich

end
