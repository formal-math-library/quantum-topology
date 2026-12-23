/-
The normalised solutions of the reduced Knizhnik–Zamolodchikov equation near their singular
points, as tempered families, and along real paths.
-/
import Canon.Lemmas.KZAssociator.AsymptoticMaps
import Canon.Lemmas.KZAssociator.Solutions

/-!
# The normalised solutions near the singular points

The solution `G₀(z) = P(z) exp (log z a)` of the reduced Knizhnik–Zamolodchikov equation
`G' = (a / z + b / (z - 1)) G` differs from `exp (log z a)` by the factor `P(z)`, a power series
with `P(0) = 1`.  Hence along a family of points `u ε` that tends to `0` like a power of `ε`
the family `G₀(u ε)` is asymptotically equal, in the sense of
`Canon.Lemmas.KZAssociator.Asymptotic`, to `exp (log (u ε) a)`; likewise `G₁(1 - u ε)` is
asymptotically equal to `exp (log (u ε) b)`.

Along a differentiable path `ζ` in the domain between the singular points the function
`G₀ ∘ ζ` solves the pulled back equation `T' = ζ' (a / ζ + b / (ζ - 1)) T`.

## Main results

* `KZAssociator.asympEq_kzG0`, `KZAssociator.asympEq_kzG1`: the asymptotics of the normalised
  solutions at their singular points.
* `KZAssociator.asympEq_inverse_kzG0`, `KZAssociator.asympEq_inverse_kzG1`: the same for their
  inverses.
* `KZAssociator.asympEq_kzG1_mul_kzPhi_mul_inverse_kzG0`,
  `KZAssociator.asympEq_kzG0_mul_kzPhi_mul_inverse_kzG1`: the transport between the two singular
  points is asymptotically the associator between two exponentials.
* `KZAssociator.dHasDerivAt_kzG0_comp_of_mem_lens`: the equation along a path.
-/

open Filter Topology Asymptotics

noncomputable section

namespace KZAssociator

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- Along a negligible family of points the power series factor `P` of the formal solution
differs from `1` by a negligible family. -/
theorem isNegligible_solP_sub_one (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A))
    {u : ℝ → ℂ} (hu : u ∈ negligible) : IsNegligible 𝒜 fun ε => solP a ρ (u ε) - 1 := by
  intro d ℓ
  have hd := wHasDerivAt_psum (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d) (z := 0) (by simp)
  have hO := (hd ℓ).isBigO_sub
  have hut : Tendsto u (𝓝[>] 0) (𝓝 0) := tendsto_zero_of_mem_negligible hu
  have h1 := hO.comp_tendsto hut
  obtain ⟨α, hα, huO⟩ := hu
  refine ⟨α, hα, ?_⟩
  have h2 : (fun ε => ℓ (GradedCompletion.component 𝒜 d (solP a ρ (u ε) - 1))) =
      (fun z => ℓ (psum (coef a ρ d) z) - ℓ (psum (coef a ρ d) 0)) ∘ u := by
    funext ε
    have h3 : psum (coef a ρ d) 0 = GradedCompletion.component 𝒜 d (1 : GradedCompletion 𝒜) := by
      rw [← solP_zero a ρ, component_solP]
    rw [Function.comp_apply, h3, map_sub, map_sub, component_solP]
  rw [h2]
  refine h1.trans ?_
  have h4 : ((fun z : ℂ => z - 0) ∘ u) = u := funext fun ε => sub_zero _
  rw [h4]
  exact huO

/-- Along a negligible family of points `u ε` whose logarithms are tempered, the formal
solution `P(z) exp (log z a)` is asymptotically equal to `exp (log (u ε) a)`. -/
theorem asympEq_solG (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) {u : ℝ → ℂ}
    (hu : u ∈ negligible) (hlog : (fun ε => Complex.log (u ε)) ∈ tempered) :
    AsympEq 𝒜 (fun ε => solG a ρ (u ε)) fun ε => expS a (Complex.log (u ε)) := by
  have h := (isNegligible_solP_sub_one a hρ hu).mul_isTempered (isTempered_expS a hlog)
  have e : (fun ε => solG a ρ (u ε) - expS a (Complex.log (u ε))) =
      fun ε => (solP a ρ (u ε) - 1) * expS a (Complex.log (u ε)) := funext fun ε => by
    rw [solG, sub_mul, one_mul]
  unfold AsympEq
  rw [e]
  exact h

/-- **The solution normalised at `0`, near `0`.**  Along a negligible family of points `u ε`
whose logarithms are tempered, `G₀(u ε)` is asymptotically equal to `exp (log (u ε) a)`. -/
theorem asympEq_kzG0 (a b : 𝒜 1) {u : ℝ → ℂ} (hu : u ∈ negligible)
    (hlog : (fun ε => Complex.log (u ε)) ∈ tempered) :
    AsympEq 𝒜 (fun ε => kzG0 a b (u ε)) fun ε => expS a (Complex.log (u ε)) :=
  asympEq_solG a (wConv_const_neg b) hu hlog

/-- **The solution normalised at `1`, near `1`.**  Along a negligible family `u ε` whose
logarithms are tempered, `G₁(1 - u ε)` is asymptotically equal to `exp (log (u ε) b)`. -/
theorem asympEq_kzG1 (a b : 𝒜 1) {u : ℝ → ℂ} (hu : u ∈ negligible)
    (hlog : (fun ε => Complex.log (u ε)) ∈ tempered) :
    AsympEq 𝒜 (fun ε => kzG1 a b (1 - u ε)) fun ε => expS b (Complex.log (u ε)) := by
  have h := asympEq_kzG0 b a hu hlog
  have e : (fun ε => kzG1 a b (1 - u ε)) = fun ε => kzG0 b a (u ε) := funext fun ε => by
    rw [kzG1, sub_sub_cancel]
  rw [e]
  exact h

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- A right inverse of a series with constant term `1` is its inverse. -/
theorem inverse_eq_of_component_zero_of_mul_eq_one {S W : GradedCompletion 𝒜}
    (h0 : GradedCompletion.component 𝒜 0 S = 1) (h : S * W = 1) : Ring.inverse S = W := by
  calc Ring.inverse S = Ring.inverse S * (S * W) := by rw [h, mul_one]
    _ = W := by rw [← mul_assoc, inverse_mul h0, one_mul]

/-- Near `0` the inverse of the solution normalised at `0` is asymptotically equal to
`exp (-log (u ε) a)`. -/
theorem asympEq_inverse_kzG0 (a b : 𝒜 1) {u : ℝ → ℂ} (hu : u ∈ negligible)
    (hlog : (fun ε => Complex.log (u ε)) ∈ tempered) :
    AsympEq 𝒜 (fun ε => Ring.inverse (kzG0 a b (u ε))) fun ε => expS a (-Complex.log (u ε)) := by
  have h := (asympEq_kzG0 a b hu hlog).inverse (isTempered_expS a hlog)
    (fun ε => component_zero_kzG0 a b (u ε)) (fun ε => component_zero_expS a _)
  simp only [inverse_expS] at h
  exact h

/-- Near `1` the inverse of the solution normalised at `1` is asymptotically equal to
`exp (-log (u ε) b)`. -/
theorem asympEq_inverse_kzG1 (a b : 𝒜 1) {u : ℝ → ℂ} (hu : u ∈ negligible)
    (hlog : (fun ε => Complex.log (u ε)) ∈ tempered) :
    AsympEq 𝒜 (fun ε => Ring.inverse (kzG1 a b (1 - u ε)))
      fun ε => expS b (-Complex.log (u ε)) := by
  have h := (asympEq_kzG1 a b hu hlog).inverse (isTempered_expS b hlog)
    (fun ε => component_zero_kzG1 a b (1 - u ε)) (fun ε => component_zero_expS b _)
  simp only [inverse_expS] at h
  exact h

/-- **The transport from near `0` to near `1`.**  For negligible families `u ε`, `v ε` with
tempered logarithms, `G₁(1 - v ε) Φ(a, b) G₀(u ε)⁻¹`, the value at `1 - v ε` of the solution
that is `1` at `u ε`, is asymptotically equal to
`exp (log (v ε) b) Φ(a, b) exp (-log (u ε) a)`. -/
theorem asympEq_kzG1_mul_kzPhi_mul_inverse_kzG0 (a b : 𝒜 1) {u v : ℝ → ℂ}
    (hu : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hv : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq 𝒜 (fun ε => kzG1 a b (1 - v ε) * kzPhi a b * Ring.inverse (kzG0 a b (u ε)))
      fun ε => expS b (Complex.log (v ε)) * kzPhi a b * expS a (-Complex.log (u ε)) := by
  have hneg : (fun ε => -Complex.log (u ε)) ∈ tempered := tempered.neg_mem hlogu
  exact (((asympEq_kzG1 a b hv hlogv).mul_const (kzPhi a b)).mul
    (asympEq_inverse_kzG0 a b hu hlogu)
    ((isTempered_expS b hlogv).mul (isTempered_const (kzPhi a b))) (isTempered_expS a hneg))

/-- **The transport from near `1` to near `0`.**  For negligible families `u ε`, `v ε` with
tempered logarithms, `G₀(u ε) Φ(b, a) G₁(1 - v ε)⁻¹`, the value at `u ε` of the solution that
is `1` at `1 - v ε`, is asymptotically equal to
`exp (log (u ε) a) Φ(b, a) exp (-log (v ε) b)`. -/
theorem asympEq_kzG0_mul_kzPhi_mul_inverse_kzG1 (a b : 𝒜 1) {u v : ℝ → ℂ}
    (hu : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hv : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq 𝒜 (fun ε => kzG0 a b (u ε) * kzPhi b a * Ring.inverse (kzG1 a b (1 - v ε)))
      fun ε => expS a (Complex.log (u ε)) * kzPhi b a * expS b (-Complex.log (v ε)) := by
  have hneg : (fun ε => -Complex.log (v ε)) ∈ tempered := tempered.neg_mem hlogv
  exact (((asympEq_kzG0 a b hu hlogu).mul_const (kzPhi b a)).mul
    (asympEq_inverse_kzG1 a b hv hlogv)
    ((isTempered_expS a hlogu).mul (isTempered_const (kzPhi b a))) (isTempered_expS b hneg))

section Path

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The solution normalised at `0` along a path in the domain between the singular points. -/
theorem dHasDerivAt_kzG0_comp_of_mem_lens (a b : 𝒜 1) {ζ : 𝕜 → ℂ} {ζ' : ℂ} {t : 𝕜}
    (hζ : HasDerivAt ζ ζ' t) (ht : ζ t ∈ lens) :
    DHasDerivAt 𝒜 (fun s => kzG0 a b (ζ s)) (ζ' • (kzOmega a b (ζ t) * kzG0 a b (ζ t))) t :=
  (dHasDerivAt_kzG0_of_mem_lens a b ht).scomp hζ

end Path

end KZAssociator

end
