/-
Semilinear ring homomorphisms over a substitution of a multiple of the variable.
-/
import Canon.Lemmas.Hadic.Semilinear

/-!
# Semilinear maps over a substitution of a multiple of the variable

Let `σ : k₀⟦X⟧ → k⟦X⟧` be a ring homomorphism that carries the variable to a multiple `c X` of the
variable, where `c` need not be a unit: for example the substitution `X ↦ X ^ 2`.  A complete
`k⟦X⟧`-algebra is then also complete over `k₀⟦X⟧`, acting through `σ`.  So a semilinear ring
homomorphism into a complete algebra extends to the completion of its source, and two semilinear
ring homomorphisms induce one between the completed tensor products.

## Main statements

* `Hadic.isAdicComplete_compHom_of_mul`: completeness over `k₀⟦X⟧`.
* `Hadic.exists_ringHom_completion_of_mul`: the extension to the completion.
* `Hadic.exists_ringHom_completedTensor_of_mul`: the completed tensor product of two semilinear
  ring homomorphisms.
-/

open PowerSeries TensorProduct

namespace Hadic

section CompHom

variable {R₀ R : Type*} [CommRing R₀] [CommRing R] (σ : R₀ →+* R) {h₀ : R₀} {h c : R}
  {B : Type*} [Ring B] [Algebra R B]

/-- If `σ` carries `h₀` to a multiple of `h`, an `R`-algebra that is complete for the ideal `(h)`
is complete for the ideal `(h₀)` when `R₀` acts on it through `σ`. -/
theorem isAdicComplete_compHom_of_mul (hσ : σ h₀ = c * h) [IsAdicComplete (Ideal.span {h}) B] :
    @IsAdicComplete R₀ _ (Ideal.span {h₀}) B _ (Algebra.compHom B σ).toModule := by
  let : Algebra R₀ B := Algebra.compHom B σ
  have hpow : ∀ (n : ℕ) (y : B), h₀ ^ n • y = h ^ n • c ^ n • y := fun n y => by
    change σ (h₀ ^ n) • y = _
    rw [map_pow, hσ, mul_pow, mul_comm, mul_smul]
  have h1 : IsHausdorff (Ideal.span {h₀}) B := (isHausdorff_span_iff h₀).2 fun x hx =>
    (isHausdorff_span_iff h).1 inferInstance x fun n => by
      obtain ⟨y, hy⟩ := hx n
      exact ⟨c ^ n • y, by rw [hy, hpow]⟩
  have h2 : IsPrecomplete (Ideal.span {h₀}) B := (isPrecomplete_span_iff h₀).2 fun b => by
    choose L hL using fun n => (isPrecomplete_span_iff (M := B) h).1 inferInstance
      fun j => c ^ j • b (n + j)
    refine ⟨L 0, fun n => ⟨L n, ?_⟩⟩
    rw [← sub_eq_zero]
    refine (isHausdorff_span_iff h).1 inferInstance _ fun m => ?_
    obtain ⟨y, hy⟩ := hL 0 (n + m)
    obtain ⟨z, hz⟩ := hL n m
    refine ⟨h ^ n • y - h ^ n • c ^ n • z, ?_⟩
    have e : ∑ i ∈ Finset.range (n + m), h ^ i • c ^ i • b (0 + i) =
        ∑ i ∈ Finset.range n, h₀ ^ i • b i +
          h₀ ^ n • ∑ j ∈ Finset.range m, h ^ j • c ^ j • b (n + j) := by
      rw [Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [zero_add, hpow]
      · rw [hpow, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [zero_add, pow_add, pow_add, mul_smul, mul_smul, smul_comm (c ^ n) (h ^ j)]
    rw [e] at hy
    rw [eq_add_of_sub_eq hy, eq_add_of_sub_eq hz, smul_add, hpow n (h ^ m • z), pow_add,
      mul_smul, smul_sub, smul_comm (h ^ m) (h ^ n), smul_comm (h ^ m) (h ^ n),
      smul_comm (h ^ m) (c ^ n)]
    abel
  exact { h1, h2 with }

end CompHom

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧}
  (hσ : σ X = c * X)

include hσ in
/-- A semilinear ring homomorphism into a complete algebra extends to the completion of its
source, as a semilinear ring homomorphism. -/
theorem exists_ringHom_completion_of_mul {S₀ : Type*} [Ring S₀] [Algebra k₀⟦X⟧ S₀]
    {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (φ : S₀ →+* B) (hφ : ∀ (r : k₀⟦X⟧) (s : S₀), φ (r • s) = σ r • φ s) :
    ∃ Φ : completion k₀ S₀ →+* B,
      (∀ (r : k₀⟦X⟧) (x : completion k₀ S₀), Φ (r • x) = σ r • Φ x) ∧
        ∀ s : S₀, Φ (toCompletion k₀ S₀ s) = φ s := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B σ
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B := isAdicComplete_compHom_of_mul σ hσ
  let φ' : S₀ →ₐ[k₀⟦X⟧] B :=
    { φ with
      commutes' := fun r => by
        have h := hφ r 1
        rw [map_one] at h
        change φ (algebraMap k₀⟦X⟧ S₀ r) = algebraMap k₀⟦X⟧ B r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact h }
  exact ⟨(completionLift k₀ φ').toRingHom, fun r x => map_smul (completionLift k₀ φ') r x,
    fun s => completionLift_toCompletion k₀ φ' s⟩

include hσ in
/-- The completed tensor product `Θ ⊗̂ Θ'` of two semilinear ring homomorphisms: a semilinear
ring homomorphism between the completed tensor products that sends `a ⊗̂ b` to
`Θ a ⊗̂ Θ' b`. -/
theorem exists_ringHom_completedTensor_of_mul
    {A₀ A₀' : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] [Ring A₀'] [Algebra k₀⟦X⟧ A₀']
    {A A' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A']
    (Θ : A₀ →+* A) (hΘ : ∀ (r : k₀⟦X⟧) (x : A₀), Θ (r • x) = σ r • Θ x)
    (Θ' : A₀' →+* A') (hΘ' : ∀ (r : k₀⟦X⟧) (x : A₀'), Θ' (r • x) = σ r • Θ' x) :
    ∃ Θ₂ : completedTensor k₀ A₀ A₀' →+* completedTensor k A A',
      (∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀'), Θ₂ (r • x) = σ r • Θ₂ x) ∧
        ∀ (a : A₀) (b : A₀'), Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ' b) := by
  let : Algebra k₀⟦X⟧ (completedTensor k A A') := Algebra.compHom _ σ
  let f₁ : A₀ →ₐ[k₀⟦X⟧] completedTensor k A A' :=
    { (inl k A A').toRingHom.comp Θ with
      commutes' := fun r => by
        have h := hΘ r 1
        rw [map_one] at h
        change inl k A A' (Θ (algebraMap k₀⟦X⟧ A₀ r)) = algebraMap k⟦X⟧ _ (σ r)
        rw [Algebra.algebraMap_eq_smul_one, h, map_smul, map_one,
          Algebra.algebraMap_eq_smul_one] }
  let f₂ : A₀' →ₐ[k₀⟦X⟧] completedTensor k A A' :=
    { (inr k A A').toRingHom.comp Θ' with
      commutes' := fun r => by
        have h := hΘ' r 1
        rw [map_one] at h
        change inr k A A' (Θ' (algebraMap k₀⟦X⟧ A₀' r)) = algebraMap k⟦X⟧ _ (σ r)
        rw [Algebra.algebraMap_eq_smul_one, h, map_smul, map_one,
          Algebra.algebraMap_eq_smul_one] }
  have hcomm : ∀ (a : A₀) (b : A₀'), Commute (f₁ a) (f₂ b) := fun a b => by
    change inl k A A' (Θ a) * inr k A A' (Θ' b) = inr k A A' (Θ' b) * inl k A A' (Θ a)
    rw [inl_mul_inr, inr_mul_inl]
  obtain ⟨Θ₂, h1, h2⟩ := exists_ringHom_completion_of_mul σ hσ
    (Algebra.TensorProduct.lift f₁ f₂ hcomm).toRingHom
    fun r s => map_smul (Algebra.TensorProduct.lift f₁ f₂ hcomm) r s
  refine ⟨Θ₂, h1, fun a b => ?_⟩
  rw [tmul, h2]
  change Algebra.TensorProduct.lift f₁ f₂ hcomm (a ⊗ₜ[k₀⟦X⟧] b) = _
  rw [Algebra.TensorProduct.lift_tmul]
  exact inl_mul_inr k (Θ a) (Θ' b)

end Hadic
