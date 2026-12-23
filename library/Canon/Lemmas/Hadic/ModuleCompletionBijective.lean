/-
A criterion for the extension of a linear map to the h-adic completion to be bijective.
-/
import Canon.Lemmas.Hadic.Basic
import Canon.Lemmas.Hadic.ModuleCompletion

/-!
# Bijectivity of the extension of a linear map to the completion

Let `Ψ : M → N` be a linear map of modules over `k⟦X⟧` into a separated and complete module on
which multiplication by `X` is injective.  Its extension to the `h`-adic completion of `M` is
bijective as soon as `Ψ` is surjective modulo `X` and every element whose image is a multiple
of `X` is a multiple of `X`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] {N : Type*}
  [AddCommGroup N] [Module k⟦X⟧ N] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) N]

/-- The extension to the completion of a linear map `Ψ : M → N` into a separated and complete
module on which multiplication by `X` is injective is bijective, if every element of `N` is the
image of an element of `M` up to a multiple of `X`, and every element of `M` whose image is a
multiple of `X` is a multiple of `X`. -/
theorem moduleCompletionLift_bijective (Ψ : M →ₗ[k⟦X⟧] N)
    (hX : ∀ b : N, (X : k⟦X⟧) • b = 0 → b = 0)
    (hsurj : ∀ b : N, ∃ (m : M) (b' : N), b = Ψ m + (X : k⟦X⟧) • b')
    (hinj : ∀ m : M, (∃ b : N, Ψ m = (X : k⟦X⟧) • b) → ∃ m' : M, m = (X : k⟦X⟧) • m') :
    Function.Bijective (moduleCompletionLift k Ψ) := by
  have hX' : ∀ b b' : N, (X : k⟦X⟧) • b = (X : k⟦X⟧) • b' → b = b' := fun b b' h =>
    sub_eq_zero.1 (hX _ (by rw [smul_sub, h, sub_self]))
  -- divisibility by every power of `X` is detected by `Ψ`
  have hpow : ∀ (n : ℕ) (m : M), (∃ b : N, Ψ m = (X : k⟦X⟧) ^ n • b) →
      ∃ m' : M, m = (X : k⟦X⟧) ^ n • m' := by
    intro n
    induction n with
    | zero => exact fun m _ => ⟨m, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      rintro m ⟨b, hb⟩
      obtain ⟨m₁, rfl⟩ := hinj m ⟨(X : k⟦X⟧) ^ n • b, by rw [hb, pow_succ', mul_smul]⟩
      obtain ⟨m₂, rfl⟩ := ih m₁ ⟨b, hX' _ _ (by rw [← map_smul, hb, pow_succ', mul_smul])⟩
      exact ⟨m₂, by rw [pow_succ', mul_smul]⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance x fun n => ?_
    obtain ⟨v, y, rfl⟩ := exists_eq_toModuleCompletion_add_smul k M x n
    rw [map_add, moduleCompletionLift_toModuleCompletion, map_smul] at hx
    obtain ⟨v', rfl⟩ := hpow n v ⟨-moduleCompletionLift k Ψ y, by
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_left hx⟩
    exact ⟨toModuleCompletion k M v' + y, by rw [smul_add, map_smul]⟩
  · intro b
    choose σ τ hστ using hsurj
    have hc : ∀ n : ℕ, b = ∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • Ψ (σ (τ^[i] b)) +
        (X : k⟦X⟧) ^ n • τ^[n] b := by
      intro n
      induction n with
      | zero => rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_smul]; rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, add_assoc, Function.iterate_succ_apply', pow_succ, mul_smul,
          ← smul_add, ← hστ (τ^[n] b)]
        exact ih
    refine ⟨hsum (X : k⟦X⟧) fun i => toModuleCompletion k M (σ (τ^[i] b)), ?_⟩
    rw [← sub_eq_zero]
    refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
    obtain ⟨y, hy⟩ := hsum_spec (X : k⟦X⟧) (fun i => toModuleCompletion k M (σ (τ^[i] b))) n
    refine ⟨moduleCompletionLift k Ψ y - τ^[n] b, ?_⟩
    have hA : moduleCompletionLift k Ψ
        (hsum (X : k⟦X⟧) fun i => toModuleCompletion k M (σ (τ^[i] b))) =
        (X : k⟦X⟧) ^ n • moduleCompletionLift k Ψ y +
          ∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • Ψ (σ (τ^[i] b)) := by
      rw [eq_add_of_sub_eq hy, map_add, map_smul, map_sum]
      simp only [map_smul, moduleCompletionLift_toModuleCompletion]
    rw [hA, smul_sub]
    refine (congrArg (fun z => (X : k⟦X⟧) ^ n • moduleCompletionLift k Ψ y +
      ∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • Ψ (σ (τ^[i] b)) - z) (hc n)).trans ?_
    abel

end Hadic
