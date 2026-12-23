import Canon.Lemmas.OblomkovRozansky.StabilisationOperators
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.ConvolutionRank

/-!
# Exponents of characters

The characters of the tori in a rational representation are regular, so that along a one-parameter
subgroup they are integer powers of the parameter.

## Main definitions

* `FurtherNotions.OblomkovRozansky.cocharacter`: a one-parameter subgroup of `T^ℓ × T_sc`.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_exponent`: the exponents.
* `FurtherNotions.OblomkovRozansky.comp_strongProj_mem`: the regularity.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The one-parameter subgroup of `T^ℓ × T_sc` with given exponents. -/
def cocharacter (G : Type) [Group G] (a : Fin ℓ → Fin n → ℤ) (b c : ℤ) :
    ℂˣ →* StrongGroup G n ℓ where
  toFun s := (1, fun k i => s ^ a k i, (s ^ b, s ^ c))
  map_one' := by
    simp only [one_zpow]
    rfl
  map_mul' s t := by
    simp only [mul_zpow]
    exact Prod.ext (one_mul 1).symm rfl

/-- A regular function on the diagonals, extended to `B`. -/
theorem comp_strongProj_mem {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun h => f (strongIncl G n ℓ (strongProj G n ℓ h))) ∈ equivGroupRing R₀ n ℓ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, hb, rfl⟩ | ⟨⟨k, p, q⟩, rfl⟩) | ⟨⟨k, p⟩, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨b, hb, rfl⟩)))
    · obtain rfl | h := eq_or_ne p q
      · simpa [strongIncl, strongProj_apply] using copyEntry_mem k p
      · convert (equivGroupRing R₀ n ℓ).zero_mem using 1
        exact funext fun g => by simp [strongIncl, strongProj_apply, diagonal_apply_ne _ h]
    · simpa [strongIncl, strongProj_apply] using copyEntry_inv_mem k p
    · rcases hx with rfl | rfl | rfl | rfl <;>
        exact Algebra.subset_adjoin (Or.inr (by simp [strongIncl, strongProj_apply]))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem comp_cocharacter_mem {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ)
    (a : Fin ℓ → Fin n → ℤ) (b c : ℤ) :
    (fun t : Fin 1 → ℂˣ => f (strongIncl G n ℓ (cocharacter G a b c (t 0)))) ∈ laurentSpan 1 := by
  have key : ∀ ν : ℤ, (fun t : Fin 1 → ℂˣ => ((t 0 : ℂˣ) : ℂ) ^ ν) ∈ laurentSpan 1 := fun ν => by
    simpa using monomial_mem_laurentSpan fun _ : Fin 1 => ν
  induction hf using Algebra.adjoin_induction with
  | algebraMap r => exact const_mem_laurentSpan r
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul hx hy))
    rintro _ ⟨_, ⟨ν, rfl⟩, _, ⟨ν', rfl⟩, rfl⟩
    exact ⟨ν + ν', funext fun t => by simp [zpow_add₀]⟩
  | mem x hx =>
    rcases hx with ((⟨b, -, rfl⟩ | ⟨⟨k, p, q⟩, rfl⟩) | ⟨⟨k, p⟩, rfl⟩) | hx
    · exact const_mem_laurentSpan (b 1)
    · obtain rfl | h := eq_or_ne p q
      · simpa [strongIncl, cocharacter] using key (a k p)
      · simpa [strongIncl, cocharacter, diagonal_apply_ne _ h] using const_mem_laurentSpan 0
    · simpa [strongIncl, cocharacter] using key (-a k p)
    · rcases hx with rfl | rfl | rfl | rfl
      · simpa [strongIncl, cocharacter] using key b
      · simpa [strongIncl, cocharacter] using key (-b)
      · simpa [strongIncl, cocharacter] using key c
      · simpa [strongIncl, cocharacter] using key (-c)

/-- Along a one-parameter subgroup, a regular character is an integer power. -/
theorem exists_exponent {χ : StrongGroup G n ℓ →* ℂˣ} {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) (h : ∀ s, f (strongIncl G n ℓ s) = χ s)
    (a : Fin ℓ → Fin n → ℤ) (b c : ℤ) : ∃ e : ℤ, ∀ s, (χ (cocharacter G a b c s) : ℂ) = s ^ e := by
  obtain ⟨ν, hν⟩ := exists_exponents (n := 1) (θ := (Units.coeHom ℂ).comp
    (χ.comp ((cocharacter G a b c).comp (Pi.evalMonoidHom (fun _ => ℂˣ) 0)))) (by
      convert comp_cocharacter_mem hf a b c using 1
      exact funext fun t => (h _).symm)
  exact ⟨ν 0, fun s => by simpa using hν fun _ => s⟩

end FurtherNotions.OblomkovRozansky
