import Canon.Lemmas.ComplementaryLemmas.TraceClass.Kernel
import Canon.Lemmas.FurtherNotions.FredholmK.Copies

/-!
# Parseval families

## Main definitions

* `FurtherNotions.coords`: the pairings of a vector with those of a Parseval family, as an element of
  the space of square summable families.

## Main results

* `FurtherNotions.exists_hasSum_norm_inner_sq`: a separable Hilbert space has a Parseval sequence.
-/

noncomputable section

open scoped InnerProductSpace

namespace FurtherNotions

section Coords

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {f : ι → V}
  (hf : ∀ v, HasSum (fun i => ‖⟪f i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2))

/-- The pairings of a vector with those of a Parseval family, as a linear map. -/
def coordsₗ : V →ₗ[ℂ] Copies ι ℂ where
  toFun v := Copies.mk (fun i => ⟪f i, v⟫_ℂ) (hf v).summable
  map_add' _ _ := Copies.ext fun _ => inner_add_right _ _ _
  map_smul' _ _ := Copies.ext fun _ => inner_smul_right _ _ _

/-- The pairings of a vector with those of a Parseval family. -/
def coords : V →L[ℂ] Copies ι ℂ :=
  (coordsₗ hf).mkContinuous 1 fun v => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact ((Copies.hasSum_norm_sq (coordsₗ hf v)).unique (hf v)).le

end Coords

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V]

/-- **A separable Hilbert space has a Parseval sequence.** -/
theorem exists_hasSum_norm_inner_sq :
    ∃ f : ℕ → V, ∀ v, HasSum (fun n => ‖⟪f n, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ V
  have := ComplementaryLemmas.TraceClass.countable_of_orthonormal b.orthonormal
  obtain ⟨e, he⟩ := exists_injective_nat w
  refine ⟨Function.extend e b 0, fun v => (he.hasSum_iff fun n hn => ?_).1 ?_⟩
  · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hn ⟨i, hi⟩]
    simp
  · have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v v)
    rw [inner_self_eq_norm_sq_to_K] at h
    simp only [Function.comp_def, he.extend_apply]
    convert h using 2 with i
    · rw [← inner_conj_symm v, Complex.conj_mul']
      exact_mod_cast rfl
    · exact_mod_cast rfl

end FurtherNotions
