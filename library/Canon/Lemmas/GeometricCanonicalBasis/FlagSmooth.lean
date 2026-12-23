import Canon.Lemmas.GeometricCanonicalBasis.AffineSpaceSmooth
import Canon.Lemmas.GeometricCanonicalBasis.FlagFamily

/-!
# The variety of representations with a stable flag is smooth

It is covered by affine spaces whose dimension is the number of indices of `ChartIndex`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k] {m : ℕ} (d : I → ℕ)
  (ν : Fin m → I → ℕ)

/-- Every point of the variety has an open neighbourhood that is an affine space over `k`. -/
theorem exists_affineSpace_flagScheme (t : flagScheme out inn k d ν) :
    ∃ f : 𝔸(ChartIndex out inn ν; Spec (.of k)) ⟶ flagScheme out inn k d ν,
      IsOpenImmersion f ∧ t ∈ Set.range f ∧
        f ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k)) := by
  obtain ⟨ξ, hξ, cover⟩ := exists_isOpenChart (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  let E := flagFamilyRepresentableBy out inn k d ν
  obtain ⟨σ, U, ht, b, hb⟩ := cover _ (E.homEquiv (𝟙 _)) t
  refine ⟨E.homEquiv.symm (ξ σ), (hξ σ).1.isOpenImmersion E, ⟨b ⟨t, ht⟩, ?_⟩, ?_⟩
  · have : b ≫ E.homEquiv.symm (ξ σ) = U.ι := E.homEquiv.injective (by
      rw [E.homEquiv_comp, Equiv.apply_symm_apply, hb, ← E.homEquiv_comp, Category.comp_id])
    exact congrArg (fun g : U.toScheme ⟶ flagScheme out inn k d ν => g ⟨t, ht⟩) this
  · rw [← Category.assoc, comp_flagMap, Equiv.apply_symm_apply, (hξ σ).2.2]

/-- The variety of representations with a stable flag is smooth over `k`. -/
theorem smoothOfRelativeDimension_flagScheme [Finite Ω] :
    SmoothOfRelativeDimension (Nat.card (ChartIndex out inn ν))
      (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) := by
  choose f hf ht hk using exists_affineSpace_flagScheme out inn k d ν
  let 𝒰 : (flagScheme out inn k d ν).OpenCover := .mkOfCovers (flagScheme out inn k d ν)
    (fun _ => 𝔸(ChartIndex out inn ν; Spec (.of k))) f (fun t => ⟨t, ht t⟩) hf
  have : IsZariskiLocalAtSource
      (@SmoothOfRelativeDimension.{u} (Nat.card (ChartIndex out inn ν))) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun t => ?_
  exact hk t ▸ smoothOfRelativeDimension_affineSpace _ _

/-- Pairs of basis vectors whose blocks stand in a given relation. -/
theorem card_levelPairs {μ μ' : Fin m → ℕ} (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    Nat.card {p : (Σ r, Fin (μ r)) × (Σ r, Fin (μ' r)) // P (level p.1) (level p.2)} =
      ∑ r : Fin m, ∑ s : Fin m, if P r s then μ r * μ' s else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : P r s
  · exact (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_pos h).trans
      (by simp [h])
  · exact (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_neg h).trans
      (by simp [h])

/-- The number of coordinates of a chart. -/
theorem card_chartIndex [Fintype I] [Fintype Ω] : Nat.card (ChartIndex out inn ν) =
    (∑ i, ∑ r, ∑ s, if r < s then ν r i * ν s i else 0) +
      ∑ h, ∑ r, ∑ s, if s ≤ r then ν r (inn h) * ν s (out h) else 0 := by
  rw [ChartIndex, Nat.card_sum, Nat.card_sigma, Nat.card_sigma]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => card_levelPairs fun a b => a < b
  · exact Finset.sum_congr rfl fun i _ => card_levelPairs fun a b => b ≤ a

end ComparisonTheorems.GeometricCanonicalBasis
