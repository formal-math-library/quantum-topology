/-
From inverses of rho at the bounded weights to the relations of gl_m in foams.
-/
import Canon.Lemmas.FoamCategories.Foamation.RhoAgreement

/-!
# The relations of `gl_m` from inverses of `ρ` at bounded weights

* `FoamCat.respectsRelations_of_exists_rhoInverse`: it suffices to invert `ρ_{i,λ}`, with the cup
  or the cap as last component, where `E_i F_i` or `F_i E_i` goes through bounded weights.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k]

/-- **Categorified `gl_m` keeps its relations in foams** if every `ρ_{i,λ}` of a bounded weight
with a non-zero source or target has an inverse whose last component is the cup or the cap. -/
theorem respectsRelations_of_exists_rhoInverse
    (h : ∀ (i : Fin (m - 1)) (lam : Fin m → ℤ), WordBounded n [((1 : ℤˣ), i), (-1, i)] lam ∨
        WordBounded n [((-1 : ℤˣ), i), (1, i)] lam →
      ∃ ψ φ χ, IsRhoInverse n k lam i ψ φ χ ∧
        (∀ L a b R, 0 < (QuantumGroup.ReductiveDatum.gl m).coroot i lam →
          L.length = (i : ℕ) → labels lam = L ++ (a + 1) :: b :: R →
          FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
            (φ (((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat - 1))
            (cupEFFoam k L a b R)) ∧
        ∀ L a b R, (QuantumGroup.ReductiveDatum.gl m).coroot i lam < 0 →
          L.length = (i : ℕ) → labels lam = L ++ a :: (b + 1) :: R →
          FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
            (χ ((-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat - 1))
            (capFEFoam k L a b R)) :
    RespectsRelations k n m := by
  classical
  choose ψ φ χ H hφ hχ using h
  refine respectsRelations_of_top
    (ψ := fun i lam => if hb : _ then ψ i lam hb else 0)
    (φ := fun i lam => if hb : _ then φ i lam hb else fun _ => 0)
    (χ := fun i lam => if hb : _ then χ i lam hb else fun _ => 0)
    (fun i lam => ?_) (fun i lam L a b R hd hb hL hcut => ?_)
    fun i lam L a b R hd hb hL hcut => ?_
  · by_cases hb : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam ∨
        WordBounded n [((-1 : ℤˣ), i), (1, i)] lam
    · simpa only [dif_pos hb] using H i lam hb
    · simpa only [dif_neg hb] using isRhoInverse_zero (not_or.1 hb).1 (not_or.1 hb).2
  · simpa only [dif_pos (show _ ∨ _ from Or.inl hb)] using hφ i lam (Or.inl hb) L a b R hd hL hcut
  · simpa only [dif_pos (show _ ∨ _ from Or.inr hb)] using hχ i lam (Or.inr hb) L a b R hd hL hcut

end FoamCat
