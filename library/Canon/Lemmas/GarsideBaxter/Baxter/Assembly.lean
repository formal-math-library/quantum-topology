import Canon.Lemmas.GarsideBaxter.Baxter.Classes
import Canon.Lemmas.GarsideBaxter.Baxter.Relations

/-!
# Baxter's relations between composition multiplicities

The order of a tensor product does not matter for composition multiplicities, and given the
q-characters of positive prefundamental modules Baxter's relations hold between them.

## Main statements

* `GarsideBaxter.Baxter.compositionMultiplicity_tensor_comm`
* `GarsideBaxter.Baxter.compositionMultiplicity_baxter`
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lClass lCharacterMul ofCharacter)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hfin hind hq

/-- **The order of two factors does not matter for the class of their tensor product.** -/
theorem compositionMultiplicity_tensor_comm {M N T T' : ModuleCat.{0} (borel C q)}
    (hM : IsCategoryO C q M) (hN : IsCategoryO C q N)
    (hT : QuantumAffine.Borel.IsTensorProduct C q ![M, N] T)
    (hT' : QuantumAffine.Borel.IsTensorProduct C q ![N, M] T') (Ψ : I → PowerSeries ℂ) :
    compositionMultiplicity C q T Ψ = compositionMultiplicity C q T' Ψ := by
  have h := compositionMultiplicity_eq_sum hfin hind hq {()} (fun _ => 1) (by simp)
    (isCategoryO_tensor (M := ![M, N]) hfin hind hq
      (fun r => by fin_cases r <;> assumption) hT) (fun _ => T')
    (fun _ _ => isCategoryO_tensor (M := ![N, M]) hfin hind hq
      (fun r => by fin_cases r <;> assumption) hT')
    (by simp [QChar.qCharacter_of_isTensorProduct hfin hind hq hM hN hT,
      QChar.qCharacter_of_isTensorProduct hfin hind hq hN hM hT', lCharacterMul_comm]) Ψ
  simpa using h

/-- **Baxter's relations**, between composition multiplicities. -/
theorem compositionMultiplicity_baxter
    (hpre : ∀ (i : I) (a : ℂˣ) (M : ModuleCat.{0} (borel C q)), IsCategoryO C q M →
      IsSimpleOfLWeight C q M (prefundamentalLWeight i a 1) →
        Borel.qCharacter C q M =
            lCharacterMul (lClass (prefundamentalLWeight i a 1))
              (ofCharacter (Borel.character C q M)) ∧
          ∀ (b : ℂˣ) (M' : ModuleCat.{0} (borel C q)), IsCategoryO C q M' →
            IsSimpleOfLWeight C q M' (prefundamentalLWeight i b 1) →
              Borel.character C q M' = Borel.character C q M)
    (V : TypeOneModule C q) (S : Finset (I × ℂˣ)) (N : ℕ)
    (hS : ∀ x, x ∈ S ↔ ∃ m, (QuantumAffine.qCharacter C q V).coeff m ≠ 0 ∧ m x ≠ 0)
    (hN : ∀ m x, (QuantumAffine.qCharacter C q V).coeff m ≠ 0 → |m x| ≤ N)
    (L : I → ℂˣ → ModuleCat.{0} (borel C q))
    (hL : ∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1))
    (one : (I → ℤ) → ModuleCat.{0} (borel C q))
    (hone : ∀ y, IsSimpleOfLWeight C q (one y) (constantLWeight (weightCharacter C q y)))
    (lhs : List (ModuleCat.{0} (borel C q))) (T₀ : ModuleCat.{0} (borel C q))
    (hlhs : lhs.Perm (QuantumAffine.Borel.restrict C q V :: S.toList.flatMap fun x =>
      List.replicate N (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
        List.replicate N (L x.1 (x.2 * q ^ C.d x.1))))
    (hT₀ : QuantumAffine.Borel.IsTensorProduct C q lhs.get T₀)
    (rhs : (I × ℂˣ →₀ ℤ) → List (ModuleCat.{0} (borel C q)))
    (T : (I × ℂˣ →₀ ℤ) → ModuleCat.{0} (borel C q))
    (hrhs : ∀ m, (QuantumAffine.qCharacter C q V).coeff m ≠ 0 →
      (rhs m).Perm (one (fun i => ∑ x ∈ S, if x.1 = i then m x else 0) ::
        S.toList.flatMap fun x =>
          List.replicate ((N : ℤ) + m x).toNat (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
            List.replicate ((N : ℤ) - m x).toNat (L x.1 (x.2 * q ^ C.d x.1))) ∧
      QuantumAffine.Borel.IsTensorProduct C q (rhs m).get (T m))
    (Ψ : I → PowerSeries ℂ) :
    compositionMultiplicity C q T₀ Ψ =
      ∑ m ∈ (QuantumAffine.qCharacter C q V).coeff.support,
        (((QuantumAffine.qCharacter C q V).coeff m).toNat : ℕ∞) *
          compositionMultiplicity C q (T m) Ψ := by
  obtain ⟨hT₀O, hTO, h⟩ :=
    qCharacter_baxter hfin hind hq hpre V S N hS hN L hL one hone lhs T₀ hlhs hT₀ rhs T hrhs
  refine compositionMultiplicity_eq_sum hfin hind hq _ _ (fun m _ => ?_) hT₀O T hTO h Ψ
  rw [← finrank_plusSpace_monomialLWeight hfin V.typeOne hq m]
  exact Nat.cast_nonneg _

end GarsideBaxter.Baxter
