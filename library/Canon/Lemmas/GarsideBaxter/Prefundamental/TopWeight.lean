/-
The top weight of a Kirillov–Reshetikhin module.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.KRModules
import Canon.Lemmas.GarsideBaxter.QChar.SimpleCharacter

/-!
# The top weight of a Kirillov–Reshetikhin module

The weights of `W^{(i)}_{k,a}`, restricted to the Borel algebra, lie below `kω_i`, which is one
of them, and only one ℓ-weight lies over `kω_i`.

## Main statements

* `GarsideBaxter.Prefundamental.topWeight_kirillovReshetikhin`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne
open GarsideBaxter.Borel (lWeightSpace weightsBelow Below rootWeight_natCast)
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **`kω_i` is the top weight of `W^{(i)}_{k,a}`**: it is a weight, every weight is below it, and
one ℓ-weight has that weight. -/
theorem topWeight_kirillovReshetikhin (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {i : I} {k : ℕ} {a : ℂˣ} {V : TypeOneModule C q}
    (hV : IsKirillovReshetikhin C q V i k a) :
    QuantumAffine.Borel.weightSpace C q (QuantumAffine.Borel.restrict C q V)
        (QuantumAffine.Borel.weightCharacter C q (Pi.single i (k : ℤ))) ≠ ⊥ ∧
      (∀ ω : I → ℂˣ,
        QuantumAffine.Borel.weightSpace C q (QuantumAffine.Borel.restrict C q V) ω ≠ ⊥ →
          ω ∈ weightsBelow C q (QuantumAffine.Borel.weightCharacter C q (Pi.single i (k : ℤ)))) ∧
      ∃! Φ : I → PowerSeries ℂ, lWeightSpace C q (QuantumAffine.Borel.restrict C q V) Φ ≠ ⊥ ∧
        ∀ j, PowerSeries.constantCoeff (Φ j) =
          (QuantumAffine.Borel.weightCharacter C q (Pi.single i (k : ℤ)) j : ℂ) := by
  set Ψ := Baxter.monomialLWeight C q (stringExponent (qPow C q i) i k a)
  have hs := isSimpleOfLWeight_kirillovReshetikhin hC hind hq hV
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hs
  obtain ⟨ω, v, hv0, -, hω, hv, -, -, htop⟩ :=
    GarsideBaxter.Borel.exists_highestVector hC hind hq hs.2
  have hΨw : ∀ j, PowerSeries.constantCoeff (Ψ j) =
      (QuantumAffine.Borel.weightCharacter C q (Pi.single i (k : ℤ)) j : ℂ) := fun j => by
    rw [constantCoeff_monomialLWeight, stringExponent, map_sum]
    simp only [monomialWeight_single]
    congr 2
    funext l
    simp [Pi.single_apply, Finset.sum_apply]
  obtain rfl : ω = QuantumAffine.Borel.weightCharacter C q (Pi.single i (k : ℤ)) :=
    funext fun j => Units.ext ((hω j).trans (hΨw j))
  have hO := Baxter.isCategoryO_restrict V
  have hφ := fun l (m : ℕ) => GarsideBaxter.Borel.phi_mem_borel hC hind hq l m
  refine ⟨(Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩, fun ν hν => ?_,
    Ψ, ⟨fun h => ?_, hΨw⟩, fun Φ hΦ => ?_⟩
  · obtain ⟨n, hn⟩ := GarsideBaxter.Borel.below_of_weightSpace_ne_bot hv htop hν
    exact ⟨n, by rw [Finset.prod_inv_distrib, ← rootWeight_natCast, hn, mul_inv_cancel_right]⟩
  · have h1 := QChar.qCharacter_self hC hind hq hO hs.2
    rw [Borel.qCharacter, h, finrank_bot] at h1
    exact zero_ne_one h1
  · have hne : Borel.qCharacter C q (QuantumAffine.Borel.restrict C q V) Φ ≠ 0 := by
      have := QChar.finite_lWeightSpace hφ hO Φ
      rw [Borel.qCharacter, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero]
      exact hΦ.1
    obtain ⟨μ, ν, hμ, hν, -, heq⟩ := QChar.eq_or_below_of_qCharacter_ne_zero hC hind hq hO hs.2 hne
    exact heq (by rw [QChar.weight_unique hν hΦ.2, QChar.weight_unique hμ hΨw])

end GarsideBaxter.Prefundamental
