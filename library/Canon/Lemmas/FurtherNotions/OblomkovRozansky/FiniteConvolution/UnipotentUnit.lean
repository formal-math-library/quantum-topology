/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.EquivariantTensor.ParityShift
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.MixedKoszul
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.UnitComparison
import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# A unipotent unit

Up to homotopy, convolution has a right unit that is a unipotent factorization: the Koszul
factorization of the mixed equations with the action of the unipotent radicals moved to the
corrections, with the weight and the parity of the unit.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_unipotent_unit`.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open FurtherTheory FurtherTheory.EquivariantSplitting FurtherTheory.EquivariantTensor

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {K : MixedFactorization (configurationSpace n 2) (potential n)}

/-- Twists by characters that are trivial on `GL n` are unipotent. -/
theorem IsUnipotent.twist (hK : IsUnipotent K)
    {χ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2}
    (hχ : ∀ g, χ.char (g, 1, 1) = 1) : IsUnipotent (K.twist χ) := by
  obtain ⟨hG, hU, I, hI, e, level, hrep, hsign, hdiff⟩ := hK
  refine ⟨fun g => ?_, fun a t => ?_, I, hI, e, level, fun h i => ?_, hsign, hdiff⟩
  · show (χ.char (g, 1, 1) : ℂ) • K.rep (g, 1, 1) = 1
    rw [hG, hχ, Units.val_one, one_smul]
  · show (χ.char (rootSubgroup a t) : ℂ) • K.rep (rootSubgroup a t) = 1
    rw [hU, χ.rootSubgroup_eq_one, Units.val_one, one_smul]
  · obtain ⟨c, hc⟩ := hrep h i
    exact ⟨χ.char h * c, (congrArg _ hc).trans (smul_smul _ _ _)⟩

/-- Exchanging the even and the odd part keeps unipotence. -/
theorem IsUnipotent.parityShift (hK : IsUnipotent K) : IsUnipotent (parityShift.obj K) := by
  obtain ⟨hG, hU, I, hI, e, level, hrep, hsign, hdiff⟩ := hK
  refine ⟨hG, hU, I, hI, e, level, hrep, fun i => ?_, hdiff⟩
  obtain ⟨c, hc⟩ := hsign i
  exact ⟨-c, (congrArg Neg.neg hc).trans (neg_smul _ _).symm⟩

/-- The stabilisation of the mixed equations with the weight of the unit and any parity is
isomorphic to a unipotent factorization. -/
theorem exists_unipotent_stabilisation (n p : ℕ) :
    ∃ X U : MixedFactorization (configurationSpace n 2) (potential n),
      IsKoszulStabilisation mixedRow mixedRowWeight unitBottom p X ∧ IsUnipotent U ∧
        Nonempty (U ≅ X) := by
  induction p with
  | zero =>
    let χ := twistCharacter ((unitBottomCharacter n).comp (strongProj _ n 2))
      unitBottomCharacter_mem.2.1
    have hχ (s : StrongGroup (GL (Fin n) ℂ) n 2) :
        χ.char (strongIncl _ n 2 s) = unitBottomCharacter n s :=
      congrArg (unitBottomCharacter n) (strongProj_strongIncl s)
    refine ⟨(mixedKoszul n).twist χ, (torusForm (isUnipotentFiltration_mixedKoszul n)).twist χ, ?_,
      (isUnipotent_torusForm n).twist fun g => ?_,
      ⟨(EquivariantFactorization.twistFunctor χ).mapIso (torusFormIso _)⟩⟩
    · rw [← coe_unitBottomCharacter]
      convert (isKoszulStabilisation_mixedKoszul n).twist χ using 2 with s
      rw [hχ, one_mul]
    · rw [← BorelSpace.strongIncl_left, hχ]
      exact unitBottomCharacter_mem.1 g
  | succ p ih =>
    obtain ⟨X, U, ⟨e, hw, hσ, hd, hb⟩, hU, ⟨i⟩⟩ := ih
    refine ⟨parityShift.obj X, parityShift.obj U, ⟨e, hw, fun A => ?_, hd, hb⟩, hU.parityShift,
      ⟨parityShift.mapIso i⟩⟩
    refine (congrArg Neg.neg (hσ A)).trans ((neg_smul _ _).symm.trans (congrArg (· • e A) ?_))
    ring

/-- Convolution has a unipotent right unit, up to homotopy. -/
theorem exists_unipotent_unit (n : ℕ) :
    ∃ U : MixedFactorization (configurationSpace n 2) (potential n), IsUnipotent U ∧
      ∀ F, Nonempty ((homotopyClass n).obj (convolutionObj F U) ≅ (homotopyClass n).obj F) := by
  obtain ⟨X, U, hX, hU, ⟨i⟩⟩ := exists_unipotent_stabilisation n (lowerCount n)
  exact ⟨U, hU, nonempty_convolution_iso hX ⟨(homotopyClass n).mapIso i⟩⟩

end FurtherNotions.OblomkovRozansky
