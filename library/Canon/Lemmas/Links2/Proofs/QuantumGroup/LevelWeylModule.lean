import Canon.Lemmas.Links2.Proofs.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelCategory.SimpleClasses
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tilting

/-!
# The Weyl modules of quantum `sl₂` at a level

`Canon.Sl2Level.weyl k j` is the Weyl module of weight `j ≤ k + 1` of quantum `sl₂` at the parameter
`q = exp (π i / (k + 2))` of the level `k`, as an object of the category of tilting modules.  Its
underlying module is the official Weyl module `Tilting.WeylModule` of type `A₁` at this parameter.

## Main results

* `Published2.Links.QuantumGroup.coe_param`: the parameter of the level.
* `Published2.Links.QuantumGroup.existsUnique_weyl_equiv`: the isomorphism of modules.
-/

noncomputable section

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open Canon (Sl2Level)

/-- The Cartan datum of type `A` of the proofs is the official one. -/
theorem cartanDatum_typeA (n : ℕ) :
    cartanDatum (Canon.CartanDatum.typeA n) = CartanDatum.typeA n :=
  rfl

/-- The parameter of the level `k` is `exp (π i / (k + 2))`. -/
theorem coe_param (k : ℕ) :
    (Sl2Level.param k : ℂ) = Complex.exp (Real.pi * Complex.I / (k + 2 : ℕ)) :=
  Canon.LusztigSpecialisation.val_levelRoot_pow_weightDenominator

/-- **The Weyl modules at a level.**  For every level `k` and every weight `j ≤ k + 1` the module of
the proofs is the official Weyl module of highest weight `j` of type `A₁` at the parameter of the
level: exactly one linear isomorphism takes the highest weight vector to the highest weight vector
and is compatible with the actions of the restricted quantum group. -/
theorem existsUnique_weyl_equiv (k j : ℕ) (hj : j < k + 2) :
    ∃! e : (Sl2Level.weyl k j hj).obj ≃ₗ[ℂ]
        Tilting.WeylModule (CartanDatum.typeA 1) ℂ (Sl2Level.param k) (fun _ => (j : ℤ)),
      e (Canon.LusztigSpecialisation.rankOneTop (Sl2Level.param k) j) =
          Tilting.WeylModule.highestWeightVector (CartanDatum.typeA 1) ℂ (Sl2Level.param k)
            (fun _ => (j : ℤ)) ∧
        ∀ (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ (Sl2Level.param k)) w,
          e (specialisation (Canon.CartanDatum.typeA 1) (Sl2Level.param k) u • w) = u • e w := by
  refine existsUnique_of_exists_of_unique ⟨weylModule _ _ _,
    weylModule_weylVector (Canon.CartanDatum.typeA 1) (fun _ => j) (Sl2Level.param k),
    weylModule_smul (Canon.CartanDatum.typeA 1) (fun _ => j) (Sl2Level.param k)⟩
    fun e f he hf => LinearEquiv.ext fun w => ?_
  obtain ⟨a, rfl⟩ := Canon.LusztigSpecialisation.exists_smul_rankOneTop w
  obtain ⟨u, rfl⟩ : ∃ u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (Sl2Level.param k), specialisation (Canon.CartanDatum.typeA 1) (Sl2Level.param k) u = a :=
    (specialisation (Canon.CartanDatum.typeA 1) (Sl2Level.param k)).surjective a
  exact (he.2 u _).trans ((congrArg (u • ·) (he.1.trans hf.1.symm)).trans (hf.2 u _).symm)

end Published2.Links.QuantumGroup
