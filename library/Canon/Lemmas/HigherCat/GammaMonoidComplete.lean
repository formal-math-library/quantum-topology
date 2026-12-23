import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# The `Γ`-object of a commutative monoid is complete

The constant `Γ`-object of a commutative monoid, a symmetric monoidal category with only identity
morphisms, is a symmetric monoidal complete n-fold Segal space.

## Main results

* `HigherCat.isSymmetricMonoidalComplete_gammaConst`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- The `Γ`-object of a commutative monoid is a symmetric monoidal complete n-fold Segal space:
its values are discrete and constant, and its Segal maps are bijections. -/
theorem isSymmetricMonoidalComplete_gammaConst (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of M)) := by
  refine ⟨⟨fun m => isNFoldSegal_const n (discrete.obj (Fin (show ℕ from m) → M)), fun m k => ?_⟩,
    fun m => isCompleteNFoldSegal_const_of_kanComplex n
      (discrete.obj (Fin (show ℕ from m) → M))⟩
  refine (isWeakEquivalence_pi_lift_discrete_map_iff (fun (β : Fin m) (x : Fin m → M) =>
    gammaPush (SegalGamma.segalMorphism m β).hom.toFun x)).2 ?_
  have e : ∀ (β : Fin m) (x : Fin m → M),
      gammaPush (SegalGamma.segalMorphism m β).hom.toFun x = fun _ => x β := fun β x =>
    gammaConst_map_segalMorphism m β x (op (zeroIndex n)) (op ⦋0⦌)
  refine ⟨fun x y h => funext fun β => ?_, fun y => ⟨fun β => y β 0, funext fun β => ?_⟩⟩
  · exact congrFun (((e β x).symm.trans (congrFun h β)).trans (e β y)) 0
  · exact (e β _).trans (funext fun i => congrArg (y β) (Subsingleton.elim 0 i))

end HigherCat
