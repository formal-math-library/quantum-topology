import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.LanglandsSatake.Fibre.CutClassAbstract
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear

/-!
# The cut and families of classes of the second factor

Cut classes commute with classes up to their degree.  So when a bifunctor is followed by a cut,
families of classes of the second factor pass the cut with the signs of their degrees.

## Main definitions

* `LanglandsSatake.signedClasses`: the signs of the degrees on families of classes.

## Main results

* `LanglandsSatake.gradedMap_gradedComp_cutClass`: the cut and the second factor.
-/

universe w t v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped TensorProduct

noncomputable section

namespace LanglandsSatake

section Restrict

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- The signs of the degrees on families of classes. -/
def signedClasses (O K : C) : (∀ n, Ext.{w} O K n) ≃ₗ[k] ∀ n, Ext.{w} O K n :=
  LinearEquiv.piCongrRight fun n => LinearEquiv.smulOfUnit ((-1 : kˣ) ^ n)

theorem signedClasses_apply {O K : C} (x : ∀ n, Ext.{w} O K n) (n : ℕ) :
    signedClasses k O K x n = (-1 : ℤ) ^ n • x n := by
  change (((-1 : kˣ) ^ n : kˣ) : k) • x n = _
  simp [← Int.cast_smul_eq_zsmul k]

end Restrict

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  {Q₁ Q₂ C' : D ⥤ D} [Q₁.Additive] [Q₂.Additive] [PreservesFiniteLimits Q₁]
  [PreservesFiniteLimits Q₂] [PreservesFiniteColimits Q₁] [PreservesFiniteColimits Q₂]
  {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π' : Q₁ ⟶ C')
  {X' : C₁} {Y Y' : C₂} [(B.obj X' ⋙ C').Additive] [PreservesFiniteLimits (B.obj X' ⋙ C')]
  [PreservesFiniteColimits (B.obj X' ⋙ C')]

/-- The cut commutes with families of classes of the second factor, up to the signs. -/
theorem gradedMap_gradedComp_cutClass (b : ∀ n, Ext.{w} Y Y' n) :
    gradedComp (gradedMap (B.obj X') b) (gradedSingle (cutClass hQ π' ((B.obj X').obj Y'))) =
      gradedComp (gradedSingle (cutClass hQ π' ((B.obj X').obj Y)))
        (gradedMap (B.obj X' ⋙ C') (signedClasses k Y Y' b)) := by
  funext n
  obtain _ | n := n
  · exact (gradedComp_gradedSingle_eq_zero _ _ Nat.zero_lt_one).trans
      (gradedSingle_gradedComp_eq_zero _ _ Nat.zero_lt_one).symm
  refine (gradedComp_gradedSingle _ _ n).trans (Eq.symm ?_)
  have hn : n + 1 = 1 + n := add_comm n 1
  rw [show gradedComp (gradedSingle (cutClass hQ π' ((B.obj X').obj Y)))
      (gradedMap (B.obj X' ⋙ C') (signedClasses k Y Y' b)) (n + 1) =
        (cutClass hQ π' ((B.obj X').obj Y)).comp
          ((signedClasses k Y Y' b n).mapExactFunctor (B.obj X' ⋙ C')) hn.symm by
    generalize hm : n + 1 = m at hn ⊢
    subst hn
    exact gradedSingle_gradedComp _ _ n]
  have e : (((-1 : ℤ) ^ n • b n).mapExactFunctor (B.obj X' ⋙ C')) =
      (-1 : ℤ) ^ n • (b n).mapExactFunctor (B.obj X' ⋙ C') :=
    map_zsmul (Functor.mapExtAddHom (B.obj X' ⋙ C') Y Y' n) _ _
  rw [signedClasses_apply, e, ExtExternal.comp_zsmul,
    cutClass_mapExactFunctor_comp hQ π' (B.obj X') (b n), smul_smul, ← mul_pow]
  simp
  rfl

end LanglandsSatake

end
