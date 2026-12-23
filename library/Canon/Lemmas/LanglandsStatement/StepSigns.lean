import Canon.LanglandsStatement.RootedCrossChain
import Mathlib.Data.Set.Card

/-!
# Signs for the steps of a chain with roots

Multiplying the root of every run by minus one for each of its steps is an automorphism of a chain
with roots on discs, over the identity of the chain.  It does not commute with maps under which
several steps are composed to one, so conjugating maps with it changes the sign of a root.

## Main definitions

* `LanglandsStatement.StepSigns.signs A`: the automorphism.
* `LanglandsStatement.StepSigns.conjugate`: chains with a colour as output and their maps,
  conjugated with the signs.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsStatement.StepSigns

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Minus one for each step of a run. -/
def sign (A : RootedChainPoint.{u, w} k H X) (D : RootSet A.chain.operation) : A.chain.algebra :=
  (-1) ^ D.carrier.ncard

/-- Signs square to one. -/
theorem sign_mul_self (A : RootedChainPoint.{u, w} k H X) (D : RootSet A.chain.operation) :
    sign A D * sign A D = 1 := by
  rw [sign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The root of every run times its sign. -/
def signs (A : RootedChainPoint.{u, w} k H X) : A ⟶ A where
  chain := ChainPoint.Hom.id A.chain
  root {_ D'} h :=
    { toFun := fun x => sign A D' • A.rootCast (RootSet.isComap_id_iff.1 h) x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun r x => by
        rw [map_smul, smul_comm]
        rfl }
  span_root {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    refine top_unique fun x _ => Submodule.subset_span ⟨sign A D • x, ?_⟩
    change sign A D • sign A D • x = x
    rw [smul_smul, sign_mul_self, one_smul]
  root_square {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    intro x y
    have e : (sign A D • x) ⊗ₜ[A.chain.algebra] (sign A D • y) = x ⊗ₜ y := by
      rw [smul_tmul_smul, sign_mul_self, one_smul]
    exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _) (congrArg (A.square D) e))
      (ChainPoint.isRunPushed_self h _)
  root_mul {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y := by
    obtain rfl := RootSet.isComap_id_iff.1 h₁
    obtain rfl := RootSet.isComap_id_iff.1 h₂
    obtain rfl := RootSet.isComap_id_iff.1 h₃
    change sign A D₃ • A.mul h (x ⊗ₜ y) = A.mul h ((sign A D₁ • x) ⊗ₜ (sign A D₂ • y))
    have e : sign A D₃ = sign A D₁ * sign A D₂ := by
      simp only [sign]
      rw [← h.union_eq, Set.ncard_union_eq h.disjoint, pow_add]
    rw [smul_tmul_smul, map_smul, e]

/-- Signs twice change nothing. -/
@[reassoc (attr := simp)]
theorem signs_comp_self (A : RootedChainPoint.{u, w} k H X) : signs A ≫ signs A = 𝟙 A := by
  refine RootedChainPoint.Hom.ext' (ChainPoint.Hom.id_comp _) fun {D D'} h h' x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h'
  have key : ∀ {E : RootSet A.chain.operation} (e : D = E) (e' : E = D),
      sign A D • A.rootCast e' (sign A E • A.rootCast e x) = x := fun e e' => by
    subst e
    rw [RootedChainPoint.rootCast_rfl, RootedChainPoint.rootCast_rfl, smul_smul, sign_mul_self,
      one_smul]
  exact key _ _

/-- Conjugation with the signs does not change the map of chains. -/
theorem chain_conjugate {A B : RootedChainPoint.{u, w} k H X} (f : A ⟶ B) :
    RootedChainPoint.Hom.chain (signs A ≫ f ≫ signs B) = RootedChainPoint.Hom.chain f :=
  (ChainPoint.Hom.id_comp _).trans (ChainPoint.Hom.comp_id _)

/-- The maps of chains conjugated with the signs, over the same maps of chains without roots. -/
def conjugate : RootedColourChain.{u, w} k H X ⥤ RootedColourChain.{u, w} k H X where
  obj B := B
  map {B C} f :=
    ⟨RootedColourChain.Hom.operation f,
      signs B.point ≫ RootedColourChain.Hom.point f ≫ signs C.point,
      (congrArg (fun g => eqToHom B.operation_eq.symm ≫ ChainPoint.Hom.operation g ≫
        eqToHom C.operation_eq) (chain_conjugate _)).trans (RootedColourChain.Hom.operation_eq f)⟩
  map_id B := RootedColourChain.Hom.ext' rfl
    ((congrArg (signs B.point ≫ ·) (Category.id_comp _)).trans (signs_comp_self _))
  map_comp {B C D} f g := RootedColourChain.Hom.ext' rfl (by
    change signs B.point ≫ (RootedColourChain.Hom.point f ≫ RootedColourChain.Hom.point g) ≫
        signs D.point = (signs B.point ≫ RootedColourChain.Hom.point f ≫ signs C.point) ≫
          signs C.point ≫ RootedColourChain.Hom.point g ≫ signs D.point
    simp)

end LanglandsStatement.StepSigns

end
