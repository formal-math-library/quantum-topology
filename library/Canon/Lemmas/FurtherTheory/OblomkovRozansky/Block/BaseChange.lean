/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.UniversalInclusion
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Adjoints

/-!
# Natural maps and pullback along a square

For a commutative square of spaces the pullbacks along its two sides agree.  So the pullback of a
natural map to the restrictions along one edge is one to the restrictions along the opposite edge.
It is universal if the linear maps of the values are.

## Main definitions

* `FurtherTheory.squareHomotopyIso`: the pullbacks along the two sides.

## Main results

* `FurtherTheory.exists_universal_baseChange`
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (IsConstantMap ofPotentialEqObj)

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S T U : BorelSpace G R₀ n ℓ}
  {k : Morphism Z S} {π : Morphism S U} {p : Morphism Z T} {j : Morphism T U}
  (hf : ∀ z, j.toFun (p.toFun z) = π.toFun (k.toFun z)) {F : U.Point → ℂ} {F' : S.Point → ℂ}
  (e : ∀ z, F (π.toFun z) = F' z) (e' : ∀ z, F (j.toFun (p.toFun z)) = F' (k.toFun z))

/-- The pullbacks of a factorization along the two sides of a square. -/
def pullbackSquare (X : MixedFactorization U F) :
    ConstantIso (ofPotentialEqObj (F' := fun z => F' (k.toFun z)) e'
      (p.pullbackObj (j.pullbackObj X))) (k.pullbackObj (ofPotentialEqObj e (π.pullbackObj X))) :=
  (ConstantIso.ofPotentialEq _ e').trans ((ConstantIso.pullbackPullback X p j (p.comp j)
    (fun _ => rfl) fun _ => rfl).trans ((ConstantIso.pullbackPullback X k π (p.comp j) hf fun _ =>
      (p.comp j).copies.strictMono.apply_eq.trans
        (k.copies.strictMono.apply_eq.trans π.copies.strictMono.apply_eq).symm).symm.trans
          ((ConstantIso.ofPotentialEq _ e).symm.pullback k)))

theorem natural_pullbackSquare {X X' : MixedFactorization U F} (f : X ⟶ X') :
    (pullbackSquare hf e e' X).Natural (pullbackSquare hf e e' X')
      ((EquivariantFactorization.ofPotentialEq e').map (p.pullbackMap (j.pullbackMap f)))
      (k.pullbackMap ((EquivariantFactorization.ofPotentialEq e).map (π.pullbackMap f))) :=
  (ConstantIso.natural_ofPotentialEq e' _).trans
    ((ConstantIso.natural_pullbackPullback p j _ _ _ f).trans
      ((ConstantIso.natural_pullbackPullback k π _ _ _ f).symm.trans
        ((ConstantIso.natural_ofPotentialEq e _).symm.pullback k)))

/-- **The pullbacks along the two sides of a square** are isomorphic functors. -/
def squareHomotopyIso : j.pullbackHomotopy (F := F) ⋙ p.pullbackHomotopy ⋙
      EquivariantHomotopyCategory.ofPotentialEq (F' := fun z => F' (k.toFun z)) e' ≅
    (π.pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq e) ⋙ k.pullbackHomotopy :=
  CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso
    (A := j.pullback ⋙ p.pullback ⋙ EquivariantFactorization.ofPotentialEq e')
    (B := (π.pullback ⋙ EquivariantFactorization.ofPotentialEq e) ⋙ k.pullback)
    (pullbackSquare hf e e') (natural_pullbackSquare hf e e'))

include hf in
/-- The pullback of a natural map to the restrictions of the values of `L`, if it is universal. -/
theorem exists_universal_baseChange
    {L : LargeHomotopyCategory (split := false) T (fun z => F (j.toFun z)) ⥤
      LargeHomotopyCategory (split := false) U F} (u : 𝟭 _ ⟶ L ⋙ j.pullbackHomotopy)
    (H : ∀ N, ∃ (q : N.as.carrier →ₗ[ℂ] (L.obj N).as.carrier)
      (h : IsConstantMap N.as (j.pullbackObj (L.obj N).as) q),
        u.app N = (CategoryTheory.Quotient.functor _).map h.hom ∧
        IsUniversalInclusion (F := F') k (ofPotentialEqObj e' (p.pullbackObj N.as))
          (ofPotentialEqObj e (π.pullbackObj (L.obj N).as)) q) :
    ∃ η : p.pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq e' ⟶
      (L ⋙ π.pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq e) ⋙ k.pullbackHomotopy,
      ∀ N X, Function.Bijective fun f : (L ⋙ π.pullbackHomotopy ⋙
        EquivariantHomotopyCategory.ofPotentialEq e).obj N ⟶ X =>
          η.app N ≫ k.pullbackHomotopy.map f := by
  refine ⟨Functor.whiskerRight u (p.pullbackHomotopy ⋙
    EquivariantHomotopyCategory.ofPotentialEq e') ≫
      Functor.whiskerLeft L (squareHomotopyIso hf e e').hom, fun N X => ?_⟩
  obtain ⟨q, h, e₁, H⟩ := H N
  have e₂ : (EquivariantFactorization.ofPotentialEq (F' := fun z => F' (k.toFun z)) e').map
      (p.pullbackMap h.hom) = ((h.pullback p).ofPotentialEq e' e').hom :=
    EquivariantFactorization.Hom.ext (p.comap_single_empty q)
  have e₃ : (p.pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq e').map (u.app N) ≫
      (squareHomotopyIso hf e e').hom.app (L.obj N) =
        (CategoryTheory.Quotient.functor _).map H.fst.hom := by
    rw [e₁]
    refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      (congrArg (CategoryTheory.Quotient.functor _).map ?_)
    refine (congrArg (· ≫ (pullbackSquare hf e e' (L.obj N).as).iso.hom) e₂).trans ?_
    exact (IsConstantMap.hom_comp ((h.pullback p).ofPotentialEq e' e')
      (pullbackSquare hf e e' (L.obj N).as).isConstant).trans
        (IsConstantMap.hom_congr _ H.fst fun _ => rfl)
  have := H.snd X
  rw [← e₃] at this
  exact this

end FurtherTheory
