/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.UnshiftedCrossings

/-!
# Twists by a character and its inverse

A character `χ` of the Borel subgroup acts on a factorization of the potential of `𝒳_2` through the
first copy of the subgroup, and its inverse through the second.  These twists commute with
convolution, and the closure does not see them.

## Main definitions

* `FurtherNotions.OblomkovRozansky.balancedCharacter a k l`: the character `a` on the copy `k`, with its
  inverse on the copy `l`.

## Main results

* `FurtherNotions.OblomkovRozansky.convolutionBalancedTwist`: the convolution of two such twists.
* `FurtherNotions.OblomkovRozansky.nonempty_closureFunctor_balancedTwist`: the closure of such a twist.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky FurtherTheory
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

section Twist

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ} {χ χ' χ'' : TwistCharacter R₀ n ℓ}

/-- The pullback of a twist, for a character that is the pullback of the first. -/
def pullbackTwistOf {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ : BorelSpace.Morphism S' S)
    {ψ : TwistCharacter R₀ n ℓ'} (h : ∀ g, ψ.char g = χ.char (restrictHom G n φ.copies g))
    (X : MixedFactorization S F) :
    ConstantIso (φ.pullbackObj (X.twist χ)) ((φ.pullbackObj X).twist ψ) :=
  have e : φ.pullRep (twistRep χ X.rep) = twistRep ψ (φ.pullRep X.rep) :=
    MonoidHom.ext fun g => congrArg (fun c : ℂˣ => (c : ℂ) • X.rep (restrictHom G n φ.copies g))
      (h g).symm
  { toEquiv := LinearEquiv.refl ℂ X.carrier
    isConstant :=
      { map_rep := fun g v => LinearMap.congr_fun (DFunLike.congr_fun e g) v
        map_sign := fun _ => rfl
        map_total := fun v T z => congrArg (fun ρ => S'.totalOp ρ X.sign (φ.comap X.diff)
          (Forms.single ∅ fun _ => v) T z) e } }

/-- The tensor product of two twists is the twist by the product of the characters. -/
def tensorTwistOf (h : ∀ g, χ''.char g = χ.char g * χ'.char g) (X : MixedFactorization S F)
    (Y : MixedFactorization S F') :
    ConstantIso (tensorObj (X.twist χ) (Y.twist χ')) ((tensorObj X Y).twist χ'') :=
  have e : (twistRep χ X.rep).tprod (twistRep χ' Y.rep) = twistRep χ'' (X.rep.tprod Y.rep) :=
    MonoidHom.ext fun g => TensorProduct.ext' fun x y => by
      rw [twistRep_apply, h, Representation.tprod_apply, TensorProduct.map_tmul, twistRep_apply,
        twistRep_apply, TensorProduct.smul_tmul_smul, Representation.tprod_apply,
        TensorProduct.map_tmul, Units.val_mul]
  { toEquiv := LinearEquiv.refl ℂ (X.carrier ⊗[ℂ] Y.carrier)
    isConstant :=
      { map_rep := fun g v => LinearMap.congr_fun (DFunLike.congr_fun e g) v
        map_sign := fun _ => rfl
        map_total := fun v T z => congrArg (fun ρ => S.totalOp ρ (tensorSign X Y) (tensorDiff X Y)
          (Forms.single ∅ fun _ => v) T z) e } }

/-- A twist and a change of the name of the potential. -/
def twistOfPotentialEq (h : ∀ z, F z = F' z) (X : MixedFactorization S F) :
    ConstantIso (X.twist χ) ((ofPotentialEqObj h X).twist χ) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

section Push

variable {S' : BorelSpace G R₀ n (ℓ + 1)} (P : BorelSpace.Projection S' S)
  {ψ : TwistCharacter R₀ n (ℓ + 1)}
  (hψ : ∀ c, ψ.char (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) = 1)

include hψ in
/-- The torus of the forgotten copy does not see a character that is trivial on it. -/
theorem fibreModule_twistRepOf {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W) :
    P.fibreModule (twistRep ψ ρ) = P.fibreModule ρ := by
  have h : ∀ c w, P.torusAction (twistRep ψ ρ) c w = P.torusAction ρ c w := fun c w => by
    funext V y
    rw [BorelSpace.Projection.torusAction, twistRep_apply, hψ, Units.val_one, one_smul]
    rfl
  ext w
  simp only [BorelSpace.Projection.mem_fibreModule, h]

/-- The push-forward of a twist, for a character that is the pullback of the second. -/
def pushTwistOf (h : ∀ g, ψ.char (extendHom G n P.copy g) = χ.char g)
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) :
    ConstantIso (P.pushObj (X.twist ψ)) ((P.pushObj X).twist χ) where
  toEquiv := LinearEquiv.ofEq _ _ (fibreModule_twistRepOf P hψ X.rep)
  isConstant :=
    { map_rep := fun g (w : P.fibreModule (twistRep ψ X.rep)) =>
        Subtype.ext (funext fun V => funext fun y => by
          show (g.2.2.2 : ℂ)⁻¹ ^ V.card • (ψ.char (extendHom G n P.copy g) : ℂ) •
              X.rep (extendHom G n P.copy g) (w.1 V ((extendHom G n P.copy g)⁻¹ • y)) =
            (χ.char g : ℂ) • (g.2.2.2 : ℂ)⁻¹ ^ V.card •
              X.rep (extendHom G n P.copy g) (w.1 V ((extendHom G n P.copy g)⁻¹ • y))
          rw [smul_comm, h])
      map_sign := fun _ => rfl
      map_total := fun (w : P.fibreModule (twistRep ψ X.rep)) U x => by
        let e := LinearEquiv.ofEq _ _ (fibreModule_twistRepOf P hψ X.rep)
        have hw := BorelSpace.const_mem_cochains (S := S) (W := P.fibreModule (twistRep ψ X.rep)) w
        have he := BorelSpace.const_mem_cochains (S := S) (W := P.fibreModule X.rep) (e w)
        suffices h : (fun U x => e ((P.pushObj (X.twist ψ)).total (Forms.single ∅ fun _ => w) U
            x)) = (P.pushObj X).total (Forms.single ∅ fun _ => e w) from
          (congrFun (congrFun h U) x).trans (congrFun (congrFun (twist_total _ _).symm U) x)
        refine P.flattenFibre_injective X.rep ?_
        refine (P.flatten_total (X.twist ψ) hw).trans ((twist_total ψ _).trans ?_)
        refine Eq.trans (congrArg X.total ?_) (P.flatten_total X he).symm
        refine congrArg P.flatten (funext fun U => funext fun x => ?_)
        by_cases hU : U = ∅
        · subst hU
          rw [Forms.single_apply_self, Forms.single_apply_self]
          rfl
        · rw [Forms.single_apply_ne hU, Forms.single_apply_ne hU]
          rfl }

end Push

/-- The character `a` of the torus of the copy `k`, with its inverse on the copy `l`. -/
def balancedCharacter (R₀ : Subalgebra ℂ (G → ℂ)) (a : Fin n → ℤ) (k l : Fin ℓ) :
    TwistCharacter R₀ n ℓ :=
  twistCharacter ((∏ i, (torusEntry G k i * (torusEntry G l i)⁻¹) ^ a i).comp (strongProj G n ℓ))
    (prod_mem fun _ _ => zpow_mem (mul_mem (torusEntry_mem _ _) (inv_mem (torusEntry_mem _ _)))
      _).2.1

theorem balancedCharacter_char (a : Fin n → ℤ) (k l : Fin ℓ) (g : EquivGroup G n ℓ) :
    (balancedCharacter R₀ a k l).char g =
      ∏ i, (copyEntry G k i g * (copyEntry G l i g)⁻¹) ^ a i :=
  have h (k i) : torusEntry G k i (strongProj G n ℓ g) = copyEntry G k i g :=
    torusEntry_apply k i _
  (MonoidHom.finsetProd_apply _ _ _).trans (Finset.prod_congr rfl fun i _ => by
    rw [MonoidHom.zpow_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, h, h])

/-- The character on other copies is a pullback. -/
theorem balancedCharacter_restrictHom {ℓ' : ℕ} (a : Fin n → ℤ) (c : Fin ℓ ↪o Fin ℓ') (k l : Fin ℓ)
    {k' l' : Fin ℓ'} (hk : c k = k') (hl : c l = l') (g : EquivGroup G n ℓ') :
    (balancedCharacter R₀ a k' l').char g =
      (balancedCharacter R₀ a k l).char (restrictHom G n c g) := by
  subst hk hl
  rw [balancedCharacter_char, balancedCharacter_char]
  rfl

end Twist

variable {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n)) (a : Fin n → ℤ)

/-- The convolution of two such twists is the twist of the convolution. -/
def convolutionBalancedTwist :
    ConstantIso (convolutionObj (X.twist (balancedCharacter _ a 0 1))
        (Y.twist (balancedCharacter _ a 0 1)))
      ((convolutionObj X Y).twist (balancedCharacter _ a 0 1)) :=
  let K : ConstantIso (convolutionKernel (X.twist (balancedCharacter _ a 0 1))
        (Y.twist (balancedCharacter _ a 0 1)))
      ((convolutionKernel X Y).twist (balancedCharacter _ a 0 2)) :=
    (ConstantIso.ofPotentialEq _ (potential_proj_add n)).trans
      (((pullbackTwistOf (proj12 n) (ψ := balancedCharacter _ a 0 1)
          (balancedCharacter_restrictHom a (proj12 n).copies 0 1 rfl rfl) X).tensor
        (pullbackTwistOf (proj23 n) (ψ := balancedCharacter _ a 1 2)
          (balancedCharacter_restrictHom a (proj23 n).copies 0 1 rfl rfl) Y)).trans
        ((tensorTwistOf (χ'' := balancedCharacter _ a 0 2) (fun g => by
          rw [balancedCharacter_char, balancedCharacter_char, balancedCharacter_char,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← mul_zpow]
          congr 1
          group) _ _).trans (twistOfPotentialEq (potential_proj_add n) _)))
  ((proj13 n).pushConstantIso (F := potential n) (F₁ := potential n) K).trans
    (pushTwistOf (F := potential n) (proj13 n)
      (fun c => (balancedCharacter_restrictHom a (Fin.succAboveOrderEmb 1) 0 1 rfl rfl _).trans
        ((congrArg _ (restrictHom_copyTorus _ c)).trans (map_one _)))
      (fun g => (balancedCharacter_restrictHom a (Fin.succAboveOrderEmb 1) 0 1 rfl rfl _).trans
        (congrArg _ (restrictHom_extendHom _ g)))
      (convolutionKernel X Y))

/-- The restriction to the closure does not see such a twist. -/
theorem restrictToClosureObj_balancedTwist :
    restrictToClosureObj (X.twist (balancedCharacter _ a 0 1)) = restrictToClosureObj X := by
  have e (g : EquivGroup Unit n 1) : (balancedCharacter
      (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) a 0 1).char (closureHom n g) = 1 :=
    (balancedCharacter_char a 0 1 _).trans (Finset.prod_eq_one fun i _ => by
      rw [show copyEntry _ 0 i (closureHom n g) = copyEntry _ 1 i (closureHom n g) from rfl,
        mul_inv_cancel, one_zpow])
  have h : closureRep (X.twist (balancedCharacter _ a 0 1)) = closureRep X :=
    MonoidHom.ext fun g => LinearMap.ext fun v => by
      rw [closureRep_apply, closureRep_apply]
      exact congrArg _ ((congrArg (fun c : ℂˣ => (c : ℂ) • X.rep (closureHom n g) v) (e g)).trans
        (one_smul ℂ _))
  rw [restrictToClosureObj_eq, restrictToClosureObj_eq X]
  congr 1

/-- The image of such a twist under the closure functor. -/
theorem nonempty_closureFunctor_balancedTwist :
    Nonempty ((closureFunctor n).obj ((homotopyClass n).obj (X.twist (balancedCharacter _ a 0 1))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj X)) := by
  obtain ⟨e⟩ := closureFunctor_obj (X.twist (balancedCharacter _ a 0 1))
  obtain ⟨e'⟩ := closureFunctor_obj X
  rw [closureComplex, restrictToClosureObj_balancedTwist] at e
  exact ⟨e ≪≫ e'.symm⟩

end FurtherNotions.OblomkovRozansky
