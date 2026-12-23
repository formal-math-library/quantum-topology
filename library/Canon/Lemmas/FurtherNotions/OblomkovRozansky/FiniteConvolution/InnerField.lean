import Canon.Lemmas.FurtherTheory.EquivariantSplitting.FormMap
import Canon.Lemmas.MatrixFactorization.EquivariantConstantMap
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.FlagRestriction

/-!
# Forms on one copy of `GL n × 𝔫` with values in a representation

The representation of a push-forward that forgets the copy `k` consists of invariant forms on
`GL n × 𝔫`.  Its differentials are the Chevalley–Eilenberg differential of this copy plus the action
of a field.  We describe these operators by the restrictions to the copy `k` over the points of the
target.

## Main definitions

* `FurtherNotions.OblomkovRozansky.toFlag`: the representation as forms on `GL n × 𝔫`.
* `FurtherNotions.OblomkovRozansky.innerField`: the operators.

## Main results

* `FurtherNotions.OblomkovRozansky.toFlag_innerField_empty`: the operators without forms of the target.
* `FurtherNotions.OblomkovRozansky.innerField_congr`: the operators at two points of the target.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open MatrixFactorization.BorelSpace.Projection
open FurtherTheory FurtherTheory.EquivariantSplitting
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {k : Fin (ℓ + 1)} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W} {σ : W →ₗ[ℂ] W}
  {x x' : (configurationSpace n ℓ).Point}

/-- Invariant forms on the fibre, as forms on `GL n × 𝔫`. -/
def toFlag : (forgetCopy n ℓ k).fibreModule ρ →ₗ[ℂ] (flagSpace n).cochains W where
  toFun v := ⟨v.1, v.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toFlag_injective : Function.Injective (toFlag (k := k) (ρ := ρ)) := fun _ _ h =>
  Subtype.ext (congrArg (fun m : (flagSpace n).cochains W => m.1) h)

theorem join_empty (V : Finset (Root n 1)) :
    Root.join k (∅ : Finset (Root n ℓ)) V = V.map (Root.inner k) := by
  rw [Root.join, Finset.map_empty, Finset.empty_union]

theorem fibreConst_flagPoint (v : (forgetCopy n ℓ k).fibreModule ρ) (U : Finset (Root n ℓ))
    (V : Finset (Root n 1)) (y : (flagSpace n).Point) :
    (forgetCopy n ℓ k).fibreConst ρ v (Root.join k U V) (flagPoint k x y) =
      if U = ∅ then (toFlag v).1 V y else 0 :=
  (forgetCopy n ℓ k).fibreConst_join v U V x y

theorem restrictForm_fibreConst (v : (forgetCopy n ℓ k).fibreModule ρ) :
    restrictFlagForm k x W ((forgetCopy n ℓ k).fibreConst ρ v) = (toFlag v).1 := by
  funext V y
  have h := fibreConst_flagPoint (x := x) v ∅ V y
  rwa [if_pos rfl, join_empty] at h

variable (hW : IsParityRep (regularFunctions (Fin n) ℂ) ρ σ)
  {d : (configurationSpace n (ℓ + 1)).Field W W}
  (hd : (configurationSpace n (ℓ + 1)).IsHomogeneous ρ σ ρ σ 1 d)

variable (k) in
/-- The differential of the copy `k` plus a field, on the forms on this copy. -/
abbrev innerField : (configurationSpace n ℓ).Field ((forgetCopy n ℓ k).fibreModule ρ)
    ((forgetCopy n ℓ k).fibreModule ρ) :=
  pushField ((forgetCopy n ℓ k).isFibreOperator_inner hW.rational hW.sign_sign hW.sign_rep hd)

theorem toFlag_innerField (U : Finset (Root n ℓ)) (v : (forgetCopy n ℓ k).fibreModule ρ)
    (V : Finset (Root n 1)) (y : (flagSpace n).Point) :
    (toFlag (innerField k hW hd U x v)).1 V y = Root.joinSign k U V •
      ((configurationSpace n (ℓ + 1)).ceOn ρ {k} ((forgetCopy n ℓ k).fibreConst ρ v)
          (Root.join k U V) (flagPoint k x y) +
        (configurationSpace n (ℓ + 1)).act σ σ d ((forgetCopy n ℓ k).fibreConst ρ v)
          (Root.join k U V) (flagPoint k x y)) :=
  rfl

theorem toFlag_innerField_empty (v : (forgetCopy n ℓ k).fibreModule ρ) :
    (toFlag (innerField k hW hd ∅ x v)).1 = (flagSpace n).totalOp (ρ.comp (flagHom n k)) σ
      (restrictFlagForm k x (W →ₗ[ℂ] W) d) (toFlag v).1 := by
  rw [totalOp, ← restrictForm_fibreConst (x := x) v, ← restrictForm_act, ← restrictForm_ceOn
    hW.rational (Finset.mem_singleton_self k) ((forgetCopy n ℓ k).fibreConst_mem v)]
  funext V y
  rw [toFlag_innerField, Root.joinSign_empty, one_smul, join_empty]
  rfl

theorem innerField_congr (h : ∀ T y, d T (flagPoint k x y) = d T (flagPoint k x' y))
    (U : Finset (Root n ℓ)) : innerField k hW hd U x = innerField k hW hd U x' := by
  refine LinearMap.ext fun v => toFlag_injective (Subtype.ext ?_)
  by_cases hU : U = ∅
  · subst hU
    rw [toFlag_innerField_empty, toFlag_innerField_empty]
    congr 1
    exact funext fun T => funext fun y => h _ y
  · funext V y
    rw [toFlag_innerField, toFlag_innerField]
    congr 1
    have h₁ := fun x => (forgetCopy n ℓ k).ceOn_copy_fibreConst_join v hU V (flagPoint k x y)
    refine congrArg₂ _ ((h₁ x).trans (h₁ x').symm) ?_
    simp only [act, Forms.mul, h]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Root.join_parts k (Root.join k U V \ T), fibreConst_flagPoint, fibreConst_flagPoint]

theorem fibreConst_fibreMap {L : W →ₗ[ℂ] W} (hL : ∀ h w, L (ρ h w) = ρ h (L w))
    (v : (forgetCopy n ℓ k).fibreModule ρ) :
    (forgetCopy n ℓ k).fibreConst ρ ((forgetCopy n ℓ k).fibreMap L hL v) =
      Forms.applyMap (fun _ => L) ((forgetCopy n ℓ k).fibreConst ρ v) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join k U V = T := ⟨_, _, Root.join_parts k T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (forgetCopy n ℓ k).equiv.symm.surjective z
  refine ((forgetCopy n ℓ k).fibreConst_join _ U V x y).trans
    (Eq.trans ?_ (congrArg L ((forgetCopy n ℓ k).fibreConst_join v U V x y)).symm)
  rw [apply_ite L, map_zero]
  rfl

/-- A map that commutes with the representation and with the field commutes with this operator. -/
theorem innerField_fibreMap {L : W →ₗ[ℂ] W} (hL : ∀ h w, L (ρ h w) = ρ h (L w))
    (hLd : ∀ T z w, L (d T z w) = d T z (L w)) (U : Finset (Root n ℓ))
    (v : (forgetCopy n ℓ k).fibreModule ρ) :
    innerField k hW hd U x ((forgetCopy n ℓ k).fibreMap L hL v) =
      (forgetCopy n ℓ k).fibreMap L hL (innerField k hW hd U x v) := by
  have h₁ := ceOn_applyMap (S := configurationSpace n (ℓ + 1)) (L := fun _ => L) (ρ' := ρ)
    hW.rational (fun a t _ w => hL _ w) {k} ((forgetCopy n ℓ k).fibreConst_mem v)
  have h₂ : (configurationSpace n (ℓ + 1)).act σ σ d
      (Forms.applyMap (fun _ => L) ((forgetCopy n ℓ k).fibreConst ρ v)) =
        Forms.applyMap (fun _ => L) ((configurationSpace n (ℓ + 1)).act σ σ d
          ((forgetCopy n ℓ k).fibreConst ρ v)) := by
    funext T z
    simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_coe, id_eq, Forms.applyMap,
      conjParity_pow_field hd.parity hW.sign_sign, LinearMap.smul_apply, hLd]
  refine toFlag_injective (Subtype.ext (funext fun V => funext fun y => ?_))
  rw [toFlag_innerField, fibreConst_fibreMap, h₁, h₂]
  exact (congrArg (_ • ·) (map_add L _ _).symm).trans (map_smul L _ _).symm

end FurtherNotions.OblomkovRozansky
