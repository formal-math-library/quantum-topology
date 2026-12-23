import Canon.Lemmas.Hopf.IndicatorCyclic
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid

/-!
# Homomorphisms on two factors of a tensor power

An endomorphism of the tensor square of a representation of a bialgebra that commutes with the
action also does so on two neighbouring factors of a tensor power
(`Hopf.isRepHom_adjacentOperator`).
-/

open scoped TensorProduct

namespace TensorPower

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {n : ℕ}

/-- Two vectors put into a pure tensor with one more factor at the end. -/
theorem insertTwo_snoc {a b : Fin n} (h : a ≠ b) (f : Fin n → V) (v : V) (z : V ⊗[R] V) :
    insertTwo ((Fin.castSucc_injective n).ne h) (Fin.snoc f v : Fin (n + 1) → V) z =
      Hopf.lastFactorEquiv R V n (insertTwo h f z ⊗ₜ v) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.add_tmul, map_add]
  | tmul x y =>
    rw [insertTwo_tmul, insertTwo_tmul, Hopf.lastFactorEquiv_tmul, ← Fin.snoc_update,
      ← Fin.snoc_update]

/-- Two vectors put at the end of a pure tensor. -/
theorem insertTwo_last (f : Fin n → V) (u v : V) (z : V ⊗[R] V) :
    insertTwo (Fin.castSucc_lt_last (Fin.last n)).ne
        (Fin.snoc (Fin.snoc f u : Fin (n + 1) → V) v : Fin (n + 2) → V) z =
      Hopf.lastFactorEquiv R V (n + 1)
        (TensorProduct.congr (Hopf.lastFactorEquiv R V n) (LinearEquiv.refl R V)
          ((TensorProduct.assoc R (⨂[R]^n V) V V).symm (PiTensorProduct.tprod R f ⊗ₜ z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
  | tmul x y =>
    rw [insertTwo_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, Hopf.lastFactorEquiv_tmul, Hopf.lastFactorEquiv_tmul,
      ← Fin.snoc_update, Fin.update_snoc_last, Fin.update_snoc_last]

/-- An operator on two neighbouring factors, none of them the last one. -/
theorem adjacentOperator_castSucc (X : Module.End R (V ⊗[R] V)) (i : Fin n) :
    adjacentOperator R V (n + 2) i.castSucc X =
      (Hopf.lastFactorEquiv R V (n + 1)).conj ((adjacentOperator R V (n + 1) i X).rTensor V) := by
  have h : (⟨i, by omega⟩ : Fin (n + 1)) ≠ ⟨i + 1, by omega⟩ := by simp
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  induction f using Fin.snocCases with
  | _ f v =>
    have h1 := adjacentOperator_tprod (k := R) i.castSucc
      ((Fin.castSucc_injective (n + 1)).ne h) rfl rfl X (Fin.snoc f v)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, insertTwo_snoc] at h1
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, h1,
      LinearEquiv.conj_apply_apply, ← Hopf.lastFactorEquiv_tmul, LinearEquiv.symm_apply_apply,
      LinearMap.rTensor_tmul, adjacentOperator_tprod (n := n + 1) i h rfl rfl]

/-- An operator on the last two factors. -/
theorem adjacentOperator_last (X : Module.End R (V ⊗[R] V)) :
    adjacentOperator R V (n + 2) (Fin.last n) X =
      (((TensorProduct.assoc R (⨂[R]^n V) V V).symm.trans
        (TensorProduct.congr (Hopf.lastFactorEquiv R V n) (LinearEquiv.refl R V))).trans
          (Hopf.lastFactorEquiv R V (n + 1))).conj (X.lTensor (⨂[R]^n V)) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  induction f using Fin.snocCases with
  | _ f v =>
    induction f using Fin.snocCases with
    | _ f u =>
      have h1 := adjacentOperator_tprod (k := R) (Fin.last n)
        (Fin.castSucc_lt_last (Fin.last n)).ne rfl rfl X (Fin.snoc (Fin.snoc f u) v)
      rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, insertTwo_last] at h1
      rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, h1,
        LinearEquiv.conj_apply_apply, ← Hopf.lastFactorEquiv_tmul, ← Hopf.lastFactorEquiv_tmul]
      simp

end TensorPower

namespace Hopf

variable {R A V : Type*} [CommRing R] [Ring A] [Bialgebra R A] [AddCommGroup V] [Module R V]
  {ρ : A →ₐ[R] Module.End R V}

/-- A homomorphism carried along an isomorphism of representations. -/
theorem IsRepHom.conj {W : Type*} [AddCommGroup W] [Module R W] {σ : A →ₐ[R] Module.End R W}
    {f : Module.End R V} (hf : IsRepHom ρ ρ f) {e : V ≃ₗ[R] W}
    (he : IsRepHom ρ σ e.toLinearMap) : IsRepHom σ σ (e.conj f) :=
  he.comp (hf.comp he.symm)

/-- An endomorphism of the tensor square of a representation acts by homomorphisms on two
neighbouring factors of a tensor power. -/
theorem isRepHom_adjacentOperator {X : Module.End R (V ⊗[R] V)}
    (hX : IsRepHom (tensorRep ρ ρ) (tensorRep ρ ρ) X) :
    ∀ (n : ℕ) (i : Fin (n - 1)), IsRepHom (tensorPowerRep ρ n) (tensorPowerRep ρ n)
      (TensorPower.adjacentOperator R V n i X)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | n + 2, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [TensorPower.adjacentOperator_last]
      refine ((IsRepHom.id (tensorPowerRep ρ n)).tensor hX).conj ?_
      exact (isRepHom_lastFactorEquiv ρ (n + 1)).comp
        (((isRepHom_lastFactorEquiv ρ n).tensor (IsRepHom.id ρ)).comp
          (isRepHom_assoc (tensorPowerRep ρ n) ρ ρ).symm)
    | cast i =>
      rw [TensorPower.adjacentOperator_castSucc]
      exact ((isRepHom_adjacentOperator hX (n + 1) i).tensor (IsRepHom.id ρ)).conj
        (isRepHom_lastFactorEquiv ρ (n + 1))

end Hopf
