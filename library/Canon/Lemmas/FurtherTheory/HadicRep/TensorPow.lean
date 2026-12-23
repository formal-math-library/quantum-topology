/-
Tensor powers of representations of the h-adic quantum group.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.Lemmas.FurtherTheory.AGS.FactorProduct
import Canon.Lemmas.FurtherTheory.HadicRep.Mon

/-!
# Tensor powers of representations of the h-adic quantum group

The tensor powers in the category of representations, which are bracketed to the left, are the
tensor powers of the underlying modules. A map of algebras out of such a power, for a product in
which the factors pass each other by crossings, takes an elementary tensor to the ordered product
of the values on its factors.

## Main results

* `FurtherTheory.HadicRep.exists_equiv_tensorPow`, `FurtherTheory.HadicRep.hom_elemTensor`
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory.HadicRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {M : HadicRep Λ B α}

/-- The elementary tensors in a tensor power. -/
def elemTensor : (k : ℕ) → (Fin k → M.M) → (GluingPattern.tensorPow M k).M
  | 0, _ => (1 : ℂ⟦X⟧)
  | k + 1, x => (elemTensor k fun i => x i.castSucc) ⊗ₜ[ℂ⟦X⟧] x (Fin.last k)

/-- The tensor power is that of the underlying module. -/
theorem exists_equiv_tensorPow : ∀ k, ∃ θ : (⨂[ℂ⟦X⟧] _ : Fin k, M.M) ≃ₗ[ℂ⟦X⟧]
    (GluingPattern.tensorPow M k).M, ∀ x, θ (⨂ₜ[ℂ⟦X⟧] i, x i) = elemTensor k x
  | 0 => by
    let θ : (⨂[ℂ⟦X⟧] _ : Fin 0, M.M) ≃ₗ[ℂ⟦X⟧] ℂ⟦X⟧ := PiTensorProduct.isEmptyEquiv (Fin 0)
    have h (x : Fin 0 → M.M) : θ (⨂ₜ[ℂ⟦X⟧] i, x i) = 1 :=
      PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) x
    exact ⟨θ, h⟩
  | k + 1 => by
    obtain ⟨θ, hθ⟩ := exists_equiv_tensorPow k
    let θ' : (⨂[ℂ⟦X⟧] _ : Fin (k + 1), M.M) ≃ₗ[ℂ⟦X⟧]
        (GluingPattern.tensorPow M k).M ⊗[ℂ⟦X⟧] M.M :=
      PiTensorProduct.reindex ℂ⟦X⟧ (fun _ => M.M) (finSumFinEquiv (m := k) (n := 1)).symm ≪≫ₗ
        (PiTensorProduct.tmulEquiv ℂ⟦X⟧ M.M).symm ≪≫ₗ
          TensorProduct.congr θ (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
    refine ⟨θ', fun x => ?_⟩
    have h : θ' (⨂ₜ[ℂ⟦X⟧] i, x i) = θ (⨂ₜ[ℂ⟦X⟧] i, x (finSumFinEquiv (.inl i))) ⊗ₜ[ℂ⟦X⟧]
        x (finSumFinEquiv (.inr (0 : Fin 1))) := by
      simp only [θ', LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
        PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.congr_tmul,
        PiTensorProduct.subsingletonEquiv_apply_tprod, Equiv.symm_symm]
    exact h.trans (congrArg (· ⊗ₜ[ℂ⟦X⟧] x (Fin.last k)) (hθ fun i => x i.castSucc))

open GluingPattern _root_.AGS

/-- A multiplicative map on a tensor power takes an elementary tensor to the product of the values
on its factors. -/
theorem hom_elemTensor {N : Mon (HadicRep Λ B α)} {e : 𝟙_ (HadicRep Λ B α) ⟶ M} {p : M ⊗ M ⟶ M}
    (hη : e ▷ M ≫ p = (λ_ M).hom) (hη' : M ◁ e ≫ p = (ρ_ M).hom)
    (hμ : p ▷ M ≫ p = (α_ M M M).hom ≫ M ◁ p ≫ p) (c : ℕ → ℕ → (M ⊗ M ⟶ M ⊗ M)) :
    ∀ k, (∀ i j, i < j → j < k → IsPassing e p e p (c i j)) →
      (∀ i j l, i < j → j < l → l < k → IsBraided (c i j) (c i l) (c j l)) →
      ∀ f : tensorPow M k ⟶ N.X, tensorPowUnit e k ≫ f = N.mon.one →
        tensorPowMul (fun _ => p) c k ≫ f = (f ⊗ₘ f) ≫ N.mon.mul → ∀ x : Fin k → M.M,
          (f.hom (elemTensor k x) : HadicRepAlgebra.ofMon N) =
            (List.ofFn fun i => (show HadicRepAlgebra.ofMon N from
              (factorIncl e k i ≫ f).hom (x i))).prod
  | 0, _, _, f, h, _, x => LinearMap.congr_fun (congrArg Hom.hom h) (1 : ℂ⟦X⟧)
  | k + 1, hc, hb, f, h, hm, x => by
    obtain ⟨f', h', hm', hi, hf⟩ := FurtherTheory.AGS.exists_hom_init hη hη' hμ c k hc hb f h hm
    have ih := hom_elemTensor hη hη' hμ c k (fun i j hij hj => hc i j hij (Nat.lt_succ_of_lt hj))
      (fun i j l hij hjl hl => hb i j l hij hjl (Nat.lt_succ_of_lt hl)) f' h' hm'
      fun i => x i.castSucc
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    refine (LinearMap.congr_fun (congrArg Hom.hom hf) (elemTensor (k + 1) x)).trans ?_
    exact congrArg (· * (show HadicRepAlgebra.ofMon N from
      (factorIncl e (k + 1) (Fin.last k) ≫ f).hom (x (Fin.last k)))) (ih.trans
        (congrArg (fun g : Fin k → HadicRepAlgebra.ofMon N => (List.ofFn g).prod) (funext fun i =>
          LinearMap.congr_fun (congrArg Hom.hom (hi i)) (x i.castSucc))))

end FurtherTheory.HadicRep
