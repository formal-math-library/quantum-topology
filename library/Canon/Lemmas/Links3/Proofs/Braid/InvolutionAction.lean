import Canon.Lemmas.Braid.InvolutionFaithful
import Canon.Published3.Braid.CyclicProductAction

/-!
# The braid groups acting on free products of groups of order two

The proofs about the sphere with six marked points let the braid group on `n` strands act on the
free product of groups of order two with one factor for each natural number
(`Braid.BraidGroup.involutionAction`).  The official action is on the free product of the first `n`
of these factors.  The inclusion of one free product in the other respects the two actions, and the
action of the proofs fixes the generators of the other factors.
-/

namespace Published3.Links.InvolutionAction

open Braid

/-- The inclusion of the free product of `n` groups of order two in the free product of groups of
order two with one factor for each natural number. -/
def inclusion (n : ℕ) : CyclicProduct (Fin n) 2 →* InvolutionProduct ℕ :=
  CyclicProduct.lift (fun i => InvolutionProduct.gen i.val) fun i => by
    rw [sq, InvolutionProduct.gen_mul_gen]

/-- The inclusion sends `x_i` to `x_i`. -/
theorem inclusion_gen {n : ℕ} (i : Fin n) :
    inclusion n (CyclicProduct.gen i) = InvolutionProduct.gen i.val :=
  CyclicProduct.lift_gen _ _ i

/-- The inclusion is injective. -/
theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion n) := by
  let r : InvolutionProduct ℕ →* CyclicProduct (Fin n) 2 :=
    InvolutionProduct.lift (fun j => if h : j < n then CyclicProduct.gen ⟨j, h⟩ else 1) fun j => by
      split_ifs with h
      · rw [CyclicProduct.gen, ← map_mul]
        exact map_one _
      · rw [one_mul]
  refine Function.LeftInverse.injective (g := r) fun x => DFunLike.congr_fun
    (f := r.comp (inclusion n)) (g := MonoidHom.id _) (CyclicProduct.hom_ext fun i => ?_) x
  rw [MonoidHom.comp_apply, inclusion_gen, InvolutionProduct.lift_gen, dif_pos i.2,
    MonoidHom.id_apply]

/-- **The braid groups acting on free products of groups of order two.** The action of the proofs
restricts to the official one on the first `n` factors. -/
theorem involutionAction_inclusion {n : ℕ} (β : BraidGroup n) (x : CyclicProduct (Fin n) 2) :
    BraidGroup.involutionAction n β (inclusion n x) =
      inclusion n (CyclicProduct.braidAction n 2 β x) := by
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) :=
    BraidGroup.closure_range_σ n ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing x with
  | mem β hβ =>
    obtain ⟨i, rfl⟩ := hβ
    rw [BraidGroup.involutionAction_σ, CyclicProduct.braidAction, BraidGroup.lift_σ]
    have h : (InvolutionProduct.twist i.val (i.val + 1)).comp (inclusion n) = (inclusion n).comp
        (CyclicProduct.twist ⟨i, by omega⟩ ⟨i + 1, by omega⟩).toMonoidHom :=
      CyclicProduct.hom_ext fun j => ?_
    · have := DFunLike.congr_fun h x
      rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, inclusion_gen, MulEquiv.coe_toMonoidHom]
    by_cases h₁ : j = ⟨i, by omega⟩
    · subst h₁
      rw [InvolutionProduct.twist_left, CyclicProduct.twist_gen_left, map_mul, map_mul, map_inv,
        inclusion_gen, inclusion_gen, InvolutionProduct.gen_inv]
    by_cases h₂ : j = ⟨i + 1, by omega⟩
    · subst h₂
      rw [InvolutionProduct.twist_right i.val.succ_ne_self.symm, CyclicProduct.twist_gen_right,
        inclusion_gen]
    · rw [InvolutionProduct.twist_of_ne (Fin.val_ne_of_ne h₁) (Fin.val_ne_of_ne h₂),
        CyclicProduct.twist_gen_of_ne h₁ h₂, inclusion_gen]
  | one => simp
  | mul β γ _ _ hβ hγ => rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hγ, hβ]
  | inv β _ hβ =>
    rw [map_inv, map_inv, MulAut.inv_apply, MulAut.inv_apply, MulEquiv.symm_apply_eq, hβ,
      MulEquiv.apply_symm_apply]

/-- The action of the proofs fixes the generators of the factors from `n` on. -/
theorem involutionAction_gen_of_le {n j : ℕ} (hj : n ≤ j) (β : BraidGroup n) :
    BraidGroup.involutionAction n β (InvolutionProduct.gen j) = InvolutionProduct.gen j := by
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) :=
    BraidGroup.closure_range_σ n ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem β hβ =>
    obtain ⟨i, rfl⟩ := hβ
    rw [BraidGroup.involutionAction_σ, InvolutionProduct.twist_of_ne (by omega) (by omega)]
  | one => rw [map_one, MulAut.one_apply]
  | mul β γ _ _ hβ hγ => rw [map_mul, MulAut.mul_apply, hγ, hβ]
  | inv β _ hβ => rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hβ]

end Published3.Links.InvolutionAction
