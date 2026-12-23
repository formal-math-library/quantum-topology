/-
Vanishing of higher Tor along anti-isomorphisms of rings.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransport

/-!
# Higher Tor and anti-isomorphisms of rings

An anti-isomorphism of rings `φ : A → Bᵐᵒᵖ` with semilinear bijections of a right and of a left
module turns a balanced tensor product over `A` into the one over `B` with the factors in the other
order, and the vanishing of higher `Tor` over `A` into that over `B`.

## Main definitions

* `FloerLinks.Webster.tensorSwap`: the map of the balanced tensor products.

## Main results

* `FloerLinks.Webster.tensorSwap_bijective`: it is a bijection.
* `FloerLinks.Webster.IsTorAcyclic.of_antiEquiv`: the vanishing passes to the other order.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {A B : Type u} [Ring A] [Ring B] (φ : A ≃+* Bᵐᵒᵖ) {M M' : Type u} [AddCommGroup M]
  [Module Aᵐᵒᵖ M] [AddCommGroup M'] [Module B M'] (eM : M ≃+ M')
  (hM : ∀ (a : A) m, eM (op a • m) = (φ a).unop • eM m)

section Tensor

variable {N N' : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module Bᵐᵒᵖ N']
  (eN : N ≃+ N') (hN : ∀ (a : A) n, eN (a • n) = φ a • eN n)

/-- The tensor products over the two rings, with the factors in the other order. -/
def tensorSwap : BalancedTensorProduct A M N →+ BalancedTensorProduct B N' M' :=
  lift (((tmulHom B N' M').flip.compl₂ eN.toAddMonoidHom).comp eM.toAddMonoidHom) fun m a n => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.flip_apply, AddEquiv.coe_toAddMonoidHom, hM, hN]
    exact (tmulHom_balanced (eN n) (φ a).unop (eM m)).symm

/-- The value on an elementary tensor. -/
@[simp]
theorem tensorSwap_tmul (m : M) (n : N) :
    tensorSwap φ eM hM eN hN (tmulHom A M N m n) = tmulHom B N' M' (eN n) (eM m) :=
  rfl

/-- **The tensor products in the two orders are the same.** -/
theorem tensorSwap_bijective : Function.Bijective (tensorSwap φ eM hM eN hN) := by
  let ψ : B ≃+* Aᵐᵒᵖ := (RingEquiv.opOp B).trans φ.symm.op
  have hM' : ∀ (b : B) m, eM.symm (b • m) = ψ b • eM.symm m := fun b m => eM.injective <| by
    show eM (eM.symm (b • m)) = eM (op (φ.symm (op b)) • eM.symm m)
    rw [hM, eM.apply_symm_apply, eM.apply_symm_apply, φ.apply_symm_apply, unop_op]
  have hN' : ∀ (b : B) n, eN.symm (op b • n) = (ψ b).unop • eN.symm n := fun b n =>
    eN.injective <| by
      show eN (eN.symm (op b • n)) = eN (φ.symm (op b) • eN.symm n)
      rw [hN, eN.apply_symm_apply, eN.apply_symm_apply, φ.apply_symm_apply]
  refine Function.bijective_iff_has_inverse.2 ⟨tensorSwap ψ eN.symm hN' eM.symm hM', fun z => ?_,
    fun z => ?_⟩
  · exact DFunLike.congr_fun (addHom_ext (φ := (tensorSwap ψ eN.symm hN' eM.symm hM').comp
      (tensorSwap φ eM hM eN hN)) (ψ := AddMonoidHom.id _) fun m n => by simp) z
  · exact DFunLike.congr_fun (addHom_ext (φ := (tensorSwap φ eM hM eN hN).comp
      (tensorSwap ψ eN.symm hN' eM.symm hM')) (ψ := AddMonoidHom.id _) fun n m => by simp) z

include hM hN in
/-- `Tor_1` passes to the other order. -/
theorem TorOneVanishes.of_antiEquiv (h : TorOneVanishes A M N) : TorOneVanishes B N' M' := by
  have h' := torOneVanishes_iff_syzygy.1 h
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨w, rfl⟩ := (tensorSwap_bijective (N := ↥(syzygy A N)) (N' := ↥(syzygy Bᵐᵒᵖ N')) φ eM hM
    (syzygyTransport φ hN) (syzygyTransport_smul φ hN)).2 z
  refine (congrArg _ (h' (a₂ := 0) ((tensorSwap_bijective (N := N →₀ A) (N' := N' →₀ Bᵐᵒᵖ) φ eM hM
    (coverTransport φ eN) (coverTransport_smul φ eN)).1 ?_))).trans (map_zero _)
  rw [map_zero, map_zero, ← hz]
  clear hz
  induction w using tmul_induction with
  | zero => simp
  | tmul m n => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end Tensor

include hM in
/-- The vanishing of one higher `Tor` passes to the other order. -/
theorem TorVanishes.of_antiEquiv {n : ℕ} {N N' : Type u} [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module Bᵐᵒᵖ N'] (eN : N ≃+ N') (hN : ∀ (a : A) x, eN (a • x) = φ a • eN x)
    (h : TorVanishes A M n N) : TorVanishes B N' n M' := by
  induction n generalizing N N' with
  | zero => exact TorOneVanishes.of_antiEquiv φ eM hM eN hN h
  | succ n ih =>
    exact (torVanishes_syzygy_iff n N' M').2
      (ih (syzygyTransport φ hN) (fun a x => syzygyTransport_smul φ hN a x) h)

include hM in
/-- **The vanishing of higher `Tor` passes to the other order.** -/
theorem IsTorAcyclic.of_antiEquiv {N N' : Type u} [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module Bᵐᵒᵖ N'] (eN : N ≃+ N') (hN : ∀ (a : A) x, eN (a • x) = φ a • eN x)
    (h : IsTorAcyclic A M N) : IsTorAcyclic B N' M' := fun n =>
  TorVanishes.of_antiEquiv φ eM hM eN hN (h n)

end FloerLinks.Webster

end
