/-
Appended strands pass from one order to the other.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.InducedStrips
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransitive

/-!
# Appended strands and an exchange of orders

Let `j : B → R` be multiplicative, with `f`, `f'` idempotents of `B` and `e`, `g` idempotents of
`R`, and let the elements of `R` above `e` and above `g` be free on the left over `B` on pieces
under `f` and `f'`. A right module over the corner of `f` induces one over the corner of `e`. Its
product with the strip from `e` to `g` is induced from the product with the strip from `f` to `f'`
inside `B`, naturally, and its higher `Tor` vanishes if that inside `B` does.

The intended case has for `j` the juxtaposition of a box with the strands appended to it, for
`f` and `f'` the two orders inside the box and for `e` and `g` the two orders of all strands.

## Main definitions

* `FloerLinks.Webster.Strip.pushLinearRight`: the product with a strip inside `B`, on the right.
* `FloerLinks.Webster.appendedProductEquiv`: the exchange.

## Main results

* `FloerLinks.Webster.appendedProductEquiv_tmul`, `FloerLinks.Webster.appendedProductEquiv_map`:
  its value and its naturality.
* `FloerLinks.Webster.isTorAcyclic_appended`: the vanishing.
* `FloerLinks.Webster.IsLeftFree.injective_map`: inducing keeps injections.
-/

noncomputable section

universe u v w

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {B R : Type u} [Ring B] [Ring R] {j : B →ₙ+* R} {e g : R} {f f' : B}
  {he : IsIdempotentElem e} {hg : IsIdempotentElem g} {hf : IsIdempotentElem f}
  {hf' : IsIdempotentElem f'} {M M' : Type u} [AddCommGroup M] [Module hf.Cornerᵐᵒᵖ M]
  [AddCommGroup M'] [Module hf.Cornerᵐᵒᵖ M']

namespace Strip

/-- The product with a strip inside `B` as a map of left modules. -/
def pushLinearLeft : BalancedTensorProduct hf'.Corner
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (Strip j hf' (NonUnitalRingHom.id R) hg) →ₗ[hf.Corner]
      Strip j hf (NonUnitalRingHom.id R) hg where
  toFun := pushHom
  map_add' := map_add _
  map_smul' a z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => exact ext (by simp [mul_assoc])
    | add p q hp hq => simp only [smul_add, map_add, hp, hq, RingHom.id_apply]

/-- The product with a strip inside `B` as a map of right modules. -/
def pushLinearRight : BalancedTensorProduct hf'.Corner
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (Strip j hf' (NonUnitalRingHom.id R) hg) →ₗ[hg.Cornerᵐᵒᵖ]
      Strip j hf (NonUnitalRingHom.id R) hg where
  toFun := pushHom
  map_add' := map_add _
  map_smul' a z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => exact ext (by simp [mul_assoc])
    | add p q hp hq => simp only [smul_add, map_add, hp, hq, RingHom.id_apply]

end Strip

variable {ι : Type v} {u : ι → B} {w : ι → R}

/-- A module tensored with the elements above `g`, split at the strips inside `B`. -/
def appendedHom : BalancedTensorProduct hf'.Corner
    (BalancedTensorProduct hf.Corner M
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf'))
    (Strip j hf' (NonUnitalRingHom.id R) hg) →ₗ[hg.Cornerᵐᵒᵖ]
      BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) hg) where
  toFun z := map (LinearMap.id : M →ₗ[hf.Cornerᵐᵒᵖ] M) Strip.pushLinearLeft
    (tensorAssoc hf.Corner hf'.Corner M
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg) z)
  map_add' z z' := by simp only [map_add]
  map_smul' b z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul m y =>
      induction m using tmul_induction with
      | zero => simp
      | tmul m x =>
        simp only [smul_tmul_right, tensorAssoc_tmul, map_tmulHom, LinearMap.id_apply,
          RingHom.id_apply]
        exact congrArg _ (map_smul Strip.pushLinearRight b (tmulHom _ _ _ x y))
      | add p q hp hq =>
        simp only [map_add, AddMonoidHom.add_apply, smul_add, RingHom.id_apply] at hp hq ⊢
        rw [hp, hq]
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]

@[simp] theorem appendedHom_tmul (m : M)
    (x : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (y : Strip j hf' (NonUnitalRingHom.id R) hg) :
    appendedHom (tmulHom hf'.Corner _ _ (tmulHom hf.Corner M _ m x) y) =
      tmulHom hf.Corner M _ m (Strip.pushHom (tmulHom hf'.Corner _ _ x y)) :=
  rfl

theorem appendedHom_map (φ : M →ₗ[hf.Cornerᵐᵒᵖ] M')
    (z : BalancedTensorProduct hf'.Corner
      (BalancedTensorProduct hf.Corner M
        (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf'))
      (Strip j hf' (NonUnitalRingHom.id R) hg)) :
    map φ LinearMap.id (appendedHom z) =
      appendedHom (map (mapRightLinear (B := hf'.Corner)
        (X := Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf') φ) LinearMap.id z) := by
  induction z using tmul_induction with
  | zero => simp
  | tmul m y =>
    induction m using tmul_induction with
    | zero => simp
    | tmul m x => rfl
    | add p q hp hq => simp only [map_add, AddMonoidHom.add_apply, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

variable (h : IsLeftFree j g u w) (hu : ∀ m, f' * u m = u m ∧ u m * f' = u m)

include h hu in
/-- If the pieces above `g` lie under `f'`, the split is bijective. -/
theorem appendedHom_bijective :
    Function.Bijective (appendedHom : BalancedTensorProduct hf'.Corner
      (BalancedTensorProduct hf.Corner M
        (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf'))
      (Strip j hf' (NonUnitalRingHom.id R) hg) →ₗ[hg.Cornerᵐᵒᵖ]
        BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) hg)) :=
  (map_id_equiv_bijective (M := M) (LinearEquiv.ofBijective Strip.pushLinearLeft
    (h.pushHom_bijective hu))).comp (tensorAssoc hf.Corner hf'.Corner M
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg)).bijective

variable (h₁ : j f * e = j f) (h₂ : e * j f = j f)

/-- The product of an induced module with the strip between the orders is induced from the product
inside `B`. -/
def appendedProductEquiv :
    BalancedTensorProduct he.Corner
        (BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) he))
        (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) ≃ₗ[hg.Cornerᵐᵒᵖ]
      BalancedTensorProduct hf'.Corner
        (BalancedTensorProduct hf.Corner M
          (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf'))
        (Strip j hf' (NonUnitalRingHom.id R) hg) :=
  (inducedProductEquiv h₁ h₂).trans
    (LinearEquiv.ofBijective appendedHom (appendedHom_bijective h hu)).symm

theorem appendedProductEquiv_eq_iff
    (z : BalancedTensorProduct he.Corner
      (BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) he))
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg))
    (z' : BalancedTensorProduct hf'.Corner
      (BalancedTensorProduct hf.Corner M
        (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf'))
      (Strip j hf' (NonUnitalRingHom.id R) hg)) :
    appendedProductEquiv h hu h₁ h₂ z = z' ↔ inducedProductEquiv h₁ h₂ z = appendedHom z' := by
  rw [appendedProductEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
    LinearEquiv.ofBijective_apply]

/-- The value at elements with the same product in `R`. -/
theorem appendedProductEquiv_tmul (m : M) (a : Strip j hf (NonUnitalRingHom.id R) he)
    (b : Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg)
    (x : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (y : Strip j hf' (NonUnitalRingHom.id R) hg) (hab : a.val * b.val = j x.val * y.val) :
    appendedProductEquiv h hu h₁ h₂ (tmulHom he.Corner _ _ (tmulHom hf.Corner M _ m a) b) =
      tmulHom hf'.Corner _ _ (tmulHom hf.Corner M _ m x) y := by
  rw [appendedProductEquiv_eq_iff, inducedProductEquiv_tmul, appendedHom_tmul]
  exact congrArg _ (Strip.ext (by simpa using hab))

/-- The exchange is natural in the module. -/
theorem appendedProductEquiv_map (φ : M →ₗ[hf.Cornerᵐᵒᵖ] M')
    (z : BalancedTensorProduct he.Corner
      (BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) he))
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg)) :
    appendedProductEquiv h hu h₁ h₂
        (map (mapRightLinear (B := he.Corner) (X := Strip j hf (NonUnitalRingHom.id R) he) φ)
          LinearMap.id z) =
      map (mapRightLinear (B := hf'.Corner)
          (X := Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf') φ) LinearMap.id
        (appendedProductEquiv h hu h₁ h₂ z) := by
  obtain ⟨z', hz'⟩ : ∃ z', appendedProductEquiv h hu h₁ h₂ z = z' := ⟨_, rfl⟩
  rw [hz', appendedProductEquiv_eq_iff, ← appendedHom_map,
    ← (appendedProductEquiv_eq_iff h hu h₁ h₂ z z').1 hz']
  clear hz'
  induction z using tmul_induction with
  | zero => simp
  | tmul m b =>
    induction m using tmul_induction with
    | zero => simp
    | tmul m a => rfl
    | add p q hp hq => simp only [map_add, AddMonoidHom.add_apply, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {κ : Type w} {u₀ : κ → B} {w₀ : κ → R}

include h hu h₁ h₂ in
/-- The higher `Tor` of an induced module against the strip between the orders vanishes if that of
the module against the strip inside `B` does. -/
theorem isTorAcyclic_appended (h₀ : IsLeftFree j e u₀ w₀)
    (hu₀ : ∀ m, f * u₀ m = u₀ m ∧ u₀ m * f = u₀ m)
    (hM : IsTorAcyclic hf.Corner M
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')) :
    IsTorAcyclic he.Corner
      (BalancedTensorProduct hf.Corner M (Strip j hf (NonUnitalRingHom.id R) he))
      (Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) := by
  have : Module.Projective hf.Corner (Strip j hf (NonUnitalRingHom.id R) he) := h₀.projective hu₀
  have : Module.Projective hf'.Corner (Strip j hf' (NonUnitalRingHom.id R) hg) := h.projective hu
  refine isTorAcyclic_induced h₁ h₂ isTorAcyclic_of_projective_right fun n => ?_
  exact ((IsTorAcyclic.tensor_right hM isTorAcyclic_of_projective_right
    isTorAcyclic_of_projective_right) n).congr_right
      (LinearEquiv.ofBijective Strip.pushLinearLeft (h.pushHom_bijective hu))

include h hu in
/-- Inducing towards `g` keeps injections. -/
theorem IsLeftFree.injective_map {N N' : Type u} [AddCommGroup N] [Module hf'.Cornerᵐᵒᵖ N]
    [AddCommGroup N'] [Module hf'.Cornerᵐᵒᵖ N'] {φ : N →ₗ[hf'.Cornerᵐᵒᵖ] N'}
    (hφ : Function.Injective φ) :
    Function.Injective (map φ
      (LinearMap.id : Strip j hf' (NonUnitalRingHom.id R) hg →ₗ[hf'.Corner] _)) := by
  have : Module.Projective hf'.Corner (Strip j hf' (NonUnitalRingHom.id R) hg) := h.projective hu
  exact injective_map_of_projective_right hφ

end FloerLinks.Webster

end
