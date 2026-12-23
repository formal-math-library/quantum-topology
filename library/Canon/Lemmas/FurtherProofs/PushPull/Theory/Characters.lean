/-
The values of characters on the state sums of a commutative Frobenius algebra.
-/
import Canon.Lemmas.Frobenius.StateSumMaps

/-!
# Characters of a commutative Frobenius algebra and surfaces

Let `A` be a commutative Frobenius algebra over `k` with handle element `H`.  A connected surface of
genus `g` with at least one outgoing circle sends a tensor of elements of `A` to an element of a
tensor power of `A`.  A family of characters of `A` with values in a domain, one for each outgoing
circle, vanishes there unless all its members are equal.  Then its value is that of the character on
the product of the elements and of a power of `H`.

## Main definitions

* `FrobeniusAlgebra.characterPow`: the character of a tensor power of `A`.

## Main results

* `FrobeniusAlgebra.characterPow_stateSum`: the value on a surface.
-/

open scoped TensorProduct
open Coalgebra

noncomputable section

namespace FrobeniusAlgebra

variable {k A K : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing K] [Algebra k K]

/-- **The character of a tensor power**, from one character for each factor. -/
def characterPow {O : Type*} [Fintype O] (χ : O → A →ₐ[k] K) : (⨂[k] _ : O, A) →ₐ[k] K :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k O K).compLinearMap fun o => (χ o).toLinearMap)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])

@[simp]
theorem characterPow_tprod {O : Type*} [Fintype O] (χ : O → A →ₐ[k] K) (a : O → A) :
    characterPow χ (PiTensorProduct.tprod k a) = ∏ o, χ o (a o) :=
  (PiTensorProduct.lift.tprod _).trans (by simp)

variable [Coalgebra k A] [FrobeniusAlgebra k A]

/-- Two characters with values in a domain are orthogonal, unless they are equal. -/
theorem sum_character_mul_character [IsDomain K] {J : Type*} [Fintype J] {x y : J → A}
    (hxy : ∑ j, x j ⊗ₜ[k] y j = comul (1 : A)) (χ χ' : A →ₐ[k] K) [Decidable (χ' = χ)] :
    ∑ j, χ (x j) * χ' (y j) = if χ' = χ then χ (handleElement k A) else 0 := by
  split_ifs with h
  · rw [h, handleElement_eq_sum_mul_of_comul_one k A x y hxy, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul χ _ _).symm
  · obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 h
    have h1 := congrArg (Algebra.TensorProduct.productMap χ χ')
      ((comul_eq_sum_mul_tmul Finset.univ x y hxy a).symm.trans
        (comul_eq_sum_tmul_mul Finset.univ x y hxy a))
    simp only [map_sum, Algebra.TensorProduct.productMap_apply_tmul, map_mul] at h1
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 ha)
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_zero]
    refine Eq.trans ?_ (h1.symm.trans ?_) <;>
      exact Finset.sum_congr rfl fun j _ => by ring

variable {I O P : Type*} [Fintype I] [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P]
  [Unique P]

/-- **The value of characters on a connected surface.** -/
theorem characterPow_stateSum [IsDomain K] [DecidableEq (A →ₐ[k] K)] (s : I → P) (t : O → P)
    (g : P → ℕ) (χ : O → A →ₐ[k] K) (o₀ : O) (a : I → A) :
    characterPow χ (stateSum k A s t g (PiTensorProduct.tprod k a)) =
      if ∀ o, χ o = χ o₀ then
        χ o₀ (handleElement k A ^ (g default + (Fintype.card O - 1)) * ∏ i, a i) else 0 := by
  obtain ⟨J, _, x, y, hxy⟩ : ∃ (J : Type _) (_ : Fintype J) (x y : J → A),
      ∑ j, x j ⊗ₜ[k] y j = comul (1 : A) := by
    obtain ⟨S, hS⟩ := exists_comul_one_eq_sum k A
    exact ⟨S, inferInstance, fun j => (j : A × A).1, fun j => (j : A × A).2,
      (Finset.sum_coe_sort S fun i => i.1 ⊗ₜ[k] i.2).trans hS⟩
  have hsum := sum_counit_mul_smul Finset.univ x y hxy
  obtain ⟨c, hc⟩ : ∃ c, c = handleElement k A ^ g default * ∏ i, a i := ⟨_, rfl⟩
  have h1 (l : O → J) : characterPow χ (cospanForm k A s t g a (fun o => x (l o)) •
      PiTensorProduct.tprod k fun o => y (l o)) =
        (counit (c * ∏ o, x (l o)) : k) • ∏ o, χ o (y (l o)) := by
    rw [map_smul, characterPow_tprod, hc]
    exact congrArg (· • _) (cospanWeight_of_unique _ s t _ a _)
  rw [stateSum_tprod k A x y hxy, map_sum, Finset.sum_congr rfl fun l _ => h1 l]
  -- the outgoing circle `o₀` is summed first
  rw [Fintype.sum_equiv (Equiv.funSplitAt o₀ J) _ (fun q =>
    (counit (c * (∏ o : {o // o ≠ o₀}, x (q.2 o)) * x q.1) : k) •
      (χ o₀ (y q.1) * ∏ o : {o // o ≠ o₀}, χ o (y (q.2 o)))) fun l => by
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ o₀,
          Fintype.prod_eq_mul_prod_subtype_ne (fun o => χ o (y (l o))) o₀, mul_comm (x (l o₀)),
          mul_assoc]
        rfl, Fintype.sum_prod_type_right]
  have h2 (r : {o // o ≠ o₀} → J) :
      ∑ j, (counit (c * (∏ o, x (r o)) * x j) : k) •
          (χ o₀ (y j) * ∏ o : {o // o ≠ o₀}, χ o (y (r o))) =
        χ o₀ c * ∏ o : {o // o ≠ o₀}, χ o₀ (x (r o)) * χ o (y (r o)) := by
    conv_lhs => enter [2, j]; rw [← smul_mul_assoc, ← map_smul]
    rw [← Finset.sum_mul, ← map_sum, hsum, map_mul, map_prod, mul_assoc, Finset.prod_mul_distrib]
  have h3 : ∑ r : {o // o ≠ o₀} → J, ∏ o : {o // o ≠ o₀}, χ o₀ (x (r o)) * χ o (y (r o)) =
      ∏ o : {o // o ≠ o₀}, if χ o = χ o₀ then χ o₀ (handleElement k A) else 0 := by
    simp_rw [← sum_character_mul_character hxy (χ o₀)]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.sum_congr rfl fun r _ => h2 r, ← Finset.mul_sum, h3]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun (o : {o // o ≠ o₀}) _ => if_pos (h o), Finset.prod_const,
      Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc, pow_add]
    simp only [map_mul, map_pow]
    ring
  · push Not at h
    obtain ⟨o, ho⟩ := h
    have ho' : o ≠ o₀ := fun e => ho (e ▸ rfl)
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨o, ho'⟩) (if_neg ho), mul_zero]

end FrobeniusAlgebra
