import Canon.Lemmas.Hecke.TensorPerm
import Canon.Published.Hecke.Normalisation
import Canon.Published.Hecke.PermutationModule

/-!
# The permutation module of words with different letters

The permutation module `Published.Hecke.permutationModule` in which every letter occurs once has a
basis of the permutations, read as words. The Hecke algebra `T i * T i = (s - s⁻¹) • T i + 1` acts
on it by `Published.Hecke.permutationRep`. On the free module on the permutations the representation
`HeckeAlgebraB.TensorRep.permRep` is an action of the Hecke algebra
`T i * T i = (s² - 1) • T i + s²`. For every unit `s` the two representations are the same.

## Main definitions

* `Published.Links.HeckePermutation.wordEquiv`: the permutations as tensors.

## Main results

* `Published.Links.HeckePermutation.wordEquiv_permRep`: the two representations agree.
-/

open scoped TensorProduct
open HeckeAlgebraB HeckeAlgebraB.TensorRep Published.Hecke
open Equiv (Perm swap)

namespace Published.Links.HeckePermutation

variable {K : Type*} [CommRing K] {m : ℕ}

/-- In the word of a permutation every letter occurs once. -/
theorem card_filter_perm (w : Perm (Fin m)) (i : Fin m) :
    (Finset.univ.filter (w · = i)).card = 1 :=
  Finset.card_eq_one.2 ⟨w.symm i, by ext; simp [Equiv.eq_symm_apply]⟩

variable (K m) in
/-- The map that sends a permutation to the tensor of its word. -/
noncomputable def toTensor :
    (Perm (Fin m) →₀ K) →ₗ[K] permutationModule K m fun _ : Fin m => 1 :=
  Finsupp.linearCombination K fun w : Perm (Fin m) =>
    ⟨word K w, Submodule.subset_span ⟨w, card_filter_perm w, rfl⟩⟩

theorem toTensor_single (w : Perm (Fin m)) :
    (toTensor K m (Finsupp.single w 1) : ⨂[K]^m (Fin m → K)) = word K w := by
  rw [toTensor, Finsupp.linearCombination_single, one_smul]

/-- The tensors of the permutations are a basis. -/
theorem toTensor_bijective : Function.Bijective (toTensor K m) := by
  constructor
  · have h : LinearIndependent K fun w : Perm (Fin m) => word K w := by
      simp only [← wordBasis_apply]
      exact (wordBasis K (Fin m) m).linearIndependent.comp _ DFunLike.coe_injective
    refine Function.Injective.of_comp (f := Subtype.val) ?_
    have h' : (permutationModule K m fun _ : Fin m => 1).subtype ∘ₗ toTensor K m =
        Finsupp.linearCombination K fun w : Perm (Fin m) => word K w :=
      Finsupp.lhom_ext' fun w => LinearMap.ext_ring (by simp [toTensor])
    exact (congrArg (fun f => Function.Injective f) (congrArg DFunLike.coe h')).mpr h
  · intro x
    suffices h : (x : ⨂[K]^m (Fin m → K)) ∈ (LinearMap.range (toTensor K m)).map
        (permutationModule K m fun _ : Fin m => 1).subtype by
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := h
      exact ⟨z, Subtype.ext hz⟩
    refine Submodule.span_le.2 ?_ x.2
    rintro _ ⟨v, hv, rfl⟩
    have hv' : Function.Bijective v := Function.bijective_iff_existsUnique v |>.2 fun i => by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (hv i)
      simp only [Finset.ext_iff, Finset.mem_filter_univ, Finset.mem_singleton] at hj
      exact ⟨j, (hj j).2 rfl, fun k hk => (hj k).1 hk⟩
    exact ⟨_, ⟨Finsupp.single (Equiv.ofBijective v hv') 1, rfl⟩, toTensor_single _⟩

variable (K m) in
/-- The isomorphism from the free module on the permutations to the permutation module, which sends
a permutation to the tensor of its word. -/
noncomputable def wordEquiv :
    (Perm (Fin m) →₀ K) ≃ₗ[K] permutationModule K m fun _ : Fin m => 1 :=
  LinearEquiv.ofBijective (toTensor K m) toTensor_bijective

/-- **The two representations agree.** For every unit `s`, `HeckeAlgebraB.TensorRep.permRep` is the
representation `Published.Hecke.permutationRep` on the permutation module in which every letter
occurs once. The two Hecke algebras are identified by `Published.Hecke.normalisationEquiv`, which
sends the generator `T i` to `s⁻¹ • T i`. -/
theorem wordEquiv_permRep (s : Kˣ) (x : HeckeAlgebraB K ((s : K) - (s⁻¹ : Kˣ)) 1 m)
    (z : Perm (Fin m) →₀ K) :
    wordEquiv K m (permRep ((s : K) ^ 2) s (sq _).symm m (normalisationEquiv s m x) z) =
      permutationRep s (fun _ => 1) x (wordEquiv K m z) := by
  let φ : HeckeAlgebraB K ((s : K) - (s⁻¹ : Kˣ)) 1 m →ₐ[K] Module.End K (Perm (Fin m) →₀ K) :=
    (permRep ((s : K) ^ 2) s (sq _).symm m).comp (normalisationEquiv s m).toAlgHom
  let ψ : HeckeAlgebraB K ((s : K) - (s⁻¹ : Kˣ)) 1 m →ₐ[K] Module.End K (Perm (Fin m) →₀ K) :=
    ((wordEquiv K m).symm.conjAlgEquiv K).toAlgHom.comp (permutationRep s fun _ => 1)
  suffices h : φ = ψ by
    have h' := congrArg (wordEquiv K m) (DFunLike.congr_fun (DFunLike.congr_fun h x) z)
    exact h'.trans ((wordEquiv K m).apply_symm_apply _)
  refine algHom_ext _ _ fun i => hom_ext_perm fun w => (wordEquiv K m).injective ?_
  refine Eq.trans (Subtype.ext ?_) ((wordEquiv K m).apply_symm_apply _).symm
  have hφ : φ (T _ _ i) = ((s⁻¹ : Kˣ) : K) • placeOp ((s : K) ^ 2) s (posL i) (posR i) := by
    change permRep _ _ _ m (scaleHom _ _ _ m (T _ _ i)) = _
    rw [scaleHom, lift_T, map_smul, permRep_T]
  have hr : word K (w * swap (posL i) (posR i) : Perm (Fin m)) = word K (exchanged w i) := rfl
  have hw : ((permutationRep s fun _ => 1) (T _ _ i) (toTensor K m (Finsupp.single w 1)) :
      ⨂[K]^m (Fin m → K)) = tensorRep s m m (T _ _ i) (word K w) :=
    congrArg (tensorRep s m m (T _ _ i)) (toTensor_single w)
  refine Eq.trans ?_ hw.symm
  change ((toTensor K m) (φ (T _ _ i) (Finsupp.single w 1)) : ⨂[K]^m (Fin m → K)) = _
  have hs : ((s⁻¹ : Kˣ) : K) * s = 1 := s.inv_mul
  rw [hφ, LinearMap.smul_apply, placeOp_single, map_smul, map_add, map_smul, map_smul,
    Submodule.coe_smul, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, toTensor_single,
    toTensor_single, hr, tensorRep_T_word]
  change _ = ite (w (posL i) = w (posR i)) _ (_ + ite (w (posR i) < w (posL i)) _ _)
  rcases lt_or_gt_of_ne (w.injective.ne (a₁ := posL i) (a₂ := posR i)
    (Fin.ne_of_val_ne (by simp [posL, posR]))) with h | h
  · rw [alpha_of_lt _ _ h, beta_of_lt _ h, if_neg h.ne, if_neg h.not_gt, zero_smul, zero_add,
      add_zero, smul_smul, hs, one_smul]
  · rw [alpha_of_gt _ _ h, beta_of_gt _ h, if_neg h.ne', if_pos h]
    match_scalars
    · linear_combination (s : K) * hs
    · linear_combination hs

end Published.Links.HeckePermutation
