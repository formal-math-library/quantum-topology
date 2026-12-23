import Canon.Lemmas.LieSuper.Ladder.GlTensor
import Canon.Lemmas.Links2.Proofs.LieSuper.FormData

/-!
# The exchanges of indices in the rung operator

The rung operator of the general linear Lie superalgebra is written in the proofs on coefficients
with four indices.  Its terms `LieSuper.GlTensor.flipL` and `LieSuper.GlTensor.flipR` exchange the
first and the third index, and the second and the fourth.  On a super vector space with a
homogeneous basis they are, in coordinates, the official graded actions
`TensorPower.superPermAction` of these two transpositions on tensors with four factors.

## Main results

* `Published2.Links.SuperForm.repr_superPermAction`: the action of a permutation in coordinates.
* `Published2.Links.SuperForm.coordinates_superPermAction_flipL`,
  `Published2.Links.SuperForm.coordinates_superPermAction_flipR`: the two exchanges.
-/

noncomputable section

open scoped TensorProduct

namespace Published2.Links.SuperForm

variable {K : Type*} [Field K] {I : Type*} {p : I → ZMod 2} {V : Type*} [AddCommGroup V]
  [Module K V] (𝓛 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝓛] (b : Module.Basis I K V)
  (hb : ∀ a, b a ∈ 𝓛 (p a))

include hb in
/-- The graded action of a permutation on tensors, in the coordinates of a homogeneous basis. -/
theorem repr_superPermAction {m : ℕ} (σ : Equiv.Perm (Fin m)) (t : ⨂[K]^m V) (a : Fin m → I) :
    (Basis.piTensorProduct fun _ => b).repr (TensorPower.superPermAction 𝓛 σ t) a =
      ((σ.superKoszulSign (p ∘ a ∘ σ) : ℤˣ) : ℤ) *
        (Basis.piTensorProduct fun _ => b).repr t (a ∘ σ) := by
  let B := Basis.piTensorProduct fun _ : Fin m => b
  refine LinearMap.congr_fun
    (f := Finsupp.lapply a ∘ₗ B.repr.toLinearMap ∘ₗ TensorPower.superPermAction 𝓛 σ)
    (g := (((σ.superKoszulSign (p ∘ a ∘ σ) : ℤˣ) : ℤ) : K) •
      (Finsupp.lapply (a ∘ σ) ∘ₗ B.repr.toLinearMap)) (B.ext fun c => ?_) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, B.repr_self, Basis.piTensorProduct_apply,
    superPermAction_tprod 𝓛 σ (fun i => p (c i)) _ fun i => hb (c i), map_smul, map_smul]
  have h : PiTensorProduct.tprod K ((fun i => b (c i)) ∘ σ.symm) = B (c ∘ σ.symm) :=
    (Basis.piTensorProduct_apply (fun _ => b) _).symm
  rw [h, B.repr_self, Finsupp.lapply_apply, Finsupp.lapply_apply]
  by_cases hc : c = a ∘ σ
  · subst hc
    have h' : (a ∘ σ) ∘ σ.symm = a := funext fun i => congrArg a (σ.apply_symm_apply i)
    rw [h', Finsupp.single_eq_same, Finsupp.single_eq_same]
    rfl
  · have h' : c ∘ σ.symm ≠ a := fun h' => hc (funext fun i => by
      rw [← h', Function.comp_apply, Function.comp_apply, σ.symm_apply_apply])
    rw [Finsupp.single_eq_of_ne h'.symm, Finsupp.single_eq_of_ne (Ne.symm hc), smul_zero, smul_zero]

include hb in
/-- **The exchange of the column indices.** On tensors with four factors over a super vector space
with a homogeneous basis of degrees `p`, the operator `flipR p` of the proofs is, in coordinates,
the official graded action of the transposition of the second and the fourth factor. -/
theorem coordinates_superPermAction_flipR (t : ⨂[K]^4 V) :
    coordinates b (TensorPower.superPermAction 𝓛 (Equiv.swap 1 3) t) =
      LieSuper.GlTensor.flipR p (coordinates b t) := by
  have hs : ∀ q : Fin 4 → ZMod 2, (Equiv.swap (1 : Fin 4) 3).superKoszulSign q =
      (-1) ^ (q 3 * q 2 + q 3 * q 1 + q 2 * q 1).val := by decide
  funext i j k l
  refine (repr_superPermAction 𝓛 b hb _ t _).trans ?_
  rw [hs]
  have h : ![i, j, k, l] ∘ Equiv.swap (1 : Fin 4) 3 = ![i, l, k, j] := by
    funext x
    fin_cases x <;> rfl
  rw [h]
  simp [LieSuper.sign, LieSuper.GlTensor.flipR_apply, coordinates]

include hb in
/-- **The exchange of the row indices.** On tensors with four factors over a super vector space
with a homogeneous basis of degrees `p`, the operator `flipL p` of the proofs is, in coordinates,
the official graded action of the transposition of the first and the third factor. -/
theorem coordinates_superPermAction_flipL (t : ⨂[K]^4 V) :
    coordinates b (TensorPower.superPermAction 𝓛 (Equiv.swap 0 2) t) =
      LieSuper.GlTensor.flipL p (coordinates b t) := by
  have hs : ∀ q : Fin 4 → ZMod 2, (Equiv.swap (0 : Fin 4) 2).superKoszulSign q =
      (-1) ^ (q 2 * q 1 + q 2 * q 0 + q 1 * q 0).val := by decide
  funext i j k l
  refine (repr_superPermAction 𝓛 b hb _ t _).trans ?_
  rw [hs]
  have h : ![i, j, k, l] ∘ Equiv.swap (0 : Fin 4) 2 = ![k, j, i, l] := by
    funext x
    fin_cases x <;> rfl
  rw [h]
  simp [LieSuper.sign, LieSuper.GlTensor.flipL_apply, coordinates]

end Published2.Links.SuperForm
