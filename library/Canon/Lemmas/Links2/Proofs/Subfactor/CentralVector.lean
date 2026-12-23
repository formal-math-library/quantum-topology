import Canon.Lemmas.Subfactor.LabelGraph.Multiplicity
import Canon.Published2.CentralVector

/-!
# The bimodule maps of the central vectors of a tensor power

Let `N` be a subalgebra of a complex algebra `M`. The proofs on principal graphs attach to a central
vector `t` of the tensor power `M ⊗_N ⋯ ⊗_N M` a map of `N`-`N` bimodules from `N`, as a part of
`M`, to the tensor power. It is the map `n ↦ n t`.

## Main result

* `Published2.Links.CentralVector.centralHom_comp_unitEquiv`
-/

open TensorProduct MulOpposite Subfactor TensorPowerSucc Published2.CentralVector

namespace Published2.Links.CentralVector

attribute [local instance] TensorProduct.Algebra.module

variable {M : Type*} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- The algebra `N`, as a bimodule over itself, is the sub-bimodule of `M` that `1` generates. -/
noncomputable def unitEquiv : ↥N ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(unitSub N) where
  __ := TensorPowerSucc.linearMapOfTmul (AddMonoidHom.mk' (fun n : N => (⟨(zeroEquiv N).symm n,
      (mem_span_mk_one_iff N N _).2 (by rw [LinearEquiv.apply_symm_apply]; exact n.2)⟩ :
        ↥(unitSub N)))
      fun a b => Subtype.ext (map_add (zeroEquiv N).symm (a : M) b))
    fun a b n => Subtype.ext ((zeroEquiv N).injective (by
      obtain ⟨b, rfl⟩ := op_surjective b
      have h := zeroEquiv_tmul_smul N (a : M) (b : M) ((zeroEquiv N).symm n)
      rw [LinearEquiv.apply_symm_apply] at h
      refine Eq.trans ?_ h.symm
      refine (LinearEquiv.apply_symm_apply (zeroEquiv N) _).trans ?_
      rw [TensorProduct.Algebra.smul_def]
      simp [mul_assoc]))
  invFun z := ⟨zeroEquiv N z, (mem_span_mk_one_iff N N _).1 z.2⟩
  left_inv n := Subtype.ext ((zeroEquiv N).apply_symm_apply n)
  right_inv z := Subtype.ext ((zeroEquiv N).symm_apply_apply z)

/-- The map that the proofs attach to a central vector `t` of the tensor power with `k + 1` factors
is the bimodule map `n ↦ n t` of the central vector `t`, where `N` is read as a part of `M`. This
holds for every subalgebra `N` of a complex algebra, every `k` and every central vector `t`. -/
theorem centralHom_comp_unitEquiv (k : ℕ) (t : central N k) :
    centralHom k t ∘ₗ (unitEquiv N).toLinearMap =
      bimoduleHom (V := ↥(⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))) ⟨t, trivial⟩
        fun n => Subtype.ext (t.2 n) :=
  LinearMap.ext fun n => Subtype.ext
    (congrArg (fun x : M => lmul N k x t.1) ((zeroEquiv N).apply_symm_apply n))

end Published2.Links.CentralVector
