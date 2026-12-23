import Canon.KashiwaraVergne.TAut
import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# The element of `TAut` attached to a tangential derivation

The exponential of a tangential derivation, restricted to the Lie series, is an element of the
group of tangential automorphisms.

## Main results

* `KV.exists_mem_TAut_eq_tanExp`: an element of `KV.TAut K n` acts as `exp u`, for `u` in
  `KV.tder K n`.
-/

namespace KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- For every tangential derivation `u` some element of `TAut_n` acts on the Lie series as
`exp u`. -/
theorem exists_mem_TAut_eq_tanExp (u : tder K n) :
    ∃ F : TAut K n, ∀ f : lie K (Fin n),
      ((F : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ).unop f : Ass K (Fin n)) =
        tanExp (u : Fin n → Ass K (Fin n)) f := by
  have hu := fun k => (mem_tder_iff.mp u.2 k).1
  have hu' := fun k => (mem_tder_iff.mp ((tder K n).neg_mem u.2) k).1
  let e : lie K (Fin n) ≃ₗ[K] lie K (Fin n) :=
    { toFun := fun f => ⟨tanExp (u : Fin n → Ass K (Fin n)) f, tanExp_mem_lie hu f.2⟩
      invFun := fun f => ⟨tanExp (-(u : Fin n → Ass K (Fin n))) f, tanExp_mem_lie hu' f.2⟩
      map_add' := fun f g =>
        Subtype.ext (map_add (tanExp (u : Fin n → Ass K (Fin n))) (f : Ass K (Fin n)) g)
      map_smul' := fun c f =>
        Subtype.ext (map_smul (tanExp (u : Fin n → Ass K (Fin n))) c (f : Ass K (Fin n)))
      left_inv := fun f => Subtype.ext (by
        simpa using LinearMap.congr_fun (tanExp_neg_mul_tanExp (u : Fin n → Ass K (Fin n)))
          (f : Ass K (Fin n)))
      right_inv := fun f => Subtype.ext (by
        simpa using LinearMap.congr_fun (tanExp_mul_tanExp_neg (u : Fin n → Ass K (Fin n)))
          (f : Ass K (Fin n))) }
  exact ⟨⟨MulOpposite.op e, Subgroup.subset_closure ⟨u, u.2, fun _ => rfl⟩⟩, fun _ => rfl⟩

end KV
