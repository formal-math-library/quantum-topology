import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Coordinates

/-!
# The connection on the rows of a torsor algebra

A derivation of a torsor algebra that extends a derivation `d` of the base and commutes with the
coaction acts on the rows of a comatrix, by the Leibniz rule. In the coordinates of `n` rows of
non-zero volume in a field `K` with a derivation `δ` such that `d` becomes `h δ` it is `h ∇` for
an operator `∇` on `K ^ n` obeying the Leibniz rule for `δ`: the connection on the generic fibre
of the associated bundle.

## Main definitions

* `HopfAlgebra.AffineTorsor.derivationRows`: the action on rows.

## Main results

* `HopfAlgebra.AffineTorsor.exists_connection_coords`.
-/

noncomputable section

open Function TensorProduct

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field K] [Algebra k K] {n : ℕ} {c : Fin n → Fin n → H} (P : AffineTorsor k H B)

variable (c) in
/-- An equivariant derivation acting on rows. -/
def derivationRows (E : Derivation k P P)
    (hE : ∀ a, P.coaction.coact (E a) = (E : P →ₗ[k] P).rTensor H (P.coaction.coact a)) :
    P.rows c →+ P.rows c :=
  AddMonoidHom.mk' (fun w => ⟨fun j => E (w.1 j),
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j => by
        rw [hE, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 w.2 j, map_sum]
        simp⟩)
    fun w w' => Subtype.ext (funext fun j => by simp)

variable {P} {E : Derivation k P P}
  {hE : ∀ a, P.coaction.coact (E a) = (E : P →ₗ[k] P).rTensor H (P.coaction.coact a)}

/-- The value on a row. -/
theorem derivationRows_apply (w : P.rows c) (j : Fin n) :
    (P.derivationRows c E hE w).1 j = E (w.1 j) :=
  rfl

/-- The Leibniz rule on rows. -/
theorem derivationRows_smul {d : Derivation k B B}
    (hd : ∀ b, E (algebraMap B P b) = algebraMap B P (d b)) (b : B) (w : P.rows c) :
    P.derivationRows c E hE (b • w) = d b • w + b • P.derivationRows c E hE w :=
  Subtype.ext (funext fun j => by
    simp only [derivationRows_apply, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
      Pi.smul_apply]
    simp only [Algebra.smul_def, E.leibniz, hd, Algebra.algebraMap_self, RingHom.id_apply]
    ring)

variable (hdet : (Matrix.of c).det = 1) (v : Fin n → P.rows c) (ψ : B →ₐ[k] K)
  (hv : ψ (P.volume hdet v) ≠ 0)

include hv in
/-- The rows of non-zero volume have the standard coordinates. -/
theorem coords_self (i : Fin n) : P.coords hdet v ψ (v i) = Pi.single i 1 := by
  funext j
  rw [coords_apply]
  rcases eq_or_ne j i with rfl | h
  · rw [update_eq_self, Pi.single_eq_same, div_self hv]
  · rw [volume_update_self_of_ne hdet P v h.symm, map_zero, zero_div, Pi.single_eq_of_ne h]

include hv in
/-- **The connection in coordinates.** -/
theorem exists_connection_coords {d : Derivation k B B}
    (hd : ∀ b, E (algebraMap B P b) = algebraMap B P (d b)) {δ : Derivation k K K} {h : K}
    (h0 : h ≠ 0) (hψ : ∀ b, ψ (d b) = h * δ (ψ b)) :
    ∃ nabla : (Fin n → K) →+ Fin n → K,
      (∀ (a : K) (x : Fin n → K), nabla (a • x) = δ a • x + a • nabla x) ∧
        ∀ w : P.rows c,
          h • nabla (P.coords hdet v ψ w) = P.coords hdet v ψ (P.derivationRows c E hE w) := by
  let M : Fin n → Fin n → K := fun i =>
    h⁻¹ • P.coords hdet v ψ (P.derivationRows c E hE (v i))
  let nabla : (Fin n → K) →+ Fin n → K :=
    AddMonoidHom.mk' (fun x => (fun j => δ (x j)) + ∑ i, x i • M i) fun x y => by
      funext j
      simp [add_mul, Finset.sum_add_distrib]
      ring
  refine ⟨nabla, fun a x => ?_, fun w => ?_⟩
  · funext j
    simp [nabla, δ.leibniz, Finset.mul_sum, mul_assoc]
    ring
  · have hb : ∀ i, ψ (P.volume hdet (update v i w)) =
        ψ (P.volume hdet v) * P.coords hdet v ψ w i := fun i => by
      rw [coords_apply, mul_div_cancel₀ _ hv]
    have key := congrArg (fun x => P.coords hdet v ψ (P.derivationRows c E hE x))
      (P.volume_smul_eq_sum hdet v w)
    beta_reduce at key
    rw [derivationRows_smul hd, map_add, coords_smul, coords_smul, hψ, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ => by
        rw [derivationRows_smul hd, map_add, coords_smul, coords_smul, hψ, hb,
          coords_self hdet v ψ hv]] at key
    funext j
    have hj := congrFun key j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, δ.leibniz] at hj
    refine mul_left_cancel₀ hv ?_
    simp only [nabla, AddMonoidHom.mk'_apply, M, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Finset.sum_apply, mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => show _ = ψ (P.volume hdet v) *
        P.coords hdet v ψ w i * P.coords hdet v ψ (P.derivationRows c E hE (v i)) j by
      field_simp]
    linear_combination -hj

end HopfAlgebra.AffineTorsor
