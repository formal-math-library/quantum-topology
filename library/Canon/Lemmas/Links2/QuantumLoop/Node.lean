/-
The relations at one node of a quantum affine algebra.
-/
import Canon.QuantumGroup.CartanSlTwo
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation

/-!
# The relations at one node

The generators of a quantum affine algebra at a node `i` satisfy the relations of the quantum affine
algebra of `sl(2)` with the parameter `q_i`.

* `Published2.QuantumLoop.lift_nodeValue_rel`.
-/

namespace Published2.QuantumLoop

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*}

/-- The generator at the node `i` with the name of a generator for `sl(2)`. -/
def nodeGen (i : I) : Gen (Fin 1) → Gen I
  | .inl (s, _, r) => .inl (s, i, r)
  | .inr (.inl (_, r)) => .inr (.inl (i, r))
  | .inr (.inr (.inl (s, _))) => .inr (.inr (.inl (s, i)))
  | .inr (.inr (.inr s)) => .inr (.inr (.inr s))

/-- The map of free algebras that names the generators at the node `i`. -/
noncomputable def nodeFree (i : I) : FreeAlgebra ℂ (Gen (Fin 1)) →ₐ[ℂ] FreeAlgebra ℂ (Gen I) :=
  FreeAlgebra.lift ℂ fun g => FreeAlgebra.ι ℂ (nodeGen i g)

@[simp]
theorem nodeFree_freeX (i : I) (s : ℤˣ) (j : Fin 1) (r : ℤ) :
    nodeFree i (freeX s j r) = freeX s i r := by
  simp [nodeFree, freeX, nodeGen]

@[simp]
theorem nodeFree_freeH (i : I) (j : Fin 1) (r : {r : ℤ // r ≠ 0}) :
    nodeFree i (freeH j r) = freeH i r := by
  simp [nodeFree, freeH, nodeGen]

@[simp]
theorem nodeFree_freeK (i : I) (s : ℤˣ) (j : Fin 1) : nodeFree i (freeK s j) = freeK s i := by
  simp [nodeFree, freeK, nodeGen]

@[simp]
theorem nodeFree_freeC (i : I) (s : ℤˣ) : nodeFree i (freeC s) = freeC s := by
  simp [nodeFree, freeC, nodeGen]

@[simp]
theorem nodeFree_freeCPow (i : I) (n : ℤ) : nodeFree i (freeCPow n) = freeCPow n := by
  unfold freeCPow
  split_ifs <;> simp

variable (C : CartanDatum I) (q : ℂˣ)

/-- The parameter of the node. -/
theorem qPow_slTwo (p : ℂˣ) (j : Fin 1) : qPow CartanDatum.slTwo p j = p :=
  pow_one p

@[simp]
theorem nodeFree_freePhi (i : I) (s : ℤˣ) (j : Fin 1) (n : ℤ) :
    nodeFree i (freePhi CartanDatum.slTwo (qPow C q i) s j n) = freePhi C q s i n := by
  unfold freePhi
  split_ifs
  · rw [map_mul, nodeFree_freeK, map_expCoeff, qPow_slTwo]
    congr 2
    funext m
    split_ifs
    · exact map_zero _
    · rw [map_smul, nodeFree_freeH]
  · exact map_zero _

/-- The names respect the relations. -/
theorem nodeFree_rel (i : I) {u v : FreeAlgebra ℂ (Gen (Fin 1))}
    (h : Rel CartanDatum.slTwo (qPow C q i) u v) : Rel C q (nodeFree i u) (nodeFree i v) := by
  have hC : ∀ j l, CartanDatum.slTwo.cartan j l = C.cartan i i := fun j l => by
    rw [Subsingleton.elim l j, CartanDatum.cartan_diag, CartanDatum.cartan_diag]
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, j, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ |
    ⟨j, l, r, rfl, rfl⟩ | ⟨s, j, l, r, rfl, rfl⟩ | ⟨j, l, r, t, rfl, rfl⟩ |
    ⟨s, j, l, r, t, rfl, rfl⟩ | ⟨s, j, l, r, t, rfl, rfl⟩ | ⟨j, r, t, rfl, rfl⟩ |
    ⟨j, l, r, t, hjl, rfl, rfl⟩ | ⟨s, j, l, r, t, hjl, rfl, rfl⟩
  · exact .inl ⟨s, by simp, by simp⟩
  · exact .inr <| .inl ⟨nodeGen i g, by simp [nodeFree, freeC, nodeGen],
      by simp [nodeFree, freeC, nodeGen]⟩
  · exact .inr <| .inr <| .inl ⟨s, i, by simp, by simp⟩
  · exact .inr <| .inr <| .inr <| .inl ⟨i, i, by simp, by simp⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inl ⟨i, i, r, by simp, by simp⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, i, r, by simp, by
      rw [map_smul, map_mul, nodeFree_freeX, nodeFree_freeK, qPow_slTwo, hC]⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, i, r, t, by simp, by
      rw [apply_ite (nodeFree i), map_zero, map_smul, map_sub, nodeFree_freeCPow, nodeFree_freeCPow,
        qPow_slTwo, qPow_slTwo, hC]⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, i, r, t, by simp, by
      rw [map_smul, map_mul, nodeFree_freeX, nodeFree_freeCPow, qPow_slTwo, hC]⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, i, r, t,
      by simp only [map_sub, map_smul, map_mul, nodeFree_freeX, qPow_slTwo, hC],
      by simp only [map_sub, map_smul, map_mul, nodeFree_freeX, qPow_slTwo, hC]⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, r, t,
      by simp, by simp only [map_sub, map_smul, map_mul, nodeFree_freePhi, nodeFree_freeCPow,
        qPow_slTwo]⟩
  · exact absurd (Subsingleton.elim _ _) hjl
  · exact absurd (Subsingleton.elim _ _) hjl

/-- The element of the quantum affine algebra at the node `i` that belongs to a generator of the
quantum affine algebra of `sl(2)`: `x^±_r`, `h_r`, `k^{±1}` and `c^{±1/2}` name `x^±_{i,r}`,
`h_{i,r}`, `k_i^{±1}` and `c^{±1/2}`. -/
noncomputable def nodeValue (i : I) : Gen (Fin 1) → QuantumAffine C q
  | .inl (s, _, r) => x C q s i r
  | .inr (.inl (_, r)) => h C q i r
  | .inr (.inr (.inl (s, _))) => k C q s i
  | .inr (.inr (.inr s)) => cHalf C q s

/-- The values on words. -/
theorem lift_nodeValue (i : I) (u : FreeAlgebra ℂ (Gen (Fin 1))) :
    FreeAlgebra.lift ℂ (nodeValue C q i) u = mk C q (nodeFree i u) := by
  have key : FreeAlgebra.lift ℂ (nodeValue C q i) = (mk C q).comp (nodeFree i) :=
    FreeAlgebra.hom_ext (by ext (_ | _ | _ | _) <;> simp [nodeFree] <;> rfl)
  rw [key, AlgHom.comp_apply]

/-- **The generators at a node satisfy the relations for `sl(2)`.** -/
theorem lift_nodeValue_rel (i : I) (u v : FreeAlgebra ℂ (Gen (Fin 1)))
    (h : Rel CartanDatum.slTwo (qPow C q i) u v) :
    FreeAlgebra.lift ℂ (nodeValue C q i) u = FreeAlgebra.lift ℂ (nodeValue C q i) v := by
  rw [lift_nodeValue, lift_nodeValue]
  exact mk_eq_of_rel (nodeFree_rel C q i h)

end Published2.QuantumLoop
