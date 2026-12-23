/-
The Birman–Wenzl–Murakami algebras modulo the cups over caps.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.BMW.MinusForm
import Canon.Published3.Hecke.GroupAlgebra

/-!
# The Hecke quotient of the Birman–Wenzl–Murakami algebras

* `Published3.BWMAlgebra.exists_toHecke`: the map to the Hecke algebra that kills the `e i`.
* `Published3.BWMAlgebra.exists_toGroupAlgebra`: for `z = 0` the map to the group algebra of the
  symmetric group.
-/

namespace Published3.BWMAlgebra

open _root_.BWMAlgebra HeckeAlgebraB

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- There is a map to the Hecke algebra with the relation `T ^ 2 = -z T + 1` that takes the
crossings to the generators and the cups over caps to `0`. -/
theorem exists_toHecke {c : R} (hc : c = -z) (n : ℕ) :
    ∃ φ : BWMAlgebra R lam δ z n →ₐ[R] HeckeAlgebraB R c 1 n,
      (∀ i, φ (g lam δ z i : BWMAlgebra R lam δ z n) = T c 1 i) ∧ ∀ i, φ (e lam δ z i) = 0 := by
  let _ : Invertible (1 : R) := invertibleOne
  have h : Relations lam δ z (unitT c 1 n) fun _ => 0 :=
    { e_mul_e := fun _ => by simp
      braid := fun i j hij => T_braid c 1 i j hij.symm
      g_comm := fun i j hij => T_comm c 1 i j hij
      g_e_comm := fun _ _ _ => by simp
      e_comm := fun _ _ _ => by simp
      e_e_e := fun _ _ _ => by simp
      g_g_e := fun _ _ _ => by simp
      e_g_g := fun _ _ _ => by simp
      skein := fun i => by
        change T c 1 i - ⅟(1 : R) • (T c 1 i - c • 1) = _
        rw [invOf_one, one_smul, hc]
        module
      g_mul_e := fun _ => by simp
      e_mul_g := fun _ => by simp
      e_g_e := fun _ _ _ => by simp }
  exact ⟨_root_.BWMAlgebra.lift h, lift_g h, lift_e h⟩

/-- For `z = 0` there is a map to the group algebra of the symmetric group that takes the crossings
to the transpositions of neighbours and the cups over caps to `0`. -/
theorem exists_toGroupAlgebra (n : ℕ) :
    ∃ φ : BWMAlgebra R lam δ 0 n →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)),
      (∀ i, φ (g lam δ 0 i : BWMAlgebra R lam δ 0 n) =
        MonoidAlgebra.of R _ (Braid.BraidGroup.adjSwap n i)) ∧
      ∀ i, φ (e lam δ 0 i) = 0 := by
  obtain ⟨φ, hg, he⟩ := exists_toHecke lam δ (0 : R) neg_zero.symm n
  exact ⟨(heckeToGroupAlgebra R n).comp φ,
    fun i => by rw [AlgHom.comp_apply, hg, heckeToGroupAlgebra, lift_T],
    fun i => by rw [AlgHom.comp_apply, he, map_zero]⟩

end Published3.BWMAlgebra
