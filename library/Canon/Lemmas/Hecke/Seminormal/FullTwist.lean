/-
The full twist in the seminormal representation of the Hecke algebra.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.ShuffleFullTwist
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Hecke.Seminormal.Matrix
import Canon.Lemmas.Hecke.SkeinDescent

/-!
# The full twist on the seminormal matrices

For the relation `(T - t) (T + 1) = 0` the Young–Jucys–Murphy element of the strand `j` is
`t ^ j (1 + (t - 1) L_j)`, diagonal in the seminormal representation with the entries
`t ^ (j + c_j)`, `c_j` the content of the cell of the entry `j`.  So the full twist on the first
`k + 1` strands is diagonal with the entries `t ^ ∑ (j + c_j)`.

* `HeckeAlgebraB.ContentRep.braidHom_jucysMurphy`: the multiplicative Jucys–Murphy elements.
* `HeckeAlgebraB.ContentRep.seminormalRep_braidHom_halfTwist_sq`: the full twist.
-/

namespace HeckeAlgebraB

namespace ContentRep

open Braid YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ} {N : ℕ}

/-- The image of a generator of the braid group. -/
theorem braidHom_σNat {j : ℕ} (h : j < N - 1) :
    braidHom ((t : R) - 1) (t : R) N (BraidGroup.σNat N j) = genN ((t : R) - 1) t N j := by
  rw [BraidGroup.σNat_of_lt h, braidHom_σ, genN_of_lt _ _ h]

/-- The image of the Young–Jucys–Murphy element of the strand `j` is `t ^ j (1 + (t - 1) L_j)`. -/
theorem braidHom_jucysMurphy (t : Rˣ) {j : ℕ} (hj : j < N) :
    braidHom ((t : R) - 1) (t : R) N (Garside.jucysMurphy (BraidGroup.σNat N) 0 j) =
      (t : R) ^ j • (1 + ((t : R) - 1) • jm t N j) := by
  induction j with
  | zero => simp [Garside.jucysMurphy, Garside.ascRun, Garside.descRun]
  | succ j ih =>
    have h : j < N - 1 := by omega
    have hrec : Garside.jucysMurphy (BraidGroup.σNat N) 0 (j + 1) = BraidGroup.σNat N j *
        Garside.jucysMurphy (BraidGroup.σNat N) 0 j * BraidGroup.σNat N j := by
      rw [Garside.jucysMurphy, Garside.jucysMurphy, Garside.descRun_succ, Garside.ascRun_succ,
        Nat.zero_add]
      simp only [mul_assoc]
    have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := by simp
    rw [hrec, map_mul, map_mul, braidHom_σNat h, ih (by omega), jm_succ, genN_of_lt _ _ h]
    generalize jm t N j = L
    generalize hT : T ((t : R) - 1) (t : R) (n := N) ⟨j, h⟩ = X
    have hX : X * X = ((t : R) - 1) • X + (t : R) • (1 : HeckeAlgebraB R ((t : R) - 1) t N) := by
      rw [← hT, T_mul_self, Algebra.algebraMap_eq_smul_one]
    have e1 : (X * (t : R) ^ j • (1 + ((t : R) - 1) • L)) * X =
        (t : R) ^ j • (X * X) + ((t : R) ^ j * ((t : R) - 1)) • (X * L * X) := by
      simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, smul_add, smul_smul,
        mul_assoc]
    rw [e1, hX]
    simp only [smul_add, smul_smul, pow_succ]
    have e2 : (t : R) ^ j * (t : R) * (((t : R) - 1) * ((t⁻¹ : Rˣ) : R)) =
        (t : R) ^ j * ((t : R) - 1) := by
      linear_combination ((t : R) ^ j * ((t : R) - 1)) * ht
    rw [e2]
    abel

/-- The seminormal matrix of a Young–Jucys–Murphy element. -/
theorem seminormalRep_braidHom_jucysMurphy (ht : Admissible t) (j : Fin N) :
    seminormalRep ht N
        (braidHom ((t : R) - 1) (t : R) N (Garside.jucysMurphy (BraidGroup.σNat N) 0 j.val)) =
      Matrix.diagonal fun U : Std N => zp t (j.val + U.content j) := by
  rw [braidHom_jucysMurphy t j.isLt, map_smul, map_add, map_one, map_smul, seminormalRep_jm ht j,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add, ← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun U => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [zp_add, zp_natCast, sub_one_mul_qnum]
  ring

/-- **The full twist on the seminormal matrices**: on the first `k + 1` strands it multiplies
the tableau `U` by `t ^ ∑_{j ≤ k} (j + c_j)`, `c_j` the content of the cell of the entry `j`. -/
theorem seminormalRep_braidHom_halfTwist_sq (ht : Admissible t) {k : ℕ} (hk : k < N) :
    seminormalRep ht N
        (braidHom ((t : R) - 1) (t : R) N (Garside.halfTwist (BraidGroup.σNat N) k ^ 2)) =
      Matrix.diagonal fun U : Std N =>
        zp t (∑ j : Fin (k + 1), ((j.val : ℤ) + U.content (Fin.castLE hk j))) := by
  induction k with
  | zero =>
    rw [Garside.halfTwist_zero, one_pow, map_one, map_one, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun U => ?_)
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [U.content_zero, zp_zero]
  | succ k ih =>
    have h := (artinFamily_σNat N).halfTwist_succ_sq (k := k) (by omega)
    rw [h, map_mul, map_mul, ih (by omega),
      seminormalRep_braidHom_jucysMurphy ht ⟨k + 1, hk⟩, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun U => ?_)
    rw [← zp_add]
    congr 1
    rw [Fin.sum_univ_castSucc (n := k + 1)]
    rfl

end ContentRep

end HeckeAlgebraB
