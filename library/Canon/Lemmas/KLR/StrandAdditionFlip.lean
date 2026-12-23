import Canon.Lemmas.KLR.StrandAddition
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The reflection of Stendhal diagrams and the added black strand

Drawing one more black strand at the far right of a diagram commutes with the reflection of
diagrams about a horizontal axis: `flip (ν_j x) = ν_j (flip x)`. So `ν_j` gives the same
functors on left modules and, through the reflection, on right modules.
-/

universe u v

namespace KLR

open KLRAlgebra (Seq lo hi posLeft crossLeft)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) (j : I)

/-- Reflection about a horizontal axis fixes the unit of `T^λ`. -/
theorem flip_one : flip Q lam (1 : TensorProductAlgebra Q lam ν) = 1 := by
  rw [flip_apply, map_one, MulOpposite.unop_one]

/-- Reflection about a horizontal axis fixes `ν_j 1`, the sum of the idempotents `e(ij, κ)`. -/
theorem flip_addStrand_one :
    flip Q lam (addStrand Q lam ν j 1) = addStrand Q lam ν j 1 := by
  rw [addStrand_one, map_sum]
  exact Finset.sum_congr rfl fun s _ => flip_idem Q lam _

/-- Drawing a black strand at the far right commutes with reflection about a horizontal
axis. -/
theorem flip_addStrand (x : TensorProductAlgebra Q lam ν) :
    flip Q lam (addStrand Q lam ν j x) = addStrand Q lam ν j (flip Q lam x) := by
  obtain ⟨y, rfl⟩ := mk_surjective Q lam x
  obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q lam y
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      flip_addStrand_one, map_smul, flip_one, map_smul]
  | grade1 g =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show flip Q lam (addStrand Q lam ν j (idem Q lam s)) =
        addStrand Q lam ν j (flip Q lam (idem Q lam s))
      rw [addStrand_idem, flip_idem, flip_idem, addStrand_idem]
    · show flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.dot Q lam a s))) =
        addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.dot Q lam a s)))
      rw [addStrand_mk_dot, flip_mk, flip_mk, StendhalAlgebra.flip_dot,
        StendhalAlgebra.flip_dot, addStrand_mk_dot]
    · show flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.cross Q lam a s h))) =
        addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.cross Q lam a s h)))
      rw [addStrand_mk_cross, flip_mk, flip_mk, StendhalAlgebra.flip_cross,
        StendhalAlgebra.flip_cross, addStrand_mk_cross]
      have e : (s.addStrand j).swap (crossLeft ν {j} a) = (s.swap a).addStrand j :=
        StendhalTriple.ext (StendhalTriple.addStrand_seq_swap j s a).symm rfl
      exact congrArg (mk Q lam) (StendhalAlgebra.cross_cast Q lam e (h.addStrand j))
    · show flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.up Q lam h))) =
        addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.up Q lam h)))
      rw [addStrand_mk_up, flip_mk, flip_mk, StendhalAlgebra.flip_up, StendhalAlgebra.flip_up,
        addStrand_mk_down]
    · show flip Q lam (addStrand Q lam ν j (mk Q lam (StendhalAlgebra.down Q lam h))) =
        addStrand Q lam ν j (flip Q lam (mk Q lam (StendhalAlgebra.down Q lam h)))
      rw [addStrand_mk_down, flip_mk, flip_mk, StendhalAlgebra.flip_down,
        StendhalAlgebra.flip_down, addStrand_mk_up]
  | mul p q hp hq => rw [map_mul, map_mul, map_mul, flip_mul, hp, hq, ← map_mul, ← flip_mul]
  | add p q hp hq => simp only [map_add, hp, hq]

end TensorProductAlgebra

end KLR
