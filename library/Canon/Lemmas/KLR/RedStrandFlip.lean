import Canon.Lemmas.KLR.RedStrandAddition
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# Adding a red strand commutes with the reflection of diagrams

The reflection of Stendhal diagrams about a horizontal axis is an antiinvolution `flip` of
`T̃^λ`. A diagram with one more red strand on its right is reflected to the reflected diagram
with one more red strand on its right: `flip (addRed x) = addRed (flip x)`.
-/

universe u v

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I}

/-- The reflection fixes the image of the unit when a red strand is added. -/
theorem flip_lastRedIdem : flip Q lam (lastRedIdem Q lam (ν := ν)) = lastRedIdem Q lam := by
  rw [lastRedIdem, map_sum]
  exact Finset.sum_congr rfl fun s _ => flip_idem Q lam _

/-- Adding a red strand on the right commutes with the reflection of diagrams about a
horizontal axis. -/
theorem flip_addRed (x : StendhalAlgebra Q (Fin.init lam) ν) :
    flip Q lam (addRed Q lam x) = addRed Q lam (flip Q (Fin.init lam) x) := by
  obtain ⟨p, rfl⟩ := mk_surjective Q (Fin.init lam) x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, flip_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      addRed_one, flip_lastRedIdem]
  | grade1 g =>
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact (congrArg (flip Q lam) (addRed_idem Q lam s)).trans ((flip_idem Q lam _).trans
        ((addRed_idem Q lam s).symm.trans
          (congrArg (addRed Q lam) (flip_idem Q (Fin.init lam) s).symm)))
    · exact (congrArg (flip Q lam) (addRed_dot Q lam a s)).trans ((flip_dot Q lam a _).trans
        ((addRed_dot Q lam a s).symm.trans
          (congrArg (addRed Q lam) (flip_dot Q (Fin.init lam) a s).symm)))
    · exact (congrArg (flip Q lam) (addRed_cross Q lam a s h)).trans
        ((flip_cross Q lam a _ _).trans ((addRed_cross Q lam a (s.swap a) h).symm.trans
          (congrArg (addRed Q lam) (flip_cross Q (Fin.init lam) a s h).symm)))
    · exact (congrArg (flip Q lam) (addRed_up Q lam h)).trans ((flip_up Q lam _).trans
        ((addRed_down Q lam h).symm.trans
          (congrArg (addRed Q lam) (flip_up Q (Fin.init lam) h).symm)))
    · exact (congrArg (flip Q lam) (addRed_down Q lam h)).trans ((flip_down Q lam _).trans
        ((addRed_up Q lam h).symm.trans
          (congrArg (addRed Q lam) (flip_down Q (Fin.init lam) h).symm)))
  | mul p q hp hq =>
    rw [map_mul, map_mul, flip_mul, flip_mul, map_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]

end StendhalAlgebra

end KLR
