import Canon.KLR.ViolatedDiagram
import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Lemmas on violated Stendhal diagrams

* In the algebra `T̃^λ` a generating diagram absorbs the straight diagrams of the triples along
  its top and along its bottom (`StendhalAlgebra.idem_genTop_mul_mk_mul_idem_genBottom`).
* The product of the pieces of a violated diagram lies in every two-sided ideal of `T̃^λ` that
  contains the straight diagrams of the violated triples
  (`StendhalAlgebra.prod_mem_of_isViolated`), and so it vanishes in `T^λ`
  (`TensorProductAlgebra.mk_prod_eq_zero_of_isViolated`).
-/

universe u v

namespace KLR

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

namespace StendhalAlgebra

/-- In the algebra `T̃^λ` a generating diagram is a diagram from the triple along its bottom to
the triple along its top: it absorbs the straight diagram of its top on the left and the one of
its bottom on the right. -/
theorem idem_genTop_mul_mk_mul_idem_genBottom (g : Gen lam ν) :
    idem Q lam (genTop g) * mk Q lam (FreeAlgebra.ι k g) * idem Q lam (genBottom g) =
      mk Q lam (FreeAlgebra.ι k g) := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact (congrArg (· * _) (idem_mul_idem Q lam s)).trans (idem_mul_idem Q lam s)
  · exact idem_mul_dot_mul_idem Q lam a s
  · exact idem_mul_cross_mul_idem Q lam a s h
  · exact idem_mul_up_mul_idem Q lam h
  · exact idem_mul_down_mul_idem Q lam h

variable {Q lam}

/-- A generating diagram whose bottom or top is a violated triple lies in every two-sided ideal
that contains the straight diagrams of the violated triples. -/
theorem mk_ι_mem_of_isViolated (J : TwoSidedIdeal (StendhalAlgebra Q lam ν))
    (hJ : ∀ s : StendhalTriple lam ν, s.IsViolated → idem Q lam s ∈ J) (g : Gen lam ν)
    (h : (genBottom g).IsViolated ∨ (genTop g).IsViolated) :
    mk Q lam (FreeAlgebra.ι k g) ∈ J := by
  rw [← idem_genTop_mul_mk_mul_idem_genBottom Q lam g]
  rcases h with h | h
  · exact J.mul_mem_left _ _ (hJ _ h)
  · exact J.mul_mem_right _ _ (J.mul_mem_right _ _ (hJ _ h))

/-- The product of the pieces of a violated Stendhal diagram lies in every two-sided ideal of
`T̃^λ` that contains the straight diagrams of the violated triples. -/
theorem prod_mem_of_isViolated (J : TwoSidedIdeal (StendhalAlgebra Q lam ν))
    (hJ : ∀ s : StendhalTriple lam ν, s.IsViolated → idem Q lam s ∈ J) {D : List (Gen lam ν)}
    (hD : IsViolated D) : (D.map fun g => mk Q lam (FreeAlgebra.ι k g)).prod ∈ J := by
  obtain ⟨g, hg, h⟩ := hD
  obtain ⟨D₁, D₂, rfl⟩ := List.append_of_mem hg
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  exact J.mul_mem_left _ _ (J.mul_mem_right _ _ (mk_ι_mem_of_isViolated J hJ g h))

end StendhalAlgebra

namespace TensorProductAlgebra

/-- The product of the pieces of a violated Stendhal diagram vanishes in `T^λ`. -/
theorem mk_prod_eq_zero_of_isViolated {D : List (StendhalAlgebra.Gen lam ν)}
    (hD : StendhalAlgebra.IsViolated D) :
    mk Q lam ((D.map fun g => StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)).prod) = 0 :=
  (TwoSidedIdeal.mem_ker (mk Q lam)).1 (StendhalAlgebra.prod_mem_of_isViolated _
    (fun _ hs => (TwoSidedIdeal.mem_ker (mk Q lam)).2 (idem_eq_zero_of_isViolated Q lam hs)) hD)

end TensorProductAlgebra

end KLR
