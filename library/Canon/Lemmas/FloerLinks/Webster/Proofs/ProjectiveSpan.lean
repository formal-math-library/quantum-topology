/-
The projective modules of the triples span the Grothendieck group of a block up to denominators.
-/
import Canon.FoamCategories.Webster.Braiding
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassSpan

/-!
# Projective modules of the triples span up to denominators

Up to a nonzero Laurent polynomial every class of the Grothendieck group of a block of the tensor
product algebra is a combination of the classes of the triples. In units of `1 / D` the algebra is
that of the datum with scaled symmetrizers, so the same holds there.

## Main results

* `FloerLinks.Webster.exists_smul_eq_sum_projClass`: the spanning in any block.
* `FloerLinks.Webster.isParameterPolynomials_scaledDatum`: the parameters suit the scaled datum.
* `FloerLinks.Webster.hasProjectiveSpan`: the spanning in units of `1 / D`.
-/

noncomputable section

universe u v

open scoped LaurentPolynomial DirectSum

namespace FloerLinks.Webster

open KLR KLR.CupCap KLR.TensorProductAlgebra QuantumGroup FoamCat.Webster

variable {I : Type u} {k : Type v} [Field k] {l : ℕ}

/-- Up to a nonzero factor every class of a block is a combination of the classes of the
triples. -/
theorem exists_smul_eq_sum_projClass (C : CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)
    [hQ : Fact (IsParameterPolynomials C Q)] (ls : Fin l → I → ℕ) (ν : Multiset I)
    (x : KTheory.GradedK0
      (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q ls ν)) :
    ∃ d : ℤ[T;T⁻¹], d ≠ 0 ∧ ∃ a : StendhalTriple ls ν → ℤ[T;T⁻¹],
      d • x = ∑ t, a t • K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls t := by
  classical
  obtain ⟨d, hd, h⟩ := exists_isUnit_smul_mem_span_projClass (C := C) (Q := Q) (ls := ls) x
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  exact ⟨d, fun h0 => not_isUnit_zero (M₀ := LaurentSeries ℤ)
    (by rwa [h0, map_zero, map_zero] at hd), a, ha.symm⟩

variable {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D]

/-- The parameters of a datum suit the datum with scaled symmetrizers. -/
theorem isParameterPolynomials_scaledDatum (h : IsParameterPolynomials C Q) :
    IsParameterPolynomials (scaledDatum C D) Q where
  diag := h.diag
  isUnit_coeff := h.isUnit_coeff
  symm := h.symm
  isWeightedHomogeneous i j hij m hm := by
    have h1 := h.isWeightedHomogeneous i j hij hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul] at h1 ⊢
    simp only [scaledDatum, Nat.cast_mul]
    linear_combination (D : ℤ) * h1

variable [Fact (IsParameterPolynomials C Q)] {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The classes of the triples span the Grothendieck group of a block in units of `1 / D` up to
denominators. -/
theorem hasProjectiveSpan : HasProjectiveSpan (Q := Q) C D ls ν := by
  have : Fact (IsParameterPolynomials (scaledDatum C D) Q) :=
    ⟨isParameterPolynomials_scaledDatum Fact.out⟩
  have h := exists_smul_eq_sum_projClass (scaledDatum C D) Q ls ν
  have transport : ∀ (c : I → I → ℤ) (d : I → ℤ) [Fact (KLRAlgebra.IsHomogeneous c Q)]
      [Fact (∀ i, c i i = 2 * d i)],
      (scaledDatum C D).pairing = c → (fun i => ((scaledDatum C D).d i : ℤ)) = d →
        ∀ x : KTheory.GradedK0 (TensorProductAlgebra.grading c d Q ls ν),
          ∃ e : ℤ[T;T⁻¹], e ≠ 0 ∧ ∃ a : StendhalTriple ls ν → ℤ[T;T⁻¹],
            e • x = ∑ t, a t • K0.projClass c d Q ls t := by
    intro c d _ _ hc hd
    subst hc hd
    exact h
  exact transport _ _ (scaledDatum_pairing C D) (scaledDatum_d C D)

end FloerLinks.Webster

end
