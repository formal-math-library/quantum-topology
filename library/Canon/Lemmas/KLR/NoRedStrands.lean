/-
Stendhal diagrams without red strands are the diagrams of the Khovanov–Lauda–Rouquier algebra.
-/
import Canon.Lemmas.KLR.TensorProductGrading

/-!
# Stendhal diagrams without red strands

Without red strands the algebra of Stendhal diagrams is the Khovanov–Lauda–Rouquier algebra of the
labels of the black strands, as a graded algebra.

## Main results

* `KLR.StendhalAlgebra.exists_algEquiv_klrAlgebra`
-/

universe u v

namespace KLR.StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] {c : I → I → ℤ} {d : I → ℤ}

/-- **Without red strands** the algebra of Stendhal diagrams is the Khovanov–Lauda–Rouquier algebra:
an isomorphism takes the diagrams without crossings, the dots and the crossings to the generators of
the same names, and it keeps the degrees. -/
theorem exists_algEquiv_klrAlgebra (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 0 → I → ℕ)
    (ν : Multiset I) (hd : ∀ i, c i i = 2 * d i) :
    ∃ e : StendhalAlgebra Q lam ν ≃ₐ[k] KLRAlgebra Q ν,
      (∀ s, e (idem Q lam s) = KLRAlgebra.idem Q s.seq) ∧
      (∀ a s, e (dot Q lam a s) = KLRAlgebra.dot Q a s.seq) ∧
      (∀ a s (h : s.Adjacent a), e (cross Q lam a s h) = KLRAlgebra.cross Q a s.seq) ∧
      ∀ n x, e x ∈ KLRAlgebra.grading c Q ν n ↔ x ∈ grading c d Q lam ν n := by
  have h1 (n : ℤ) : grading c d Q lam ν n ≤
      (KLRAlgebra.grading c Q ν n).comap (equivKLR Q lam).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl, rfl⟩
    refine Submodule.mem_comap.2 ?_
    rw [AlgEquiv.toLinearMap_apply, map_list_prod, List.map_map]
    refine SetLike.list_prod_map_mem_graded _ _ _ ?_
    rintro (s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | x | x) -
    · have h := KLRAlgebra.idem_mem_grading c Q ν s.seq
      rwa [← toKLR_idem Q lam s] at h
    · have h := KLRAlgebra.dot_mem_grading c Q ν a s.seq
      rwa [← toKLR_dot Q lam a s, hd] at h
    · have h' := KLRAlgebra.cross_mem_grading c Q ν a s.seq
      rwa [← toKLR_cross Q lam a s h] at h'
    · exact x.1.1.elim0
    · exact x.1.1.elim0
  have h2 (n : ℤ) : KLRAlgebra.grading c Q ν n ≤
      (grading c d Q lam ν n).comap (equivKLR Q lam).symm.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl, rfl⟩
    refine Submodule.mem_comap.2 ?_
    rw [AlgEquiv.toLinearMap_apply, map_list_prod, List.map_map]
    refine SetLike.list_prod_map_mem_graded _ _ _ ?_
    rintro (i | ⟨a, i⟩ | ⟨a, i⟩) -
    · have h : idem Q lam (.ofSeq i) ∈ grading c d Q lam ν 0 :=
        gen_mem_grading Q lam c d (Sum.inl (.ofSeq i))
      rwa [← ofKLR_idem] at h
    · have h : dot Q lam a (.ofSeq i) ∈ grading c d Q lam ν (2 * d (i.1 a)) :=
        gen_mem_grading Q lam c d (Sum.inr (Sum.inl (a, .ofSeq i)))
      rwa [← ofKLR_dot, ← hd] at h
    · have h : cross Q lam a (.ofSeq i) (StendhalTriple.adjacent_of_no_red _ a) ∈
          grading c d Q lam ν (-c (i.1 (KLRAlgebra.lo a)) (i.1 (KLRAlgebra.hi a))) :=
        gen_mem_grading Q lam c d (Sum.inr (Sum.inr (Sum.inl ⟨(a, .ofSeq i), _⟩)))
      rwa [← ofKLR_cross] at h
  exact ⟨equivKLR Q lam, toKLR_idem Q lam, toKLR_dot Q lam, toKLR_cross Q lam, fun n x =>
    ⟨fun h => by simpa using h2 n h, fun h => h1 n h⟩⟩

end KLR.StendhalAlgebra
