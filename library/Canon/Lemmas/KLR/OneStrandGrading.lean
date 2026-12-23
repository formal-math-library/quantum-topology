import Canon.Lemmas.KLR.Examples

/-!
# The dot of the algebra of one strand

In the Khovanov–Lauda–Rouquier algebra `R(i)` of one strand, over a nonzero ring, the dot is a
nonzero element of degree `i · i`.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

/-- The algebra `R(i)` over a nonzero ring has a nonzero element of degree `i · i`, the dot. -/
theorem exists_mem_grading_singleton_ne_zero [Nontrivial k] (c : I → I → ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (i : I) :
    ∃ y : KLRAlgebra Q ({i} : Multiset I), y ∈ grading c Q ({i} : Multiset I) (c i i) ∧ y ≠ 0 := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  have a : Fin (Multiset.card ({i} : Multiset I)) := ⟨0, by simp⟩
  have hs : s a = i := Multiset.mem_singleton.1 (Seq.mem s a)
  refine ⟨dot Q a s, ?_, fun h0 => ?_⟩
  · have h := dot_mem_grading c Q ({i} : Multiset I) a s
    rwa [hs] at h
  · have h1 : Polynomial.aeval (dot Q a s) (Polynomial.X : Polynomial k) =
        Polynomial.aeval (dot Q a s) (0 : Polynomial k) := by
      rw [Polynomial.aeval_X, map_zero, h0]
    exact Polynomial.X_ne_zero ((aeval_dot_bijective Q i a s).1 h1)

end KLRAlgebra
