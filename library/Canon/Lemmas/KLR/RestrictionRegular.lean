import Canon.Lemmas.KLR.RestrictionSequence
import Canon.Lemmas.KLR.RestrictionOuter
import Canon.Lemmas.GradedModule.OuterProjective
import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Lemmas.GradedModule.RegularSummands
import Canon.Lemmas.KTheory.AmbientKrullSchmidt
import Canon.Lemmas.KTheory.Induction

/-!
# The restriction of the regular module of `R(ν' + ν'')`

For a symmetric matrix `Q` with nonzero entries off the diagonal over a field `k`, the dots having
positive degree, as for the matrix of a graph, the restriction to `R(ν') ⊗ R(ν'')` of the module
`R(ν' + ν'') 1_u` of a sequence `u` is a finite direct sum of outer tensor products of modules
of sequences (Khovanov–Lauda, Proposition 2.19), hence finitely generated projective
(`KLRAlgebra.isFGProjective_parabolicRes_cutModule_idem`). The regular module is a retract of
the direct sum of the modules of the sequences, the idempotents `1_u` having sum `1`, so its
restriction is finitely generated projective as well
(`KLRAlgebra.isFGProjective_parabolicRes_regular`).
-/

universe u v

open CategoryTheory CategoryTheory.Limits

namespace KLRAlgebra

open GradedModuleCatB IdemModule

variable {I : Type u} {k : Type v} [Field k]

section Symmetric

variable (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
include hpos hQ

/-- The restriction of the module `R(ν' + ν'') 1_u` of a sequence `u` to `R(ν') ⊗ R(ν'')` is
finitely generated projective. -/
theorem isFGProjective_parabolicRes_cutModule_idem {ν' ν'' : Multiset I}
    (u : Seq (ν' + ν'')) :
    isFGProjective (Submodule.tensorGrading (grading c Q ν')
        (grading c Q ν''))
      ((parabolicRes c Q ν' ν'').obj
        (cutModule c Q (idem _ u)
          (idem_mem_grading _ _ _ u) 0)) := by
  obtain ⟨n, s, u', u'', -, -, -, -, hdec⟩ :=
    exists_isRestrictionDecomposition_idem_of_symm c Q hpos hQ u
  obtain ⟨e⟩ := (isRestrictionDecomposition_iff_nonempty_iso _ _ _ _ _).1 hdec
  refine isFGProjective_of_iso e.symm (isFGProjective_biproduct _ fun a =>
    isFGProjective_outer ?_ ?_)
  · exact ⟨IdemModule.finite (single_mul_single (idem_mul_idem _ (u' a))),
      IdemModule.projective (single_mul_single (idem_mul_idem _ (u' a)))⟩
  · exact ⟨IdemModule.finite (single_mul_single (idem_mul_idem _ (u'' a))),
      IdemModule.projective (single_mul_single (idem_mul_idem _ (u'' a)))⟩

/-- The restriction of the regular module of `R(ν' + ν'')` to `R(ν') ⊗ R(ν'')` is finitely
generated projective. -/
theorem isFGProjective_parabolicRes_regular_of_symm (ν' ν'' : Multiset I) :
    isFGProjective (Submodule.tensorGrading (grading c Q ν')
        (grading c Q ν''))
      ((parabolicRes c Q ν' ν'').obj
        (regular (grading c Q (ν' + ν'')))) := by
  classical
  let f : Fin (Fintype.card (Seq (ν' + ν''))) ≃ Seq (ν' + ν'') := (Fintype.equivFin _).symm
  obtain ⟨p, i, h⟩ := exists_retract_regular_gradedModule
    (𝒜 := grading c Q (ν' + ν''))
    (fun a => idem Q (f a))
    (fun a => IsHomog.single (idem_mem_grading _ _ _ (f a)) 0) (fun a => idem_mul_idem _ (f a))
    (by rw [f.sum_comp fun s => idem Q s]; exact sum_idem _)
  have : (parabolicRes c Q ν' ν'').Additive := by
    unfold parabolicRes
    exact restrict_additive _ _
  refine isFGProjective_of_retract
    (biproduct.lift fun a => (parabolicRes c Q ν' ν'').map (p a))
    (biproduct.desc fun a => (parabolicRes c Q ν' ν'').map (i a))
    ?_ (isFGProjective_biproduct _ fun a =>
      isFGProjective_parabolicRes_cutModule_idem c Q hpos hQ (f a))
  rw [biproduct.lift_desc, ← CategoryTheory.Functor.map_id, ← h, Functor.map_sum]
  exact Finset.sum_congr rfl fun a _ => (Functor.map_comp _ _ _).symm

end Symmetric

/-- The restriction of the regular module of `R(ν' + ν'')` to `R(ν') ⊗ R(ν'')` is finitely
generated projective, for the algebras of a graph. -/
theorem isFGProjective_parabolicRes_regular (G : SimpleGraph I) (ν' ν'' : Multiset I) :
    isFGProjective (Submodule.tensorGrading (grading (graphForm G) (graphDatum (k := k) G) ν')
        (grading (graphForm G) (graphDatum (k := k) G) ν''))
      ((parabolicRes (graphForm G) (graphDatum (k := k) G) ν' ν'').obj
        (regular (grading (graphForm G) (graphDatum (k := k) G) (ν' + ν'')))) :=
  isFGProjective_parabolicRes_regular_of_symm _ _ (graphForm_self_pos G)
    (graphDatum_ne_zero_and_symm G) ν' ν''

end KLRAlgebra
