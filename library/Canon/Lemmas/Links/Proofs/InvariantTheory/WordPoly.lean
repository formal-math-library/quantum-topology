import Canon.Lemmas.InvariantTheory.TraceKernel
import Canon.Lemmas.Links.Proofs.InvariantTheory.PermTrace

/-!
# Trace monomials in indeterminates for words

The monomial `InvariantTheory.wordPoly` of a permutation `σ` with labelled points has one
indeterminate for each word, and is the product over the cycles of `σ` of the indeterminates of the
words read along the cycles. The trace monomial `TraceAlgebra.permPhi` has one indeterminate for
each cyclic word. The first is the second with every cyclic word cut open at some letter.

## Main results

* `Published.Links.WordPoly.aeval_wordPoly`: closing up the words of the first monomial gives the
  second.
* `Published.Links.WordPoly.exists_wordPoly_eq_rename`: cutting open the cyclic words of the second
  monomial gives the first.
-/

noncomputable section

namespace Published.Links.WordPoly

open Equiv Function InvariantTheory TraceAlgebra PermTrace

variable {K : Type*} [Field K] {I ι : Type*} [Fintype ι] {m : ℕ} (e : ι ≃ Fin m)

/-- **The words of the monomial, closed up.**  The monomial `InvariantTheory.wordPoly` of a
permutation with words as labels becomes `TraceAlgebra.permPhi` at the same permutation and labels,
for every numbering of the points, when the indeterminate of each word is replaced by the trace of
this word. -/
theorem aeval_wordPoly (σ : Perm ι) (s : ι → FreeMonoid I) :
    MvPolynomial.aeval (fun w : FreeMonoid I => tr w.toList) (wordPoly K σ s) =
      permPhi (e.permCongr σ) fun i =>
        FreeMonoid.lift (FreeAlgebra.ι (TraceAlgebra K I)) (s (e.symm i)) := by
  have h (w : FreeMonoid I) : tr w.toList =
      TraceAlgebra.trace K I (FreeMonoid.lift (FreeAlgebra.ι (TraceAlgebra K I)) w) := by
    rw [FreeMonoid.lift_apply, trace_prod_ι]
  rw [permPhi_eq_permTrace, permTrace_relabel, funext h,
    InvariantTheory.aeval_wordPoly _ (fun a b => by simp only [map_mul, trace_mul_comm])]
  refine (permTrace_comp_hom _ _ trace_mul_comm σ s).trans (congrArg _ (funext fun i => ?_))
  simp

/-- The word of the points of a cycle, read from a chosen point of the cycle. -/
def wordOfCycle (σ : Perm ι) (q : Cycles σ) : List ι :=
  (List.range (minimalPeriod σ q.out)).map fun j => σ^[j] q.out

/-- Different cycles have different cyclic words. -/
theorem injective_wordOfCycle (σ : Perm ι) :
    Injective fun q : Cycles σ => (wordOfCycle σ q : Cycle ι) := by
  intro q q' h
  have hmem : q.out ∈ wordOfCycle σ q :=
    List.mem_map.2 ⟨0, List.mem_range.2 (minimalPeriod_perm_pos σ _), rfl⟩
  obtain ⟨j, -, hj⟩ := List.mem_map.1 ((Cycle.coe_eq_coe.1 h).mem_iff.1 hmem)
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  exact (Quotient.sound ((sameCycle_iff_exists_iterate σ _ _).2 ⟨j, hj⟩)).symm

/-- **The cyclic words of the trace monomial, cut open.**  For every permutation `σ` one can cut
open the cyclic words in its points such that `InvariantTheory.wordPoly`, for labels in any monoid,
is `TraceAlgebra.permPhi` at the points themselves, with the indeterminate of each cyclic word
replaced by the indeterminate of the product of the labels along the open word. -/
theorem exists_wordPoly_eq_rename (σ : Perm ι) : ∃ cut : Cycle ι → List ι,
    (∀ c, (cut c : Cycle ι) = c) ∧ ∀ {W : Type*} [Monoid W] (s : ι → W),
      wordPoly K σ s = MvPolynomial.rename (fun c => ((cut c).map s).prod)
        (permPhi (e.permCongr σ) fun i => FreeAlgebra.ι (TraceAlgebra K ι) (e.symm i)) := by
  obtain ⟨r, hr⟩ : ∃ r : Cycle ι → List ι, ∀ c, (r c : Cycle ι) = c :=
    (Quot.mk_surjective : Surjective fun l : List ι => (l : Cycle ι)).hasRightInverse
  refine ⟨extend (fun q => (wordOfCycle σ q : Cycle ι)) (wordOfCycle σ) r, fun c => ?_,
    fun {W} _ s => ?_⟩
  · by_cases hc : ∃ q, (wordOfCycle σ q : Cycle ι) = c
    · obtain ⟨q, rfl⟩ := hc
      exact congrArg _ ((injective_wordOfCycle σ).extend_apply _ _ q)
    · rw [extend_apply' _ _ _ hc, hr]
  · rw [permPhi_eq_permTrace, permTrace_relabel, permTrace, map_prod, wordPoly]
    refine Finset.prod_congr rfl fun q _ => ?_
    have h : cycleTrace (TraceAlgebra.trace K ι) σ
        ((fun i => FreeAlgebra.ι _ (e.symm i)) ∘ e) q.out = tr (wordOfCycle σ q) := by
      rw [← trace_prod_ι, cycleTrace, orbitProd, wordOfCycle, List.map_map]
      simp [comp_def]
    conv_rhs => rw [← Quotient.out_eq q]
    refine Eq.trans ?_ (congrArg _ h.symm)
    rw [tr, MvPolynomial.rename_X]
    congr 1
    refine Eq.trans ?_ (congrArg (fun l : List ι => (l.map s).prod)
      ((injective_wordOfCycle σ).extend_apply _ _ q)).symm
    rw [wordOfCycle, List.map_map]
    rfl

end Published.Links.WordPoly
