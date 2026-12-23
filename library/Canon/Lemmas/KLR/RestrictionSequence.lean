import Canon.Lemmas.KLR.GraphBasisGraded
import Canon.Lemmas.KLR.RestrictionMarking
import Canon.Lemmas.KLR.RestrictionIndependence
import Canon.Lemmas.KLR.RestrictionSpanning
import Canon.Lemmas.KLR.RestrictionFamily

/-!
# Restriction of the module of a sequence

For a symmetric matrix `Q` with nonzero entries off the diagonal, as that of a simple graph, a
field `k` and a sequence `u` of content `ν' + ν''`, the restriction to
`R(ν') ⊗ R(ν'')` of the module `P_u = R(ν' + ν'') 1_u` is the direct sum of the outer tensor
products of the modules of the two subsequences of `u` cut out by a marking of its positions,
over the markings whose marked letters have content `ν'`; the summand of a marking is shifted
by the degree of the crossings that shuffle the marked letters to the front (Khovanov–Lauda I,
Proposition 2.19 for the module of a sequence). Inside `R(ν' + ν'')` this is the decomposition
`1_{ν',ν''} R(ν' + ν'') 1_u = ⨁_s ι(R(ν') 1_{u|s} ⊗ R(ν'') 1_{u|sᶜ}) τ_s 1_u`, read off the basis
of `R(ν' + ν'')` along the reduced words of the form block word, then shuffle.

## Main results

* `KLRAlgebra.isRestrictionDecomposition_idem_of_equiv`: the decomposition, indexed
  through an enumeration of the markings.
* `KLRAlgebra.exists_isRestrictionDecomposition_idem_of_symm`: the same in terms of subwords.
* `KLRAlgebra.exists_isRestrictionDecomposition_idem_graph`: for a graph, with Lusztig's exponent
  of a marking.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} {k : Type v} [Field k]

section Symmetric

variable (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
include c hpos hQ

/-- The products `x^e τ_v 1_j`, for a fixed sequence `j`, span the left ideal `R(ν) 1_j` of the
ring. -/
theorem mem_span_dotMonomial_mul_tauWord_mul_idem_of_mul_idem
    {ν : Multiset I} (j : Seq ν) {x : KLRAlgebra Q ν}
    (hx : x * idem Q j = x) :
    x ∈ Submodule.span k (Set.range fun p :
        Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) =>
      dotMonomial Q p.2 * tauWord Q (permWord p.1) *
        idem Q j) := by
  have h : x ∈ Submodule.span k (Set.range fun p :
      Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      dotMonomial Q p.2.1 * tauWord Q (permWord p.1) *
        idem Q p.2.2) := by
    rw [span_dotMonomial_mul_tauWord_mul_idem c Q hpos hQ wordPerm_permWord length_permWord]
    exact Submodule.mem_top
  rw [← hx]
  refine Submodule.span_induction (p := fun x _ => x * idem Q j ∈
    Submodule.span k (Set.range fun p :
      Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) =>
      dotMonomial Q p.2 * tauWord Q (permWord p.1) *
        idem Q j)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨⟨v, e, i⟩, rfl⟩
    by_cases hij : i = j
    · subst hij
      rw [mul_assoc, KLRAlgebra.idem_mul_idem]
      exact Submodule.subset_span ⟨(v, e), rfl⟩
    · rw [mul_assoc, idem_mul_idem_of_ne _ hij, mul_zero]
      exact zero_mem _
  · rw [zero_mul]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [add_mul]
    exact add_mem hx hy
  · intro a x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a hx

/-- The restriction of the module `R(ν' + ν'') 1_u` of a sequence is the direct
sum over any enumeration of the markings `s` of `u` for `(ν', ν'')` of the outer tensor products
`R(ν') 1_{u|s} {d_s} ⊠ R(ν'') 1_{u|sᶜ}`, where `d_s`, the degree of the shuffle of `s`, is minus
the sum of the `u_a · u_b` over the positions `a < b` with `a` marked `false` and `b` marked
`true`. -/
theorem isRestrictionDecomposition_idem_of_equiv
    {ν' ν'' : Multiset I} (u : Seq (ν' + ν'')) {n : ℕ}
    (e : Fin n ≃ {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t}) :
    IsRestrictionDecomposition c Q
      (cutModule c Q (idem _ u) (idem_mem_grading _ _ _ u) 0)
      (fun a => cutModule c Q
        (idem _ (u.markedLeft (e a).1 (e a).2)) (idem_mem_grading _ _ _ _)
        (-∑ x : Fin (Multiset.card (ν' + ν'')), ∑ y : Fin (Multiset.card (ν' + ν'')),
          if x < y ∧ (e a).1 x = false ∧ (e a).1 y = true then c (u x) (u y) else 0))
      (fun a => cutModule c Q
        (idem _ (u.markedRight (e a).1 (e a).2)) (idem_mem_grading _ _ _ _) 0) := by
  have hs : Function.Injective fun a => (e a).1 := fun a b hab => e.injective (Subtype.ext hab)
  have hred : ∀ {m : ℕ} (v : Equiv.Perm (Fin m)),
      Garside.Perm.invCount (wordPerm m (permWord v)) = (permWord v).length := fun v => by
    rw [wordPerm_permWord, length_permWord]
  have hli := linearIndependent_juxt_mul_tauWord_shuffleWord (k := k) Q hQ u
    (fun a => (e a).1) hs (fun a => (e a).2.markCount_eq)
    (fun a => u.markedLeft (e a).1 (e a).2) (fun a => u.markedRight (e a).1 (e a).2)
    (fun a => Seq.markedLeft_append_markedRight (e a).2)
    (fun v : Equiv.Perm (Fin (Multiset.card ν')) => permWord v)
    (fun v : Equiv.Perm (Fin (Multiset.card ν'')) => permWord v)
    (fun v => lt_of_mem_of_invCount_wordPerm_eq (hred v))
    (fun v => lt_of_mem_of_invCount_wordPerm_eq (hred v)) (fun v => hred v) (fun v => hred v)
    (fun v w h => by simpa only [wordPerm_permWord] using h)
    (fun v w h => by simpa only [wordPerm_permWord] using h)
  have key := isRestrictionDecomposition_of_family c Q
    (idem_mem_grading _ _ _ u) 0
    (e' := fun a => idem Q (u.markedLeft (e a).1 (e a).2))
    (fun a => idem_mem_grading _ _ _ _)
    (e'' := fun a => idem Q (u.markedRight (e a).1 (e a).2))
    (fun a => idem_mem_grading _ _ _ _)
    (fun a => tauWord Q (shuffleWord (e a).1) * idem Q u)
    (fun a => -∑ x : Fin (Multiset.card (ν' + ν'')), ∑ y : Fin (Multiset.card (ν' + ν'')),
      if x < y ∧ (e a).1 x = false ∧ (e a).1 y = true then c (u x) (u y) else 0)
    (fun a => by rw [mul_assoc, KLRAlgebra.idem_mul_idem])
    (fun a => tauWord_shuffleWord_mul_idem_mem_grading Q c u (e a).1)
    (ι := fun _ => Equiv.Perm (Fin (Multiset.card ν')) × (Fin (Multiset.card ν') →₀ ℕ))
    (κ := fun _ => Equiv.Perm (Fin (Multiset.card ν'')) × (Fin (Multiset.card ν'') →₀ ℕ))
    (fun a q => dotMonomial Q q.2 * tauWord Q (permWord q.1) *
      idem Q (u.markedLeft (e a).1 (e a).2))
    (fun a q => dotMonomial Q q.2 * tauWord Q (permWord q.1) *
      idem Q (u.markedRight (e a).1 (e a).2))
    (fun a q => by rw [mul_assoc, KLRAlgebra.idem_mul_idem])
    (fun a q => by rw [mul_assoc, KLRAlgebra.idem_mul_idem])
    (fun a x hx => mem_span_dotMonomial_mul_tauWord_mul_idem_of_mul_idem c Q hpos hQ _ hx)
    (fun a x hx => mem_span_dotMonomial_mul_tauWord_mul_idem_of_mul_idem c Q hpos hQ _ hx)
    hli
    (fun y hy hy' => by
      refine Submodule.span_mono ?_ (mem_span_juxt_mul_tauWord_shuffleWord c Q hpos hQ u hy hy')
      rintro _ ⟨s, h, v', e', v'', e'', rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, e a = ⟨s, h⟩ := ⟨e.symm ⟨s, h⟩, e.apply_symm_apply _⟩
      refine ⟨⟨a, (v', e'), (v'', e'')⟩, ?_⟩
      have h1 : (e a).1 = s := congrArg Subtype.val ha
      subst h1
      rfl)
  simpa only [zero_add] using key

/-- **Restriction of the module of a sequence** for a symmetric matrix `Q` with nonzero entries
off the diagonal (Khovanov–Lauda I, Proposition 2.19), in terms of subwords: the restriction of
`R(ν' + ν'') 1_u` is the sum over the markings `s` whose marked subword has content `ν'` of the
outer products of the modules of the two subwords, the first shifted by minus the sum of the
`u_a · u_b` over the positions `a < b` with `a` unmarked and `b` marked. -/
theorem exists_isRestrictionDecomposition_idem_of_symm {ν' ν'' : Multiset I}
    (u : Seq (ν' + ν'')) :
    ∃ (n : ℕ) (s : Fin n → Fin (Multiset.card (ν' + ν'')) → Bool) (u' : Fin n → Seq ν')
      (u'' : Fin n → Seq ν''),
      Function.Injective s ∧
      (∀ t, (∃ a, s a = t) ↔ ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν') ∧
      (∀ a, List.ofFn (u' a).1 = LusztigFree.subword u.1 (s a) true) ∧
      (∀ a, List.ofFn (u'' a).1 = LusztigFree.subword u.1 (s a) false) ∧
      IsRestrictionDecomposition c Q
        (cutModule c Q (idem _ u) (idem_mem_grading _ _ _ u) 0)
        (fun a => cutModule c Q (idem _ (u' a)) (idem_mem_grading _ _ _ (u' a))
          (-∑ x : Fin (Multiset.card (ν' + ν'')), ∑ y : Fin (Multiset.card (ν' + ν'')),
            if x < y ∧ s a x = false ∧ s a y = true then c (u x) (u y) else 0))
        (fun a => cutModule c Q (idem _ (u'' a)) (idem_mem_grading _ _ _ (u'' a)) 0) := by
  classical
  let _ : Fintype {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t} :=
    Fintype.ofFinite _
  exact exists_isRestrictionDecomposition_idem_of_marking c Q u
    (fun t => -∑ x : Fin (Multiset.card (ν' + ν'')), ∑ y : Fin (Multiset.card (ν' + ν'')),
      if x < y ∧ t x = false ∧ t y = true then c (u x) (u y) else 0)
    (Fintype.equivFin {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t}).symm
    (isRestrictionDecomposition_idem_of_equiv c Q hpos hQ u _)

end Symmetric

/-- **Restriction of the module of a sequence** (Khovanov–Lauda I, Proposition 2.19). For a
sequence `u` of content `ν' + ν''`, the restriction of `P_u = R(ν' + ν'') 1_u` to
`R(ν') ⊗ R(ν'')` is the direct sum, over the markings `s` of the positions whose marked entries
have content `ν'`, of the outer tensor products `P_{u|s} {-e_s} ⊠ P_{u|sᶜ}`, where `u|s`, `u|sᶜ`
are the subsequences of the marked and of the unmarked entries and `e_s` is the sum of
`u_a · u_b` over the positions `a < b` with `a` unmarked and `b` marked. -/
theorem exists_isRestrictionDecomposition_idem_graph (G : SimpleGraph I)
    {ν' ν'' : Multiset I} (u : Seq (ν' + ν'')) :
    ∃ (n : ℕ) (s : Fin n → Fin (Multiset.card (ν' + ν'')) → Bool) (u' : Fin n → Seq ν')
      (u'' : Fin n → Seq ν''),
      Function.Injective s ∧
      (∀ t, (∃ a, s a = t) ↔ ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν') ∧
      (∀ a, List.ofFn (u' a).1 = LusztigFree.subword u.1 (s a) true) ∧
      (∀ a, List.ofFn (u'' a).1 = LusztigFree.subword u.1 (s a) false) ∧
      IsRestrictionDecomposition (graphForm G) (graphDatum (k := k) G)
        (cutModule (graphForm G) (graphDatum (k := k) G) (idem _ u)
          (idem_mem_grading _ _ _ u) 0)
        (fun a => cutModule (graphForm G) (graphDatum (k := k) G) (idem _ (u' a))
          (idem_mem_grading _ _ _ (u' a))
          (-LusztigFree.splitPairing (graphCartanDatum G) u.1 (s a)))
        (fun a => cutModule (graphForm G) (graphDatum (k := k) G) (idem _ (u'' a))
          (idem_mem_grading _ _ _ (u'' a)) 0) := by
  classical
  have : Finite {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t} := inferInstance
  let _ : Fintype {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t} :=
    Fintype.ofFinite _
  exact exists_isRestrictionDecomposition_idem_graph_of_marking G u
    (Fintype.equivFin {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t}).symm
    (isRestrictionDecomposition_idem_of_equiv (graphForm G) (graphDatum G) (graphForm_self_pos G)
      (graphDatum_ne_zero_and_symm G) u _)

end KLRAlgebra
