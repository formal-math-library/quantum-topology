import Canon.Lemmas.KLR.RestrictionWord
import Canon.Lemmas.KLR.ShuffleWord

/-!
# Restriction of a sequence module: from markings to subwords

The restriction to `R(ν') ⊗ R(ν'')` of the module `R(ν' + ν'') 1_u` of a sequence `u` decomposes
over the markings of `u` for `(ν', ν'')` (`KLRAlgebra.Seq.IsMarking`), with the modules of the
subsequences `KLRAlgebra.Seq.markedLeft`, `KLRAlgebra.Seq.markedRight`. This file rewrites such a
decomposition, indexed through an enumeration of the markings, in the form that
`KLRAlgebra.K0.IsComul.map_divClass_simpleWord_of` takes: the markings are those whose subword
of marked letters (`QuantumGroup.LusztigFree.subword`) has content `ν'`, and the sequences are
given by the lists of their entries. For a graph the shift of a marking is written with
Lusztig's exponent `QuantumGroup.LusztigFree.splitPairing` of the Cartan datum of the graph.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u}

/-- The letters at the positions marked `true`, as a multiset, are those of the subword of the
marked letters. -/
theorem map_filter_univ_eq_coe_subword {n : ℕ} (f : Fin n → I) (s : Fin n → Bool) :
    (Finset.univ.filter fun a => s a = true).val.map f =
      ((LusztigFree.subword f s true : List I) : Multiset I) := by
  unfold LusztigFree.subword
  rw [Finset.filter_val, Fin.univ_def]
  simp only [Multiset.filter_coe, Multiset.map_coe]
  refine congrArg (fun l : List (Fin n) => ((l.map f : List I) : Multiset I))
    (List.filter_congr fun a _ => ?_)
  cases s a <;> rfl

/-- A marking of a sequence is a marking for `(ν', ν'')` exactly when its subword of the letters
marked `true` has content `ν'`. -/
theorem Seq.isMarking_iff_coe_subword {ν' ν'' : Multiset I} (i : Seq (ν' + ν''))
    (s : Fin (Multiset.card (ν' + ν'')) → Bool) :
    i.IsMarking s ↔ ((LusztigFree.subword i.1 s true : List I) : Multiset I) = ν' := by
  unfold Seq.IsMarking
  rw [map_filter_univ_eq_coe_subword]

/-- The exponent of a marking for the Cartan datum of a graph, through the form of the graph. -/
theorem splitPairing_graphCartanDatum (G : SimpleGraph I) {m : ℕ} (i : Fin m → I)
    (s : Fin m → Bool) :
    LusztigFree.splitPairing (graphCartanDatum G) i s =
      ∑ a : Fin m, ∑ b : Fin m,
        if a < b ∧ s a = false ∧ s b = true then graphForm G (i a) (i b) else 0 := by
  unfold LusztigFree.splitPairing
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : (graphCartanDatum G).pairing (i a) (i b) = graphForm G (i a) (i b) := by
    change ((1 : ℕ) : ℤ) * graphForm G (i a) (i b) = _
    rw [Nat.cast_one, one_mul]
  rw [h]

section Decomposition

variable {k : Type v} [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] {ν' ν'' : Multiset I}

/-- A decomposition of the restriction of `R(ν' + ν'') 1_u` indexed through an enumeration of
the markings of `u` for `(ν', ν'')`, with the modules of the subsequences of the letters marked
`true` and `false`, in terms of subwords: the markings are those whose subword of marked
letters has content `ν'`, and the sequences are given by the lists of their entries. -/
theorem exists_isRestrictionDecomposition_idem_of_marking (u : Seq (ν' + ν''))
    (d : (Fin (Multiset.card (ν' + ν'')) → Bool) → ℤ) {n : ℕ}
    (e : Fin n ≃ {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t})
    (h : IsRestrictionDecomposition c Q
      (cutModule c Q (idem Q u) (idem_mem_grading c Q _ u) 0)
      (fun a => cutModule c Q (idem Q (u.markedLeft (e a).1 (e a).2))
        (idem_mem_grading c Q _ _) (d (e a).1))
      (fun a => cutModule c Q (idem Q (u.markedRight (e a).1 (e a).2))
        (idem_mem_grading c Q _ _) 0)) :
    ∃ (n : ℕ) (s : Fin n → Fin (Multiset.card (ν' + ν'')) → Bool) (u' : Fin n → Seq ν')
      (u'' : Fin n → Seq ν''), Function.Injective s ∧
      (∀ t, (∃ a, s a = t) ↔ ((LusztigFree.subword u.1 t true : List I) : Multiset I) = ν') ∧
      (∀ a, List.ofFn (u' a).1 = LusztigFree.subword u.1 (s a) true) ∧
      (∀ a, List.ofFn (u'' a).1 = LusztigFree.subword u.1 (s a) false) ∧
      IsRestrictionDecomposition c Q
        (cutModule c Q (idem Q u) (idem_mem_grading c Q _ u) 0)
        (fun a => cutModule c Q (idem Q (u' a)) (idem_mem_grading c Q _ (u' a)) (d (s a)))
        (fun a => cutModule c Q (idem Q (u'' a)) (idem_mem_grading c Q _ (u'' a)) 0) := by
  refine ⟨n, fun a => (e a).1, fun a => u.markedLeft (e a).1 (e a).2,
    fun a => u.markedRight (e a).1 (e a).2, fun a b hab => e.injective (Subtype.ext hab),
    fun t => ?_, fun a => Seq.ofFn_markedLeft (e a).2, fun a => Seq.ofFn_markedRight (e a).2, h⟩
  rw [← Seq.isMarking_iff_coe_subword]
  constructor
  · rintro ⟨a, rfl⟩
    exact (e a).2
  · intro ht
    exact ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩

/-- A decomposition of the restriction of `R(ν' + ν'') 1_u`, for the algebras of a graph,
indexed through an enumeration of the markings of `u` for `(ν', ν'')`, the module of the letters
marked `true` being shifted by the degree of the shuffle, minus the sum of the `i_a · i_b` over
the positions `a < b` with `a` marked `false` and `b` marked `true`, in terms of subwords and
Lusztig's exponent of the marking. -/
theorem exists_isRestrictionDecomposition_idem_graph_of_marking (G : SimpleGraph I)
    (u : Seq (ν' + ν'')) {n : ℕ}
    (e : Fin n ≃ {t : Fin (Multiset.card (ν' + ν'')) → Bool // u.IsMarking t})
    (h : IsRestrictionDecomposition (graphForm G) (graphDatum (k := k) G)
      (cutModule (graphForm G) (graphDatum (k := k) G) (idem _ u) (idem_mem_grading _ _ _ u) 0)
      (fun a => cutModule (graphForm G) (graphDatum (k := k) G)
        (idem _ (u.markedLeft (e a).1 (e a).2)) (idem_mem_grading _ _ _ _)
        (-∑ x : Fin (Multiset.card (ν' + ν'')), ∑ y : Fin (Multiset.card (ν' + ν'')),
          if x < y ∧ (e a).1 x = false ∧ (e a).1 y = true then graphForm G (u x) (u y) else 0))
      (fun a => cutModule (graphForm G) (graphDatum (k := k) G)
        (idem _ (u.markedRight (e a).1 (e a).2)) (idem_mem_grading _ _ _ _) 0)) :
    ∃ (n : ℕ) (s : Fin n → Fin (Multiset.card (ν' + ν'')) → Bool) (u' : Fin n → Seq ν')
      (u'' : Fin n → Seq ν''), Function.Injective s ∧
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
          (idem_mem_grading _ _ _ (u'' a)) 0) :=
  exists_isRestrictionDecomposition_idem_of_marking (graphForm G) (graphDatum (k := k) G) u
    (fun t => -LusztigFree.splitPairing (graphCartanDatum G) u.1 t) e (by
      simp only [splitPairing_graphCartanDatum]
      exact h)

end Decomposition

end KLRAlgebra
