import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.FloerLinks.Webster.EmptyRowCohomology

/-!
# The homology of a link and its Euler characteristic

The bigraded homology of a link has finite dimension in each bidegree and is degreewise finite.
If the functor of a diagram sends classes to their images under the Reshetikhin–Turaev map, its
alternating dimensions are the coefficients of the invariant of the link.

## Main results

* `FloerLinks.Webster.isClass_unitObject`: the ground field has the class `1 ⊗ 1`.
* `FloerLinks.Webster.linkHomology_degreewise_finite`,
  `FloerLinks.Webster.exists_forall_subsingleton_linkHomology`
* `FloerLinks.Webster.euler_linkHomology`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- Without black strands the graded dimension of a block is `1`. -/
theorem gram_zero {l : ℕ} (ls : Fin l → I → ℕ) (s t : StendhalTriple ls (0 : Multiset I)) :
    gram C Q D ls s t = 1 := by
  have hcut : cutMap Q ls s t = LinearMap.id :=
    LinearMap.ext fun x => by simp [cutMap, idem_eq_one Q ls]
  have h0 : ∀ j : ℤ, j ≠ 0 → Module.finrank k
      ((grading C Q D ls (0 : Multiset I) j).map (cutMap Q ls s t)) = 0 := fun j hj => by
    have hb : grading C Q D ls (0 : Multiset I) j = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
      TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q ls hj hx
    rw [hb, Submodule.map_bot, finrank_bot]
  have h1 : Module.finrank k
      ((grading C Q D ls (0 : Multiset I) 0).map (cutMap Q ls s t)) = 1 := by
    have htop : grading C Q D ls (0 : Multiset I) 0 = ⊤ := eq_top_iff.2 fun x _ =>
      TensorProductAlgebra.mem_grading_zero_zero _ _ Q ls x
    rw [hcut, Submodule.map_id, htop, finrank_top]
    exact (LinearEquiv.ofBijective
      (Algebra.linearMap k (TensorProductAlgebra Q ls (0 : Multiset I)))
      (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).finrank_eq.symm.trans
      (Module.finrank_self k)
  rw [gram, finsum_eq_single _ 0 fun j hj => by rw [h0 j hj]; exact HahnSeries.single_eq_zero, h1]
  exact HahnSeries.single_zero_one

variable [Fintype I] [DecidableEq I] {w : List I}

section Finiteness

variable [NeZero D] {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s)
  {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)} (hΦ : IsDiagramFunctor C D Q w L Φ)

/-- **The homology of a link is finite-dimensional in each bidegree**, and for each of the two
degrees almost all values of the other give zero. -/
theorem linkHomology_degreewise_finite :
    (∀ i j, Module.Finite k (linkHomology C w Q D L hΦ i j)) ∧
    (∀ i, {j | ¬Subsingleton (linkHomology C w Q D L hΦ i j)}.Finite) ∧
    ∀ j, {i | ¬Subsingleton (linkHomology C w Q D L hΦ i j)}.Finite := by
  have e (i j : ℤ) := (nonempty_linkHomology_iso C w Q D L hΦ i j).some.toLinearEquiv
  have he (i j : ℤ) := (e i j).toEquiv.subsingleton_congr
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · have : Module.Finite k (cohomologyOfUnit C Q D Φ i j) := finite_cohomology C Q D _ _ i j _
    exact Module.Finite.equiv (e i j).symm
  · simp only [he]
    exact finite_setOf_internalDegree C Q D _ _ i _
  · simp only [he]
    exact finite_setOf_cohomologicalDegree C Q D _ _ j _

/-- **The homology of a link vanishes in all high cohomological degrees**, as the complexes of the
derived category do. -/
theorem exists_forall_subsingleton_linkHomology :
    ∃ N : ℤ, ∀ i j : ℤ, N ≤ i → Subsingleton (linkHomology C w Q D L hΦ i j) := by
  obtain ⟨K, hK⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D _ _)).surjective
    ((Φ.obj (unitObject C Q D (labels C w r))) 0)
  obtain ⟨M, N, h⟩ := K.property
  refine ⟨N, fun i j hi => (nonempty_linkHomology_iso C w Q D L hΦ i
    j).some.toLinearEquiv.toEquiv.subsingleton_congr.2 ?_⟩
  rw [cohomologyOfUnit, ← hK]
  exact subsingleton_cohomology_of_piece C Q D _ (emptyTriple _) i j K
    (subsingleton_piece_of_deg _ _ _ (h i j (.inl hi)))

end Finiteness

variable {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

omit [Fact (IsParameterPolynomials C Q)] in
/-- For the empty row only the triple without black strands contributes to a combination of the
vectors of triples. -/
theorem finsum_projectiveVector (r : Fin 0 → (I → ℕ) × Bool)
    (a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries) :
    (∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) =
      (a 0 (emptyTriple _) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) := by
  have := StendhalTriple.subsingleton_zero (lam := labels C w r)
  have hk : ∀ (ν : Multiset I) (t : StendhalTriple (labels C w r) ν),
      kappaOrCard t 0 = Multiset.card ν := fun ν t => dif_neg (Nat.lt_irrefl 0)
  rw [finsum_eq_single _ 0 fun ν hν => finsum_eq_zero_of_forall_eq_zero fun t => by
      rw [show projectiveVector col r t = 0 from
        if_neg (by rw [hk ν t]; exact fun h => hν (Multiset.card_eq_zero.1 h))]
      exact TensorProduct.tmul_zero _ _,
    finsum_eq_single _ (emptyTriple _) fun t ht => absurd (Subsingleton.elim t _) ht]
  exact congrArg _ ((if_pos (hk 0 _)).trans rfl)

/-- **The ground field has the class `1 ⊗ 1`.** -/
theorem isClass_unitObject [NeZero D] (r : Fin 0 → (I → ℕ) × Bool) :
    IsClass Q D col (unitObject C Q D (labels C w r))
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) := by
  classical
  refine ⟨fun ν _ => if ν = 0 then 1 else 0, ?_, fun ν s => ?_, ?_⟩
  · exact (Set.finite_singleton 0).subset fun ν ⟨t, ht⟩ => by
      by_contra h
      exact ht (if_neg h)
  · by_cases hν : ν = 0
    · subst hν
      have := StendhalTriple.subsingleton_zero (lam := labels C w r)
      refine Supplements.Webster.isSameSeries_one (C.index_ne_zero hC)
        (Int.natCast_ne_zero.2 (NeZero.ne D)) (fun j => ?_) (eulerCoeff_unitObject _ _ _ _ _)
      rw [finsum_eq_single _ (emptyTriple _) fun t ht => absurd (Subsingleton.elim t _) ht]
      simp only [if_pos, gram_zero, mul_one]
      show HahnSeries.coeff (1 : LaurentSeries ℤ) j = _
      rw [HahnSeries.coeff_one]
      congr 1
    · refine Supplements.Webster.isSameSeries_zero (fun j => ?_) fun j => ?_
      · rw [finsum_eq_zero_of_forall_eq_zero fun t => by simp only [if_neg hν, zero_mul]]
        exact HahnSeries.coeff_zero
      · have hz : ∀ i, Module.finrank k ((cohomology C Q D (labels C w r) s i j).obj
            (unitObject C Q D (labels C w r) ν)) = 0 := fun i => by
          have := subsingleton_cohomology_of_ne_zero C Q D (labels C w r) hν s i j
            (unitObject C Q D (labels C w r) ν)
          exact Module.finrank_zero_of_subsingleton
        rw [eulerCoeff, finsum_eq_zero_of_forall_eq_zero fun i => by rw [hz i]; simp]
  · rw [finsum_projectiveVector, if_pos rfl]

/-- **The alternating dimensions of the homology of a link are the coefficients of its
invariant**, when the functor of the diagram sends classes to their images under the
Reshetikhin–Turaev map. -/
theorem euler_linkHomology [NeZero D] (hD : (D : ℤ) = C.index) {r s : Fin 0 → (I → ℕ) × Bool}
    (L : Diagram r s) {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (hΦ : IsDiagramFunctor C D Q w L Φ)
    (hmap : ∀ X x, IsClass Q D col X x → IsClass Q D col (Φ.obj X) (rtMap col L x)) (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (linkHomology C w Q D L hΦ i j) : ℤ) =
      QSeries.coeff (linkInvariant col L) j := by
  classical
  have := StendhalTriple.subsingleton_zero (lam := labels C w s)
  obtain ⟨a, -, hco, hx⟩ := (isClass_iff_of_eq_index hD).1
    (hmap _ _ (isClass_unitObject (Q := Q) (D := D) (col := col) r))
  rw [finsum_projectiveVector] at hx
  have hp : rtMap col L ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) =
      (linkInvariant col L ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col s) := by
    let p : ℤ[T;T⁻¹] := rtHom col L (1 : ℤ[T;T⁻¹])
    show ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] p : QSeries ⊗[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) =
      (algebraMap ℤ[T;T⁻¹] QSeries p) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have ha : a 0 (emptyTriple _) = linkInvariant col L :=
    (TensorProduct.rid ℤ[T;T⁻¹] QSeries).symm.injective (hx.symm.trans hp)
  have h := hco 0 (emptyTriple _) j
  rw [finsum_eq_single _ (emptyTriple _) fun t ht => absurd (Subsingleton.elim t _) ht,
    gram_zero, mul_one, ha] at h
  exact (finsum_congr fun i => congrArg _ (congrArg Nat.cast
    (nonempty_linkHomology_iso C w Q D L hΦ i j).some.toLinearEquiv.finrank_eq)).trans h.symm

end FloerLinks.Webster
