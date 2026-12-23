/-
The restrictions of the indecomposable pieces are the comultiplication of their classes.
-/
import Canon.Lemmas.KLR.Positivity.OrientedParameters
import Canon.Lemmas.Links3.Proofs.KLR.PieceBasis
import Canon.Lemmas.QuantumGroup.Positivity.Objects.RestrictionData

/-!
# Restrictions of indecomposable pieces

The proof that the structure constants of the canonical basis are positive restricts pieces of
words to pairs of words and counts the pairs of indecomposable pieces in the restrictions. Here
these multiplicities are shown to be the coordinates of the comultiplication of the Grothendieck
ring `K₀(R)` of the KLR algebras of the quiver, in the basis of the pairs of indecomposable pieces.
A comultiplication exists by `KLRAlgebra.K0.exists_isComul_of_symm`, and is determined by its
characterisation `KLRAlgebra.K0.IsComul`.

## Main results

* `Published3.Links.PieceComultiplication.restrictionVector_eq`: the multiplicities in all the
  restrictions of an indecomposable piece.
* `Published3.Links.PieceComultiplication.restrictClass_apply`: the multiplicities in the
  restriction of a piece to two given weights.
-/

open scoped DirectSum LaurentPolynomial RatFunc TensorProduct

noncomputable section

universe w

namespace Published3.Links.PieceComultiplication

open KLRAlgebra QuantumGroup QuantumGroup.PositivityRoute PieceClass PieceBasis

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) {C : CartanDatum I}
  {ν : Multiset I} {L : OperatorLaws C}
  (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))]
  [Fact (∀ i j, C.pairing i j = C.pairing j i)] [Fact (∀ i, C.pairing i i = 2)]
  (X : Indecomposables L)

/-- The coordinates of a tensor in the basis of the pairs of indecomposable pieces, as rational
functions. -/
def pairCoordinates : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) ⊗[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →+ X.Summands × X.Summands →₀ RatFunc ℚ :=
  (Finsupp.mapRange.addMonoidHom toRatFunc.toAddMonoidHom).comp
    ((pieceBasis Γ hΓ X).tensorProduct (pieceBasis Γ hΓ X)).repr.toLinearMap.toAddMonoidHom

theorem pairCoordinates_apply (t : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) ⊗[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν)) (p : X.Summands × X.Summands) :
    pairCoordinates Γ hΓ X t p =
      toRatFunc (((pieceBasis Γ hΓ X).tensorProduct (pieceBasis Γ hΓ X)).repr t p) := rfl

theorem pairCoordinates_smul (r : ℤ[T;T⁻¹])
    (t : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) ⊗[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν)) :
    pairCoordinates Γ hΓ X (r • t) = toRatFunc r • pairCoordinates Γ hΓ X t := by
  ext a
  rw [pairCoordinates_apply, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    map_mul, smul_eq_mul, pairCoordinates_apply]

theorem pairCoordinates_tmul (x y : ⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) :
    pairCoordinates Γ hΓ X (x ⊗ₜ[ℤ[T;T⁻¹]] y) = finsuppTensorFinsupp' (RatFunc ℚ) _ _
      (coordinates Γ hΓ X x ⊗ₜ[RatFunc ℚ] coordinates Γ hΓ X y) := by
  ext ⟨a, b⟩
  rw [pairCoordinates_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    finsuppTensorFinsupp'_apply_apply, coordinates_apply, coordinates_apply, smul_eq_mul, map_mul,
    mul_comm]

omit [Fintype I] [LinearOrder I] in
/-- The matrix of a quiver is symmetric and does not vanish off the diagonal. -/
theorem orientedDatum_ne_zero_and_symm (i j : I) (h : i ≠ j) :
    orientedDatum (k := ℝ) Γ i j ≠ 0 ∧ orientedDatum (k := ℝ) Γ j i =
      MvPolynomial.rename (Equiv.swap 0 1) (orientedDatum (k := ℝ) Γ i j) := by
  refine ⟨fun h0 => ?_, orientedDatum_swap Γ i j⟩
  have h1 := coeff_single_orientedDatum (k := ℝ) Γ h
  rw [h0, MvPolynomial.coeff_zero] at h1
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h1.symm

variable {Δ : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) ⊗[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν)}
  (hΔ : K0.IsComul C.pairing (orientedDatum (k := ℝ) Γ) Δ)

include hΔ

/-- **Restriction of multiplicities** is the comultiplication of classes. -/
theorem pairCoordinates_comul (x : ⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) :
    pairCoordinates Γ hΓ X (Δ x) =
      Finsupp.linearCombination (RatFunc ℚ) X.restrictionVector (coordinates Γ hΓ X x) := by
  refine eq_apply_coordinates Γ hΓ X ((pairCoordinates Γ hΓ X).comp Δ.toAddMonoidHom)
    (fun r x => ?_) (Finsupp.linearCombination (RatFunc ℚ) X.restrictionVector) (fun w => ?_) x
  · exact (congrArg _ (map_smul Δ r x)).trans (pairCoordinates_smul Γ hΓ X r _)
  · obtain ⟨m, i, rfl⟩ : ∃ (m : ℕ) (i : Fin m → I), w = List.ofFn i :=
      ⟨_, w.get, (List.ofFn_get w).symm⟩
    have h := K0.IsComul.map_simpleWord_of_symm _ _ (orientedDatum_ne_zero_and_symm Γ) hΔ C
      (fun _ _ => rfl) i
    refine (congrArg (pairCoordinates Γ hΓ X) h).trans ?_
    have h2 := X.decompositionData.toVector_comul
      (LusztigAlgebraB.mk C (LusztigFree.word (List.ofFn i)))
    rw [SummandData.toVector_mk, SummandData.freeVector_word] at h2
    refine Eq.trans ?_ h2
    rw [LusztigAlgebraB.comul_mk_word_ofFn, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pairCoordinates_smul, pairCoordinates_tmul, toRatFunc_T, map_smul, map_smul,
      TensorProduct.map_tmul, SummandData.toVector_mk, SummandData.toVector_mk,
      SummandData.freeVector_word, SummandData.freeVector_word]
    have hw : ∀ v : List I, coordinates Γ hΓ X (K0.divClass C.pairing (orientedDatum (k := ℝ) Γ)
        (simpleWord v)) = X.wordClass v := fun v => (wordClass_eq Γ hΓ X v).symm
    rw [hw, hw]
    rfl

/-- **The multiplicities of pairs in the restrictions of an indecomposable piece** are the
coordinates of the comultiplication of its class. -/
theorem restrictionVector_eq (a : X.Summands) :
    X.restrictionVector a = pairCoordinates Γ hΓ X (Δ (pieceBasis Γ hΓ X a)) := by
  rw [pairCoordinates_comul Γ hΓ X hΔ, coordinates_pieceBasis, Finsupp.linearCombination_single,
    one_smul]

section Weights

omit hΔ

variable {ν' ν'' : I → ℕ}

omit [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))]
  [Fact (∀ i j, C.pairing i j = C.pairing j i)] [Fact (∀ i, C.pairing i i = 2)]

/-- The pairs in a restriction have the two weights of the restriction. -/
theorem restrictClass_apply_eq_zero (P : Piece (L.wordHoms (ν' + ν'')))
    {p : X.Summands × X.Summands} (h : ¬(p.1.1 = ν' ∧ p.2.1 = ν'')) : X.restrictClass P p = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨q, rfl⟩
  exact h ⟨rfl, rfl⟩

/-- The pairs of given weights in the restrictions of an indecomposable piece. -/
theorem restrictClass_piece_apply (i : X.Index (ν' + ν'')) {p : X.Summands × X.Summands}
    (h : p.1.1 = ν' ∧ p.2.1 = ν'') :
    X.restrictClass (X.piece _ i) p = X.restrictionVector ⟨ν' + ν'', i⟩ p := by
  rw [Indecomposables.restrictionVector, Finsupp.finsetSum_apply, Finset.sum_eq_single ν']
  · have hgen : ∀ μ, μ = ν'' → ∀ (hμ : ν' + μ = ν' + ν''),
        X.restrictClass (X.piece _ (hμ.symm ▸ i)) = X.restrictClass (X.piece (ν' + ν'') i) := by
      rintro μ rfl hμ
      rfl
    have hsub : ν' + ν'' - ν' = ν'' := funext fun _ => Nat.add_sub_cancel_left ..
    have hμ : ν' + (ν' + ν'' - ν') = ν' + ν'' := by rw [hsub]
    rw [Indecomposables.restrictClassAt, dif_pos hμ]
    exact DFunLike.congr_fun (hgen _ hsub hμ).symm p
  · intro μ _ hμ
    rw [Indecomposables.restrictClassAt]
    split_ifs with h'
    · exact restrictClass_apply_eq_zero X _ fun h'' => hμ (h''.1.symm.trans h.1)
    · rfl
  · intro h'
    refine absurd (Fintype.mem_piFinset.2 fun x => Finset.mem_range.2 ?_) h'
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

end Weights

/-- **The multiplicities of pairs in the restriction of a piece** to two weights `ν'` and `ν''` are
the coordinates of the comultiplication of its class at the pairs of these weights; every weight is
`seqWeight ν` for one multiset `ν`. -/
theorem restrictClass_apply {ν' ν'' : I → ℕ} (h : seqWeight ν = ν' + ν'')
    (P : Piece (L.wordHoms (ν' + ν''))) (p : X.Summands × X.Summands) :
    X.restrictClass P p = if p.1.1 = ν' ∧ p.2.1 = ν'' then
      pairCoordinates Γ hΓ X (Δ (DirectSum.of _ ν (pieceClass Γ hΓ (h ▸ P)))) p else 0 := by
  split_ifs with hp
  · have hgen : ∀ μ (h : seqWeight ν = μ) (P : Piece (L.wordHoms μ)),
        X.pieceClass (h ▸ P : Piece (L.wordHoms (seqWeight ν))) = X.pieceClass P := by
      rintro _ rfl P
      rfl
    obtain ⟨d⟩ := X.nonempty_decomposition P
    rw [pairCoordinates_comul Γ hΓ X hΔ, coordinates_pieceClass, hgen _ h, X.pieceClass_eq_sum d,
      X.restrictClass_eq_sum_smul (R := X.piece _) d, map_sum, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.smul_apply,
      restrictClass_piece_apply X _ hp]
  · exact restrictClass_apply_eq_zero X P hp

end Published3.Links.PieceComultiplication

end
