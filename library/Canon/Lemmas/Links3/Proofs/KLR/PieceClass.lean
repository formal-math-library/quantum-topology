/-
The classes of the pieces of words in the Grothendieck groups of the algebras `R(ν)`.
-/
import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KLR.Positivity.RealFrame
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Indecomposables

/-!
# The pairing of indecomposable pieces is the pairing of their classes

A piece of a word is given by an idempotent operator of degree zero, which is the operator of an
idempotent `e` of `R(ν)`.  So the piece has a class in `K₀(R(ν))`, that of the projective module
`R(ν) ψ(e)`, and the graded dimensions of the homomorphisms between two pieces are the values of
the pairing of Khovanov and Lauda.
-/

open scoped DirectSum RatFunc

noncomputable section

universe w

namespace Published3.Links.PieceClass

open KLRAlgebra QuantumGroup QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I]

omit [Fintype I] in
/-- A multiset is determined by its weight. -/
theorem seqWeight_injective : Function.Injective (seqWeight (I := I)) := fun _ _ h =>
  Multiset.ext.2 fun x => congrFun h x

/-- Every weight is that of a multiset. -/
theorem seqWeight_surjective : Function.Surjective (seqWeight (I := I)) := fun w =>
  ⟨∑ x, Multiset.replicate (w x) x, funext fun x => by
    simp [seqWeight, Multiset.count_sum', Multiset.count_replicate]⟩

variable (Γ : Quiver.{w} I) {C : CartanDatum I} {ν : Multiset I}

omit [Fintype I] [LinearOrder I] in
/-- An element between two idempotents is fixed by them. -/
theorem idem_mul_eq_of_mem {i j : Seq ν} {N : ℤ} {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing j i N) :
    idem _ j * a = a ∧ a * idem _ i = a := by
  constructor
  · conv_lhs => rw [← ha.1]
    rw [← mul_assoc, ← mul_assoc, idem_mul_idem, ha.1]
  · conv_lhs => rw [← ha.1]
    rw [mul_assoc, idem_mul_idem, ha.1]

/-- The operators of elements between idempotents compose. -/
theorem operatorEntry_mul_of_mem (k i : Seq ν) {j : Seq ν} {N : ℤ}
    {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing j i N)
    (b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) :
    operatorEntry Γ k i (b * a) = operatorEntry Γ k j b * operatorEntry Γ j i a := by
  rw [operatorEntry_mul, Finset.sum_eq_single j (fun m _ h => ?_)
    fun h => absurd (Finset.mem_univ j) h]
  rw [operatorEntry_eq_zero_of_ne Γ C.pairing ha h, mul_zero]

variable {L : OperatorLaws C}

/-- The sequence of the word of a piece. -/
def pieceSeq (P : Piece (L.wordHoms (seqWeight ν))) : Seq ν := seqWordEquiv.symm P.obj

theorem seqWord_pieceSeq (P : Piece (L.wordHoms (seqWeight ν))) : seqWord (pieceSeq P) = P.obj :=
  seqWordEquiv.apply_symm_apply P.obj

variable (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))]

/-- The idempotent of `R(ν)` of a piece: its operator is the idempotent of the piece. -/
def pieceIdem (P : Piece (L.wordHoms (seqWeight ν))) : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν :=
  ((operatorEntryEquiv Γ C.pairing C hΓ L.pairing_self (fun _ _ => rfl) (pieceSeq P) (pieceSeq P)
    0).symm ⟨P.idem, by rw [seqWord_pieceSeq]; exact P.idem_mem⟩).1

theorem pieceIdem_mem (P : Piece (L.wordHoms (seqWeight ν))) :
    pieceIdem Γ hΓ P ∈
      idemGraded (orientedDatum (k := ℝ) Γ) C.pairing (pieceSeq P) (pieceSeq P) 0 :=
  ((operatorEntryEquiv Γ C.pairing C hΓ L.pairing_self (fun _ _ => rfl) _ _ 0).symm _).2

theorem operatorEntry_pieceIdem (P : Piece (L.wordHoms (seqWeight ν))) :
    operatorEntry Γ (pieceSeq P) (pieceSeq P) (pieceIdem Γ hΓ P) = P.idem :=
  congrArg Subtype.val ((operatorEntryEquiv Γ C.pairing C hΓ L.pairing_self (fun _ _ => rfl) _ _
    0).apply_symm_apply ⟨P.idem, by rw [seqWord_pieceSeq]; exact P.idem_mem⟩)

/-- The elements `e' a e` lie between the sequences of the pieces. -/
theorem pieceIdem_mul_mem (P P' : Piece (L.wordHoms (seqWeight ν))) {N : ℤ}
    {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a ∈ grading C.pairing (orientedDatum Γ) ν N) :
    pieceIdem Γ hΓ P' * a * pieceIdem Γ hΓ P ∈
      idemGraded (orientedDatum (k := ℝ) Γ) C.pairing (pieceSeq P') (pieceSeq P) N := by
  have h := pieceIdem_mem Γ hΓ P
  have h' := pieceIdem_mem Γ hΓ P'
  refine ⟨?_, by simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded h'.2 ha) h.2⟩
  rw [← mul_assoc, ← mul_assoc, (idem_mul_eq_of_mem Γ h').1, mul_assoc, (idem_mul_eq_of_mem Γ h).2]

/-- The operator of `e' a e`. -/
theorem operatorEntry_pieceIdem_mul (P P' : Piece (L.wordHoms (seqWeight ν)))
    (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) :
    operatorEntry Γ (pieceSeq P') (pieceSeq P) (pieceIdem Γ hΓ P' * a * pieceIdem Γ hΓ P) =
      P'.idem * operatorEntry Γ (pieceSeq P') (pieceSeq P) a * P.idem := by
  rw [operatorEntry_mul_of_mem Γ _ _ (pieceIdem_mem Γ hΓ P), operatorEntry_pieceIdem]
  congr 1
  rw [operatorEntry_mul, Finset.sum_eq_single (pieceSeq P') (fun m _ h => ?_)
    fun h => absurd (Finset.mem_univ _) h, operatorEntry_pieceIdem]
  rw [← (idem_mul_eq_of_mem Γ (pieceIdem_mem Γ hΓ P')).2, operatorEntry_mul, Finset.sum_eq_zero,
    zero_mul]
  exact fun n _ => by rw [operatorEntry_idem, if_neg fun e => h e.2, mul_zero]

theorem pieceIdem_mul_self (P : Piece (L.wordHoms (seqWeight ν))) :
    pieceIdem Γ hΓ P * pieceIdem Γ hΓ P = pieceIdem Γ hΓ P := by
  have h := pieceIdem_mem Γ hΓ P
  have h2 := pieceIdem_mul_mem Γ hΓ P P (one_mem_grading C.pairing (orientedDatum Γ) ν)
  rw [mul_one] at h2
  refine sub_eq_zero.1 (eq_zero_of_operatorEntry_eq_zero Γ C.pairing (sub_mem h2 h) ?_)
  rw [map_sub, operatorEntry_mul_of_mem Γ _ _ h, operatorEntry_pieceIdem, P.idem_mul_idem, sub_self]

/-- The homomorphisms between two pieces are the elements of `e' R(ν) e`. -/
theorem finrank_corner (P P' : Piece (L.wordHoms (seqWeight ν))) (N : ℤ) :
    Module.finrank ℝ (P.toSummand.corner P'.toSummand N) =
      Module.finrank ℝ (pairSpace C.pairing (orientedDatum (k := ℝ) Γ) ν (fun _ : Unit => P'.shift)
        (Matrix.of fun _ _ => psi _ ν (pieceIdem Γ hΓ P')) (fun _ : Unit => -P.shift)
        (Matrix.of fun _ _ => pieceIdem Γ hΓ P) N) := by
  have hdeg : N + P.shift - P'.shift = N - P'.shift - -P.shift := by ring
  have hmem : ∀ u : Matrix Unit Unit (KLRAlgebra (orientedDatum (k := ℝ) Γ) ν),
      u ∈ pairSpace C.pairing (orientedDatum (k := ℝ) Γ) ν (fun _ : Unit => P'.shift)
        (Matrix.of fun _ _ => psi _ ν (pieceIdem Γ hΓ P')) (fun _ : Unit => -P.shift)
        (Matrix.of fun _ _ => pieceIdem Γ hΓ P) N ↔
      pieceIdem Γ hΓ P' * u () () * pieceIdem Γ hΓ P = u () () ∧
        u () () ∈ grading C.pairing (orientedDatum Γ) ν (N + P.shift - P'.shift) := by
    intro u
    rw [hdeg]
    refine and_congr ⟨fun h => ?_, fun h => Matrix.ext fun _ _ => ?_⟩
      ⟨fun h => h () (), fun h _ _ => h⟩
    · have h1 := congrFun (congrFun h ()) ()
      simpa [Matrix.mul_apply, psi_psi] using h1
    · simpa [Matrix.mul_apply, psi_psi] using h
  let φ : pairSpace C.pairing (orientedDatum (k := ℝ) Γ) ν (fun _ : Unit => P'.shift)
        (Matrix.of fun _ _ => psi _ ν (pieceIdem Γ hΓ P')) (fun _ : Unit => -P.shift)
        (Matrix.of fun _ _ => pieceIdem Γ hΓ P) N →ₗ[ℝ] P.toSummand.corner P'.toSummand N :=
    { toFun := fun u => ⟨Piece.toMatrix (operatorEntry Γ (pieceSeq P') (pieceSeq P) (u.1 () ())), by
        obtain ⟨h1, h2⟩ := (hmem u.1).1 u.2
        have h3 := operatorEntry_pieceIdem_mul Γ hΓ P P' (u.1 () ())
        rw [h1] at h3
        refine Piece.toMatrix_mem_corner_iff.2 ⟨?_, ?_, ?_⟩
        · have h4 := operatorEntry_mem_gradedOperators Γ C hΓ L.pairing_self C.pairing
            (fun _ _ => rfl) h2 (pieceSeq P') (pieceSeq P)
          rwa [seqWord_pieceSeq, seqWord_pieceSeq] at h4
        · conv_lhs => rw [h3]
          rw [← mul_assoc, ← mul_assoc, P'.idem_mul_idem, ← h3]
        · conv_lhs => rw [h3]
          rw [mul_assoc, P.idem_mul_idem, ← h3]⟩
      map_add' := fun u v => by ext; simp
      map_smul' := fun r u => by ext; simp }
  refine (LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun u h => ?_,
    fun f => ?_⟩).finrank_eq.symm
  · obtain ⟨h1, h2⟩ := (hmem u.1).1 u.2
    refine Subtype.ext (Matrix.ext fun _ _ => eq_zero_of_operatorEntry_eq_zero Γ C.pairing
      (h1 ▸ pieceIdem_mul_mem Γ hΓ P P' h2) ?_)
    exact congrFun (congrFun (congrArg Subtype.val h) ()) ()
  · obtain ⟨h1, h2, h3⟩ := Piece.mem_corner_iff.1 f.2
    have h4 : f.1 () () ∈ gradedOperators C (seqWeight ν) (seqWord (pieceSeq P))
        (seqWord (pieceSeq P')) (N + P.shift - P'.shift) := by
      rw [seqWord_pieceSeq, seqWord_pieceSeq]
      exact h1
    obtain ⟨⟨a, ha⟩, h5⟩ := (range_operatorEntry Γ C.pairing C hΓ L.pairing_self
      (fun _ _ => rfl) _ _ _).ge h4
    have h6 : operatorEntry Γ (pieceSeq P') (pieceSeq P) a = f.1 () () := h5
    have h7 : pieceIdem Γ hΓ P' * a * pieceIdem Γ hΓ P = a := by
      refine sub_eq_zero.1 (eq_zero_of_operatorEntry_eq_zero Γ C.pairing
        (sub_mem (pieceIdem_mul_mem Γ hΓ P P' ha.2) ha) ?_)
      rw [map_sub, operatorEntry_pieceIdem_mul, h6, h2, h3, sub_self]
    refine ⟨⟨Matrix.of fun _ _ => a, (hmem _).2 ⟨h7, ha.2⟩⟩, Subtype.ext ?_⟩
    exact Matrix.ext fun _ _ => h6

variable [Fact (∀ i j, C.pairing i j = C.pairing j i)]

/-- The class of a piece: that of the graded projective module `R(ν) ψ(e)`, shifted as the piece,
for the idempotent `e` of the piece. -/
def pieceClass (P : Piece (L.wordHoms (seqWeight ν))) :
    K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν :=
  KTheory.GradedK0.ofMatrix (fun _ : Unit => P.shift)
    (Matrix.of fun _ _ => psi _ ν (pieceIdem Γ hΓ P))
    (Matrix.ext fun _ _ => by
      rw [Matrix.mul_apply, Fintype.sum_unique]
      exact (psi_mul _ _ _).symm.trans (congrArg _ (pieceIdem_mul_self Γ hΓ P)))
    (fun _ _ => by
      rw [sub_self]
      exact psi_mem_grading _ _ Fact.out (pieceIdem_mem Γ hΓ P).2)

/-- The dual of the class of a piece is that of `R(ν) e`, with the opposite shift. -/
theorem bar_pieceClass (P : Piece (L.wordHoms (seqWeight ν))) :
    K0.bar C.pairing (orientedDatum (k := ℝ) Γ) (DirectSum.of _ ν (pieceClass Γ hΓ P)) =
      DirectSum.of _ ν (KTheory.GradedK0.ofMatrix (fun _ : Unit => -P.shift)
        (Matrix.of fun _ _ => pieceIdem Γ hΓ P)
        (Matrix.ext fun _ _ => by
          rw [Matrix.mul_apply, Fintype.sum_unique]
          exact pieceIdem_mul_self Γ hΓ P)
        (fun _ _ => by
          rw [sub_self]
          exact (pieceIdem_mem Γ hΓ P).2)) := by
  rw [K0.bar, DirectSum.map_of]
  exact congrArg _ ((K0.exists_isBar C.pairing (orientedDatum (k := ℝ) Γ) ν).choose_spec Unit _ _ _
    _ _ _ _ fun _ _ => (psi_psi _ _).symm)

variable {B : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →+
    (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →+ LaurentSeries ℤ}
  (hB : K0.IsGdimPairing C.pairing (orientedDatum (k := ℝ) Γ) B)

include hB

/-- **The graded dimensions of the homomorphisms between two pieces are the pairing** of the class
of the second with the dual of the class of the first. -/
theorem coeff_pairing (P P' : Piece (L.wordHoms (seqWeight ν))) (N : ℤ) :
    (B (DirectSum.of _ ν (pieceClass Γ hΓ P'))
        (K0.bar C.pairing (orientedDatum Γ) (DirectSum.of _ ν (pieceClass Γ hΓ P)))).coeff N =
      Module.finrank ℝ (P.toSummand.corner P'.toSummand N) := by
  rw [bar_pieceClass, finrank_corner Γ hΓ]
  exact (hB.2.2 ν Unit Unit _ _ _ _ _ _ _ _ N).2

/-- **The pairing of two indecomposable pieces of a weight is that of their classes**, the first one
dualised. -/
theorem pairingOn_eq (X : Indecomposables L) (i j : X.Index (seqWeight ν)) :
    HahnSeries.ofPowerSeries ℤ ℚ (X.pairingOn (seqWeight ν) i j) =
      (B (DirectSum.of _ ν (pieceClass Γ hΓ (X.piece _ j)))
        (K0.bar C.pairing (orientedDatum Γ)
          (DirectSum.of _ ν (pieceClass Γ hΓ (X.piece _ i))))).map (Int.castRingHom ℚ) := by
  refine HahnSeries.ext (funext fun N => ?_)
  have h := X.coeff_pairingOn (seqWeight ν) i j 0 N
  rw [zpow_zero, Algebra.smul_def, map_one, one_mul, sub_zero] at h
  rw [h, HahnSeries.map_coeff, coeff_pairing Γ hΓ hB]
  simp

/-- **The pairing of indecomposable pieces is that of their classes**, the first one dualised; every
weight is `seqWeight ν` for one multiset `ν`. -/
theorem pairing_eq (X : Indecomposables L) {μ : Multiset I} (i : X.Index (seqWeight ν))
    (j : X.Index (seqWeight μ)) :
    HahnSeries.ofPowerSeries ℤ ℚ (X.pairing ⟨seqWeight ν, i⟩ ⟨seqWeight μ, j⟩) =
      (B (DirectSum.of _ μ (pieceClass Γ hΓ (X.piece _ j)))
        (K0.bar C.pairing (orientedDatum Γ)
          (DirectSum.of _ ν (pieceClass Γ hΓ (X.piece _ i))))).map (Int.castRingHom ℚ) := by
  by_cases h : ν = μ
  · subst h
    rw [X.pairing_mk, pairingOn_eq Γ hΓ hB]
  · rw [X.pairing_eq_zero fun e => h (seqWeight_injective e), bar_pieceClass,
      hB.2.1 μ ν _ _ (Ne.symm h), map_zero]
    ext
    simp

end Published3.Links.PieceClass

end
