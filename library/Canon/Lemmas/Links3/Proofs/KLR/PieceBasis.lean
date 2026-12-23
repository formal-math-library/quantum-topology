/-
The classes of the indecomposable pieces form a basis of the Grothendieck ring.
-/
import Canon.Lemmas.KLR.K0.Adjoint
import Canon.Lemmas.Links3.Proofs.KLR.PieceClass
import Canon.Lemmas.QuantumGroup.Positivity.Objects.WordData

/-!
# The basis of indecomposable pieces

The proof that the structure constants of the canonical basis are positive works with pieces of
words (idempotent matrices of operators on polynomials) and with the multiplicities of the
indecomposable pieces in them. Here the indecomposable pieces are shown to give a basis of the
Grothendieck ring `K₀(R)` of the KLR algebras of the quiver over `ℤ[q, q⁻¹]`, and the
multiplicities to be the coordinates in this basis.

## Main definitions

* `Published3.Links.PieceBasis.pieceBasis`: the basis of `K₀(R)` of the classes of the
  indecomposable pieces.
* `Published3.Links.PieceBasis.coordinates`: the coordinates in this basis, as rational functions.

## Main results

* `Published3.Links.PieceBasis.wordClass_eq`: the multiplicities in a word are the coordinates of
  the class of the projective module of the word.
* `Published3.Links.PieceBasis.juxtClass_eq`: the multiplicities in a juxtaposition of two
  indecomposable pieces are the coordinates of the product of their classes.
-/

open scoped DirectSum LaurentPolynomial RatFunc TensorProduct

noncomputable section

universe w

namespace Published3.Links.PieceBasis

open KLRAlgebra QuantumGroup QuantumGroup.PositivityRoute PieceClass KTheory.GradedK0 IdemModule

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) {C : CartanDatum I}
  {ν : Multiset I} {L : OperatorLaws C}
  (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))]

include hΓ in
/-- A homomorphism of pieces is the operator of an element of `R(ν)`. -/
theorem exists_element {P P' : Piece (L.wordHoms (seqWeight ν))} {N : ℤ}
    {f : Matrix Unit Unit (Module.End ℝ (Pol (seqWeight ν)))}
    (hf : f ∈ P.toSummand.corner P'.toSummand N) :
    ∃ a ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing (pieceSeq P') (pieceSeq P)
        (N + P.shift - P'.shift),
      operatorEntry Γ (pieceSeq P') (pieceSeq P) a = f () () := by
  have h : f () () ∈ gradedOperators C (seqWeight ν) (seqWord (pieceSeq P))
      (seqWord (pieceSeq P')) (N + P.shift - P'.shift) := by
    rw [seqWord_pieceSeq, seqWord_pieceSeq]
    exact (Piece.mem_corner_iff.1 hf).1
  obtain ⟨⟨a, ha⟩, h⟩ := (range_operatorEntry Γ C.pairing C hΓ L.pairing_self (fun _ _ => rfl)
    _ _ _).ge h
  exact ⟨a, ha, h⟩

omit [Fintype I] [LinearOrder I] [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] in
/-- The product of two elements between idempotents lies between idempotents. -/
theorem mul_mem_idemGraded
    {i j l : Seq ν} {N M : ℤ} {a b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (hb : b ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing l j M)
    (ha : a ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing j i N) :
    b * a ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing l i (M + N) :=
  ⟨by rw [← mul_assoc, (idem_mul_eq_of_mem Γ hb).1, mul_assoc, (idem_mul_eq_of_mem Γ ha).2],
    SetLike.mul_mem_graded hb.2 ha.2⟩

omit [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] in
/-- Elements of one degree between idempotents are equal when their operators are. -/
theorem eq_of_operatorEntry_eq {i j : Seq ν} {N M : ℤ} (h : N = M)
    {a b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing j i N)
    (hb : b ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing j i M)
    (hab : operatorEntry Γ j i a = operatorEntry Γ j i b) : a = b := by
  subst h
  exact sub_eq_zero.1 (eq_zero_of_operatorEntry_eq_zero Γ C.pairing (sub_mem ha hb)
    (by rw [map_sub, hab, sub_self]))

variable [Fact (∀ i j, C.pairing i j = C.pairing j i)]

/-- A decomposition of a piece decomposes its class. -/
theorem pieceClass_eq_sum_smul {J : Type} {R : J → Piece (L.wordHoms (seqWeight ν))}
    {P : Piece (L.wordHoms (seqWeight ν))}
    (d : Decomposition (fun j => (R j).toSummand) P.toSummand) :
    pieceClass Γ hΓ P = ∑ k, (LaurentPolynomial.T (d.shift k) : ℤ[T;T⁻¹]) •
      pieceClass Γ hΓ (R (d.index k)) := by
  classical
  choose a ha ha' using fun k => exists_element Γ hΓ (d.incl_mem k)
  choose b hb hb' using fun k => exists_element Γ hΓ (d.proj_mem k)
  have hba : ∀ k, b k * a k = pieceIdem Γ hΓ (R (d.index k)) := fun k => by
    refine eq_of_operatorEntry_eq Γ (by ring) (mul_mem_idemGraded Γ (hb k) (ha k))
      (pieceIdem_mem Γ hΓ _) ?_
    rw [operatorEntry_mul_of_mem Γ _ _ (ha k), ha', hb', operatorEntry_pieceIdem,
      ← Piece.mul_apply, d.proj_mul_incl_self]
    rfl
  have hbl : ∀ k l, k ≠ l → b k * a l = 0 := fun k l h => by
    refine eq_zero_of_operatorEntry_eq_zero Γ C.pairing (mul_mem_idemGraded Γ (hb k) (ha l)) ?_
    rw [operatorEntry_mul_of_mem Γ _ _ (ha l), ha', hb', ← Piece.mul_apply, d.proj_mul_incl k l h]
    rfl
  have hR : ∀ k, pieceIdem Γ hΓ (R (d.index k)) * b k = b k := fun k => by
    refine eq_of_operatorEntry_eq Γ (by ring) (mul_mem_idemGraded Γ (pieceIdem_mem Γ hΓ _) (hb k))
      (hb k) ?_
    rw [operatorEntry_mul_of_mem Γ _ _ (hb k), hb', operatorEntry_pieceIdem]
    exact (Piece.mem_corner_iff.1 (d.proj_mem k)).2.1
  have hab : ∀ k, a k * b k ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing (pieceSeq P)
      (pieceSeq P) 0 := fun k => by
    have h := mul_mem_idemGraded Γ (ha k) (hb k)
    ring_nf at h
    exact h
  have hsum : ∑ k, a k * b k = pieceIdem Γ hΓ P := by
    refine eq_of_operatorEntry_eq Γ rfl (sum_mem fun k _ => hab k) (pieceIdem_mem Γ hΓ P) ?_
    rw [map_sum, operatorEntry_pieceIdem]
    have h := congrFun (congrFun d.sum_incl_mul_proj ()) ()
    rw [Matrix.sum_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    rw [operatorEntry_mul_of_mem Γ _ _ (hb k), ha', hb', Piece.mul_apply]
  have hdeg : ∀ k, psi _ ν (a k * b k) ∈ grading C.pairing (orientedDatum (k := ℝ) Γ) ν 0 :=
    fun k => psi_mem_grading _ _ Fact.out (hab k).2
  have hidem : ∀ k, psi _ ν (a k * b k) * psi _ ν (a k * b k) = psi _ ν (a k * b k) := fun k => by
    rw [← psi_mul, mul_assoc, ← mul_assoc (b k), hba, hR]
  have horth : ∀ k l, k ≠ l → psi _ ν (a k * b k) * psi _ ν (a l * b l) = 0 := fun k l h => by
    rw [← psi_mul, mul_assoc, ← mul_assoc (b l), hbl l k (Ne.symm h), zero_mul, mul_zero, map_zero]
  have hs : ∑ k, psi _ ν (a k * b k) = psi _ ν (pieceIdem Γ hΓ P) := by
    rw [← map_sum, hsum]
  have h1 : psi _ ν (pieceIdem Γ hΓ P) * psi _ ν (pieceIdem Γ hΓ P) =
      psi _ ν (pieceIdem Γ hΓ P) := by rw [← psi_mul, pieceIdem_mul_self]
  have h2 : psi _ ν (pieceIdem Γ hΓ P) ∈ grading C.pairing (orientedDatum (k := ℝ) Γ) ν 0 :=
    psi_mem_grading _ _ Fact.out (pieceIdem_mem Γ hΓ P).2
  have key := ofIdem_single_sum (𝒜 := grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
    (fun k => psi _ ν (a k * b k)) hidem horth hdeg P.shift Finset.univ
    (by rw [hs, h1]) (by rw [hs]; exact h2)
  refine (ofIdem_single_congr hs.symm h1 h2 _ _ _).trans
    (key.trans (Finset.sum_congr rfl fun k _ => ?_))
  refine Eq.trans ?_ (T_smul_ofIdem (d.shift k)
    (Datum.single (psi _ ν (pieceIdem Γ hΓ (R (d.index k))))
      (by rw [← psi_mul, pieceIdem_mul_self])
      (psi_mem_grading _ _ Fact.out (pieceIdem_mem Γ hΓ _).2) (R (d.index k)).shift)).symm
  refine ofIdem_eq_of_equivalent ⟨Matrix.of fun _ _ => psi _ ν (b k),
    Matrix.of fun _ _ => psi _ ν (a k), fun _ _ => ?_, fun _ _ => ?_, Matrix.ext fun _ _ => ?_,
    Matrix.ext fun _ _ => ?_⟩
  · have h := psi_mem_grading _ _ (Fact.out (p := ∀ i j, C.pairing i j = C.pairing j i)) (hb k).2
    rwa [show -d.shift k + P.shift - (R (d.index k)).shift =
      P.shift - ((R (d.index k)).shift + d.shift k) by ring] at h
  · have h := psi_mem_grading _ _ (Fact.out (p := ∀ i j, C.pairing i j = C.pairing j i)) (ha k).2
    rwa [add_comm (d.shift k)] at h
  · rw [Matrix.mul_apply, Fintype.sum_unique]
    exact (psi_mul _ _ _).symm
  · rw [Matrix.mul_apply, Fintype.sum_unique]
    exact (psi_mul _ _ _).symm.trans (congrArg _ (hba k))

omit [Fintype I] [LinearOrder I] in
/-- The idempotent of a divided power sequence lies between the idempotents of one sequence. -/
theorem exists_seq_divIdem (Q : I → I → MvPolynomial (Fin 2) ℝ) (w : List (I × ℕ)) :
    ∃ s : Seq (divContent w), idem Q s * divIdem Q w * idem Q s = divIdem Q w := by
  induction w with
  | nil =>
    obtain ⟨s⟩ := Seq.nonempty (divContent ([] : List (I × ℕ)))
    have h : idem Q s = 1 :=
      idem_eq_one_of_forall_eq Q (fun x hx => absurd hx (Multiset.notMem_zero x)) s
    exact ⟨s, by rw [h, one_mul, mul_one]⟩
  | cons p w ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t⟩ := Seq.nonempty (p.2 • ({p.1} : Multiset I))
    have hmem : ∀ x ∈ p.2 • ({p.1} : Multiset I), x = p.1 := fun x hx =>
      Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hx)
    have ht : idem Q t = 1 :=
      idem_eq_one_of_forall_eq Q (fun x hx y hy => (hmem x hx).trans (hmem y hy).symm) t
    refine ⟨t.append s, ?_⟩
    change idem Q (t.append s) * KLRAlgebra.juxt Q (p.2 • ({p.1} : Multiset I)) (divContent w)
      (nilIdem Q p.1 p.2 ⊗ₜ[ℝ] divIdem Q w) * idem Q (t.append s) =
        KLRAlgebra.juxt Q (p.2 • ({p.1} : Multiset I)) (divContent w)
          (nilIdem Q p.1 p.2 ⊗ₜ[ℝ] divIdem Q w)
    rw [← juxt_idem_tmul_idem, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ht, one_mul, mul_one, hs]

variable [Fact (∀ i, C.pairing i i = 2)]

variable (L) in
/-- The class of a divided power sequence is that of a piece. -/
theorem exists_pieceClass_eq (w : List (I × ℕ)) :
    ∃ P : Piece (L.wordHoms (seqWeight (divContent w))),
      K0.divClass C.pairing (orientedDatum (k := ℝ) Γ) w =
        DirectSum.of _ _ (pieceClass Γ hΓ P) := by
  obtain ⟨s, hs⟩ := exists_seq_divIdem (orientedDatum (k := ℝ) Γ) w
  have hmem : divIdem _ w ∈ idemGraded (orientedDatum (k := ℝ) Γ) C.pairing s s 0 :=
    ⟨hs, divIdem_mem_grading _ _ w⟩
  let P : Piece (L.wordHoms (seqWeight (divContent w))) :=
    { obj := seqWord s
      shift := -divShift w
      idem := operatorEntry Γ s s (divIdem _ w)
      idem_mem := operatorEntry_mem_gradedOperators Γ C hΓ L.pairing_self C.pairing
        (fun _ _ => rfl) hmem.2 s s
      idem_mul_idem := by
        rw [← operatorEntry_mul_of_mem Γ s s hmem, divIdem_mul_self] }
  have hP : pieceSeq P = s := seqWordEquiv.symm_apply_apply s
  have h1 := pieceIdem_mem Γ hΓ P
  have h2 := operatorEntry_pieceIdem Γ hΓ P
  rw [hP] at h1 h2
  have h3 : pieceIdem Γ hΓ P = divIdem _ w := eq_of_operatorEntry_eq Γ rfl h1 hmem h2
  exact ⟨P, congrArg _ (ofMatrix_congr rfl (by rw [h3]) _ _ _ _)⟩

/-- The Laurent polynomials as rational functions. -/
def toRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  (laurentSubalgebra ℤ ℚ).val.toRingHom.comp laurentEquiv.toRingHom

theorem toRatFunc_injective : Function.Injective toRatFunc :=
  Subtype.coe_injective.comp laurentEquiv.injective

theorem toRatFunc_T (n : ℤ) : toRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc ℚ) ^ n :=
  coe_laurentEquiv_T n

variable (X : Indecomposables L)

/-- The indecomposable pieces, with their weights as multisets. -/
def summandEquiv : ((ν : Multiset I) × X.Index (seqWeight ν)) ≃ X.Summands :=
  Equiv.sigmaCongrLeft (Equiv.ofBijective seqWeight ⟨seqWeight_injective, seqWeight_surjective⟩)

omit [Fact (∀ i j, C.pairing i j = C.pairing j i)] [Fact (∀ i, C.pairing i i = 2)] in
theorem summandEquiv_mk (i : X.Index (seqWeight ν)) :
    summandEquiv X ⟨ν, i⟩ = ⟨seqWeight ν, i⟩ := rfl

/-- The class of an indecomposable piece. -/
def indexClass (a : (ν : Multiset I) × X.Index (seqWeight ν)) :
    ⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν :=
  DirectSum.of _ a.1 (pieceClass Γ hΓ (X.piece _ a.2))

/-- The classes of the indecomposable pieces span the Grothendieck ring. -/
theorem span_indexClass :
    Submodule.span ℤ[T;T⁻¹] (Set.range (indexClass Γ hΓ X)) = ⊤ := by
  rw [eq_top_iff, ← K0.span_divClass, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨P, hP⟩ := exists_pieceClass_eq Γ L hΓ w
  obtain ⟨d⟩ := X.nonempty_decomposition P
  rw [hP, pieceClass_eq_sum_smul Γ hΓ (R := X.piece _) d, map_sum]
  refine sum_mem fun k _ => ?_
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, d.index k⟩, rfl⟩)

omit [Fact (∀ i, C.pairing i i = 2)] in
/-- The classes of the indecomposable pieces are linearly independent. -/
theorem linearIndependent_indexClass :
    LinearIndependent ℤ[T;T⁻¹] (indexClass Γ hΓ X) := by
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_of_pos C.pairing (orientedDatum (k := ℝ) Γ)
    fun i => by rw [L.pairing_self]; exact two_pos
  let x : (((ν : Multiset I) × X.Index (seqWeight ν)) →₀ ℤ[T;T⁻¹]) → X.Summands →₀ RatFunc ℚ :=
    fun l => (l.mapRange toRatFunc (map_zero _)).mapDomain (summandEquiv X)
  have key : ∀ a l, bilinExtend (fun a b => HahnSeries.ofPowerSeries ℤ ℚ (X.pairing a b))
      (Finsupp.single (summandEquiv X a) 1) (x l) =
        HahnSeries.mapRingHom (Int.castRingHom ℚ) (B (Finsupp.linearCombination _
          (indexClass Γ hΓ X) l) (K0.bar C.pairing (orientedDatum Γ) (indexClass Γ hΓ X a))) := by
    intro a l
    induction l using Finsupp.induction_linear with
    | zero => simp [x]
    | add l l' h h' =>
      have hx : x (l + l') = x l + x l' := by
        simp only [x]
        rw [Finsupp.mapRange_add (fun _ _ => map_add _ _ _), Finsupp.mapDomain_add]
      rw [hx, map_add, map_add, map_add, AddMonoidHom.add_apply, map_add, h, h']
    | single b r =>
      obtain ⟨ν, i⟩ := a
      obtain ⟨μ, j⟩ := b
      have h := pairing_eq Γ hΓ hB X i j
      simp only [x]
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, bilinExtend_single, one_mul,
        Finsupp.linearCombination_single, (K0.IsGdimPairing.map_smul_expansion _ _ hB r _ _).1,
        Algebra.smul_def, summandEquiv_mk, summandEquiv_mk, h]
      rfl
  refine linearIndependent_iff.2 fun l hl => ?_
  have h0 : x l = 0 := by
    refine eq_zero_of_bilinExtend_self X.summandData.constantCoeff_eq_zero
      X.summandData.one_le_constantCoeff ?_
    have h1 : (bilinExtend fun a b => HahnSeries.ofPowerSeries ℤ ℚ (X.pairing a b)).flip (x l) =
        0 := by
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      have h2 := key ((summandEquiv X).symm a) l
      rw [Equiv.apply_symm_apply, hl, map_zero, AddMonoidHom.zero_apply, map_zero] at h2
      exact h2
    exact DFunLike.congr_fun h1 (x l)
  refine Finsupp.mapRange_injective toRatFunc (map_zero _) toRatFunc_injective ?_
  rw [Finsupp.mapRange_zero]
  exact Finsupp.mapDomain_injective (summandEquiv X).injective
    (h0.trans Finsupp.mapDomain_zero.symm)

/-- **The classes of the indecomposable pieces form a basis** of the Grothendieck ring over
`ℤ[q, q⁻¹]`. -/
def pieceBasis : Module.Basis X.Summands ℤ[T;T⁻¹]
    (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) :=
  (Module.Basis.mk (linearIndependent_indexClass Γ hΓ X) (span_indexClass Γ hΓ X).ge).reindex
    (summandEquiv X)

/-- The basis vector of an indecomposable piece is its class. -/
theorem pieceBasis_mk (i : X.Index (seqWeight ν)) :
    pieceBasis Γ hΓ X ⟨seqWeight ν, i⟩ = DirectSum.of _ ν (pieceClass Γ hΓ (X.piece _ i)) := by
  rw [pieceBasis, Module.Basis.reindex_apply, ← summandEquiv_mk, Equiv.symm_apply_apply,
    Module.Basis.mk_apply]
  rfl

/-- The coordinates of an element of the Grothendieck ring in the basis of the indecomposable
pieces, as rational functions. -/
def coordinates : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →+ X.Summands →₀ RatFunc ℚ :=
  (Finsupp.mapRange.addMonoidHom toRatFunc.toAddMonoidHom).comp
    (pieceBasis Γ hΓ X).repr.toLinearMap.toAddMonoidHom

theorem coordinates_apply (x : ⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν)
    (a : X.Summands) : coordinates Γ hΓ X x a = toRatFunc ((pieceBasis Γ hΓ X).repr x a) := rfl

theorem coordinates_smul (r : ℤ[T;T⁻¹]) (x : ⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) :
    coordinates Γ hΓ X (r • x) = toRatFunc r • coordinates Γ hΓ X x := by
  ext a
  rw [coordinates_apply, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, map_mul,
    smul_eq_mul, coordinates_apply]

theorem coordinates_pieceBasis (a : X.Summands) :
    coordinates Γ hΓ X (pieceBasis Γ hΓ X a) = Finsupp.single a 1 := by
  classical
  ext b
  rw [coordinates_apply, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- **The coordinates of the class of a piece** are the multiplicities of the indecomposable pieces
in it. -/
theorem coordinates_pieceClass (P : Piece (L.wordHoms (seqWeight ν))) :
    coordinates Γ hΓ X (DirectSum.of _ ν (pieceClass Γ hΓ P)) = X.pieceClass P := by
  obtain ⟨d⟩ := X.nonempty_decomposition P
  rw [X.pieceClass_eq_sum d, pieceClass_eq_sum_smul Γ hΓ (R := X.piece _) d, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], map_smul, DirectSum.lof_eq_of, coordinates_smul,
    ← pieceBasis_mk, coordinates_pieceBasis, toRatFunc_T, Finsupp.smul_single, smul_eq_mul, mul_one]

omit [Fact (∀ i, C.pairing i i = 2)] in
/-- The class of a word is that of its sequence. -/
theorem pieceClass_wordPiece (u : Seq ν) :
    pieceClass Γ hΓ (L.wordPiece (seqWord u)) =
      K0.idemClass C.pairing (orientedDatum (k := ℝ) Γ) u 0 := by
  have hP : pieceSeq (L.wordPiece (seqWord u)) = u := seqWordEquiv.symm_apply_apply u
  have h1 := pieceIdem_mem Γ hΓ (L.wordPiece (seqWord u))
  have h2 := operatorEntry_pieceIdem Γ hΓ (L.wordPiece (seqWord u))
  rw [hP] at h1 h2
  have h3 : pieceIdem Γ hΓ (L.wordPiece (seqWord u)) = idem _ u :=
    eq_of_operatorEntry_eq Γ rfl h1 ⟨by rw [idem_mul_idem, idem_mul_idem], idem_mem_grading _ _ _ u⟩
      (by rw [h2, operatorEntry_idem, if_pos ⟨rfl, rfl⟩])
  exact ofMatrix_congr rfl (by rw [h3, psi_idem]) _ _ _ _

/-- **The multiplicities of the indecomposable pieces in a word** are the coordinates of the class
of the projective module of the word, for every word. -/
theorem wordClass_eq (w : List I) :
    X.wordClass w = coordinates Γ hΓ X
      (K0.divClass C.pairing (orientedDatum (k := ℝ) Γ) (w.map fun i => (i, 1))) := by
  obtain ⟨u, hu, -⟩ := exists_divIdem_simpleWord (orientedDatum (k := ℝ) Γ) w
  have h := coordinates_pieceClass Γ hΓ X (L.wordPiece (seqWord u))
  rw [pieceClass_wordPiece, K0.of_idemClass _ _ w rfl u hu, ← X.wordClass_eq] at h
  refine Eq.trans ?_ h.symm
  exact congrArg X.wordClass hu.symm

section Words

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

omit [Fact (∀ i, C.pairing i i = 2)] [Fact (∀ i j, C.pairing i j = C.pairing j i)] in
/-- A linear map on vectors of multiplicities is determined by the words. -/
theorem linearMap_ext {f g : (X.Summands →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] M}
    (h : ∀ w, f (X.wordClass w) = g (X.wordClass w)) : f = g := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := X.summandData.toVector_bijective.2 v
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    rw [SummandData.toVector_mk]
    induction a using LusztigFree.induction_word with
    | hw w =>
      rw [SummandData.freeVector_word]
      exact h w
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha]

/-- A semilinear map on the Grothendieck ring that agrees on words with a linear map on vectors of
multiplicities agrees with it on the coordinates. -/
theorem eq_apply_coordinates (F : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →+ M)
    (hF : ∀ r x, F (r • x) = toRatFunc r • F x)
    (f : (X.Summands →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] M)
    (h : ∀ w : List I, F (K0.divClass C.pairing (orientedDatum (k := ℝ) Γ)
      (w.map fun i => (i, 1))) = f (X.wordClass w))
    (x : ⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) :
    F x = f (coordinates Γ hΓ X x) := by
  let g : (X.Summands →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] M :=
    Finsupp.linearCombination (RatFunc ℚ) fun a => F (pieceBasis Γ hΓ X a)
  have hg : ∀ x, F x = g (coordinates Γ hΓ X x) := fun x => by
    have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (pieceBasis Γ hΓ X)) := by
      rw [Module.Basis.span_eq]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [coordinates_pieceBasis, Finsupp.linearCombination_single, one_smul]
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul r x _ hx => rw [hF, coordinates_smul, map_smul, hx]
  have hgf : g = f := linearMap_ext X fun w => by rw [← h, hg, ← wordClass_eq]
  rw [hg, hgf]

end Words

/-- **Juxtaposition of multiplicities** is the product of classes. -/
theorem coordinates_mul (x y : ⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) :
    coordinates Γ hΓ X (x * y) =
      bilinExtend X.juxtClass (coordinates Γ hΓ X x) (coordinates Γ hΓ X y) := by
  have h1 : ∀ w : List I, coordinates Γ hΓ X (x * K0.divClass C.pairing
      (orientedDatum (k := ℝ) Γ) (w.map fun i => (i, 1))) =
        bilinExtend X.juxtClass (coordinates Γ hΓ X x) (X.wordClass w) := fun w => by
    let F : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →+ X.Summands →₀ RatFunc ℚ :=
      { toFun := fun x => coordinates Γ hΓ X (x * K0.divClass C.pairing
          (orientedDatum (k := ℝ) Γ) (w.map fun i => (i, 1)))
        map_zero' := by rw [zero_mul, map_zero]
        map_add' := fun x y => by rw [add_mul, map_add] }
    refine eq_apply_coordinates Γ hΓ X F (fun r x => ?_)
      ((bilinExtend X.juxtClass).flip (X.wordClass w)) (fun w' => ?_) x
    · exact (congrArg _ (smul_mul_assoc r x _)).trans (coordinates_smul Γ hΓ X r _)
    · have h := K0.divClass_append C.pairing (orientedDatum (k := ℝ) Γ)
        (w'.map fun i => (i, 1)) (w.map fun i => (i, 1))
      rw [← List.map_append] at h
      refine (congrArg (coordinates Γ hΓ X) h.symm).trans ?_
      rw [← wordClass_eq, X.wordClass_append]
      rfl
  let F : (⨁ ν, K₀ C.pairing (orientedDatum (k := ℝ) Γ) ν) →+ X.Summands →₀ RatFunc ℚ :=
    { toFun := fun y => coordinates Γ hΓ X (x * y)
      map_zero' := by rw [mul_zero, map_zero]
      map_add' := fun y z => by rw [mul_add, map_add] }
  exact eq_apply_coordinates Γ hΓ X F
    (fun r y => (congrArg _ (mul_smul_comm r x y)).trans (coordinates_smul Γ hΓ X r _)) _ h1 y

/-- **The multiplicities in a juxtaposition** of two indecomposable pieces are the coordinates of
the product of their classes that is induced by induction; every weight is `seqWeight ν` for one
multiset `ν`. -/
theorem juxtClass_eq {ν' : Multiset I} (i : X.Index (seqWeight ν)) (j : X.Index (seqWeight ν')) :
    X.juxtClass ⟨seqWeight ν, i⟩ ⟨seqWeight ν', j⟩ = coordinates Γ hΓ X (DirectSum.of _ (ν + ν')
      (K0.ind C.pairing (orientedDatum (k := ℝ) Γ) ν ν' (pieceClass Γ hΓ (X.piece _ i))
        (pieceClass Γ hΓ (X.piece _ j)))) := by
  rw [← K0.of_mul_of, coordinates_mul, ← pieceBasis_mk, ← pieceBasis_mk, coordinates_pieceBasis,
    coordinates_pieceBasis, bilinExtend_single, one_mul, one_smul]

end Published3.Links.PieceBasis

end
