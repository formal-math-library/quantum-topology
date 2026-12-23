/-
The operators between words are the elements of the Khovanov–Lauda–Rouquier algebras.
-/
import Canon.Lemmas.Links3.Proofs.KLR.ParabolicInclusion
import Canon.Lemmas.Links3.Proofs.KLR.PieceComultiplication
import Canon.Lemmas.Links3.Proofs.KLR.ShuffleRestriction
import Canon.Lemmas.Links3.Proofs.KLR.SummandModule

/-!
# Words and pairs of words as idempotents

The proof that the structure constants of the canonical basis are positive works with operators on
polynomials between words and between pairs of words.  For a quiver whose arrows are counted by the
Cartan datum, the operators between the words of a weight are the elements of the
Khovanov–Lauda–Rouquier algebra `R(ν)` of the quiver between the idempotents of the words, and those
between the pairs of words of two weights are the elements of `R(ν) ⊗ R(ν')`.  So the summands of
sums of shifted words are graded modules over `R(ν)`, and those of sums of shifted pairs of words
are graded modules over `R(ν) ⊗ R(ν')`.

## Main definitions

* `Published3.Links.WordModule.words`: the elements of `R(ν)`.
* `Published3.Links.WordModule.pairs`: the elements of `R(ν) ⊗ R(ν')`.
-/

open CategoryTheory KLRAlgebra QuantumGroup QuantumGroup.PositivityRoute
open Published3.Links.OperatorJuxtaposition Published3.Links.ShuffleRestriction
open Published3.Links.SummandModule
open scoped TensorProduct

noncomputable section

universe w

namespace Published3.Links.WordModule

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) {C : CartanDatum I}
  (L : OperatorLaws C) {ρ : Multiset I} {μ : I → ℕ}

/-- The sequence of a word. -/
def wordSeq (h : seqWeight ρ = μ) (u : Word μ) : Seq ρ :=
  seqWordEquiv.symm ⟨u.1, fun x => (u.2 x).trans (congrFun h x).symm⟩

theorem seqWord_wordSeq (h : seqWeight ρ = μ) (u : Word μ) : (seqWord (wordSeq h u)).1 = u.1 :=
  congrArg Subtype.val (seqWordEquiv.apply_symm_apply
    ⟨u.1, fun x => (u.2 x).trans (congrFun h x).symm⟩)

/-- Polynomials in the levels of equal weights. -/
def levelPol (h : seqWeight ρ = μ) : Pol (seqWeight ρ) ≃ₐ[ℝ] Pol μ :=
  MvPolynomial.renameEquiv ℝ (Equiv.sigmaCongrRight fun x => finCongr (congrFun h x))

/-- The operator of a product with the idempotent `m` between the factors. -/
theorem operatorEntry_mul_of_idem_mul {m : Seq ρ} {b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ρ}
    (hb : idem _ m * b = b) (j i : Seq ρ) (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ρ) :
    operatorEntry Γ j i (a * b) = operatorEntry Γ j m a * operatorEntry Γ m i b := by
  rw [operatorEntry_mul]
  refine Finset.sum_eq_single m (fun n _ hn => ?_) fun h => absurd (Finset.mem_univ m) h
  rw [← hb, operatorEntry_mul, Finset.sum_eq_zero fun l _ => ?_, mul_zero]
  rw [operatorEntry_idem, if_neg fun h => hn h.1, zero_mul]

/-- The operator of an element of `R(ν)` between two words: that of the flipped diagrams. -/
def wordOperator (h : seqWeight ρ = μ) (u v : Word μ) :
    KLRAlgebra (orientedDatum (k := ℝ) Γ) ρ →ₗ[ℝ] Module.End ℝ (Pol μ) :=
  (levelPol h).toLinearEquiv.conj.toLinearMap ∘ₗ
    operatorEntry Γ (wordSeq h v) (wordSeq h u) ∘ₗ psi _ ρ

theorem wordOperator_apply (h : seqWeight ρ = μ) (u v : Word μ)
    (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ρ) :
    wordOperator Γ h u v a = (levelPol h).toLinearEquiv.conj
      (operatorEntry Γ (wordSeq h v) (wordSeq h u) (psi _ ρ a)) := rfl

variable (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))]

/-- **The operators between words are the elements of `R(ν)`** between the idempotents of their
sequences; a diagram acts by the operator of the flipped diagram. -/
def words (h : seqWeight ρ = μ) :
    Realisation (L.wordHoms μ) (grading C.pairing (orientedDatum (k := ℝ) Γ) ρ) where
  idem u := idem _ (wordSeq h u)
  operator := wordOperator Γ h
  operator_mul {u v w a} b ha := by
    have h1 := operatorEntry_mul_of_idem_mul Γ (m := wordSeq h v) (b := psi _ ρ a)
      (by rw [← psi_idem, ← psi_mul, ha]) (wordSeq h w) (wordSeq h u) (psi _ ρ b)
    rw [wordOperator_apply, psi_mul, h1]
    exact LinearEquiv.conj_comp _ _ _
  operator_mem {u v N a} ha := (conj_mem_gradedOperators_iff C h (seqWord_wordSeq h u)
    (seqWord_wordSeq h v)).2 (operatorEntry_mem_gradedOperators Γ C hΓ L.pairing_self C.pairing
      (fun _ _ => rfl) (psi_mem_grading _ _ C.symm ha) _ _)
  exists_element {u v N f} hf := by
    obtain ⟨f, rfl⟩ := (levelPol h).toLinearEquiv.conj.surjective f
    obtain ⟨⟨a, ha⟩, rfl⟩ := (range_operatorEntry Γ C.pairing C hΓ L.pairing_self
      (fun _ _ => rfl) _ _ N).ge ((conj_mem_gradedOperators_iff C h (seqWord_wordSeq h u)
        (seqWord_wordSeq h v)).1 hf)
    obtain ⟨h1, h2⟩ := PieceClass.idem_mul_eq_of_mem Γ ha
    refine ⟨psi _ ρ a, psi_mem_grading _ _ C.symm ha.2, ?_, ?_, ?_⟩
    · rw [← psi_idem, ← psi_mul, h2]
    · rw [← psi_idem, ← psi_mul, h1]
    · rw [wordOperator_apply, psi_psi]
      rfl
  eq_zero {u v a} ha ha' h0 := by
    rw [wordOperator_apply, LinearEquiv.map_eq_zero_iff] at h0
    have h1 := (ParabolicInclusion.idem_mul_mul_idem_eq_zero_iff _ _).2 h0
    rw [← psi_idem _ (wordSeq h v), ← psi_mul, ha', ← psi_idem, ← psi_mul, ha] at h1
    rw [← psi_psi _ a, h1, map_zero]

section Injective

universe u v

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
  {ν ν' : Multiset I} {i : Seq ν} {j : Seq ν'}
include c hpos hQ

/-- Two diagrams side by side are independent of each other. -/
theorem eq_zero_of_juxt_eq_zero {z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'}
    (hz : z * (idem Q i ⊗ₜ[k] idem Q j) = z) (h : KLRAlgebra.juxt Q ν ν' z = 0) : z = 0 := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (Multiset.card (ν + ν'))))) (n := Multiset.card ν)
    (by simp)
  obtain ⟨s, -, -⟩ := KLR.Shuffle.existsUnique_positions i j hS
  have h1 := (KLR.Shuffle.existsUnique_finsum_juxt_mul_diagram c Q hpos hQ
    (mul_zero (splitIdem Q ν ν'))).unique (y₁ := Pi.single ⟨i, j, s⟩ z) (y₂ := 0)
    ⟨fun t => ?_, ?_⟩ ⟨fun t => zero_mul _, by simp⟩
  · have h2 := congrFun h1 ⟨i, j, s⟩
    rwa [Pi.single_eq_same] at h2
  · by_cases ht : t = ⟨i, j, s⟩
    · subst ht
      rw [Pi.single_eq_same, hz]
    · rw [Pi.single_eq_of_ne ht, zero_mul]
  · refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
    by_cases ht : t = ⟨i, j, s⟩
    · subst ht
      rw [Pi.single_eq_same, h, zero_mul]
    · rw [Pi.single_eq_of_ne ht, map_zero, zero_mul]

end Injective

variable {ν ν' : Multiset I}

/-- The sequence of a concatenation of words. -/
theorem wordSeq_appendWord (x : Word (seqWeight ν)) (y : Word (seqWeight ν')) :
    wordSeq (seqWeight_add ν ν') (appendWord _ _ x y) =
      (wordSeq rfl x).append (wordSeq rfl y) := by
  refine seqWordEquiv.injective (Subtype.ext ((seqWord_wordSeq _ _).trans ?_))
  refine Eq.trans ?_ (Seq.ofFn_append (wordSeq rfl x) (wordSeq rfl y)).symm
  exact congrArg₂ _ (seqWord_wordSeq rfl x).symm (seqWord_wordSeq rfl y).symm

/-- The operator of two diagrams side by side between two pairs of words. -/
def pairOperator (p q : Word (seqWeight ν) × Word (seqWeight ν')) :
    KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν' →ₗ[ℝ]
      Module.End ℝ (Pol (seqWeight ν + seqWeight ν')) :=
  wordOperator Γ (seqWeight_add ν ν') (appendWord _ _ p.1 p.2) (appendWord _ _ q.1 q.2) ∘ₗ
    ((KLRAlgebra.juxt (orientedDatum (k := ℝ) Γ) ν ν') : _ →ₗ[ℝ] _)

theorem pairOperator_apply (p q : Word (seqWeight ν) × Word (seqWeight ν'))
    (z : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν') :
    pairOperator Γ p q z = wordOperator Γ (seqWeight_add ν ν') (appendWord _ _ p.1 p.2)
      (appendWord _ _ q.1 q.2) (KLRAlgebra.juxt _ ν ν' z) := rfl

/-- The flipped diagrams side by side. -/
theorem pairOperator_eq_pairOp (p q : Word (seqWeight ν) × Word (seqWeight ν'))
    (z : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν') :
    pairOperator Γ p q z = pairOp Γ (wordSeq rfl q.1) (wordSeq rfl p.1) (wordSeq rfl q.2)
      (wordSeq rfl p.2) (flipPair _ z) := by
  rw [pairOperator_apply, wordOperator_apply, psi_juxt_eq, wordSeq_appendWord, wordSeq_appendWord]
  rfl

include hΓ in
omit [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] in
/-- The homomorphisms between pairs of words. -/
theorem pairHoms_eq_map (p q : Word (seqWeight ν) × Word (seqWeight ν')) (N : ℤ) :
    (L.pairHoms (seqWeight ν) (seqWeight ν')).hom p q N =
      (Submodule.tensorGrading (grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
        (grading C.pairing (orientedDatum Γ) ν') N).map (pairOp Γ (wordSeq rfl q.1)
          (wordSeq rfl p.1) (wordSeq rfl q.2) (wordSeq rfl p.2)) := by
  have h : ∀ {ν : Multiset I} (x : Word (seqWeight ν)), seqWord (wordSeq rfl x) = x :=
    fun x => Subtype.ext (seqWord_wordSeq rfl x)
  have h1 := pairHoms_eq Γ C hΓ L.pairing_self L (wordSeq rfl q.1) (wordSeq rfl p.1)
    (wordSeq rfl q.2) (wordSeq rfl p.2) N
  rw [h, h, h, h] at h1
  exact h1

omit [Fintype I] [LinearOrder I] [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] in
/-- The flip of pairs of diagrams keeps the degree. -/
theorem flipPair_mem_tensorGrading {N : ℤ}
    {z : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν'}
    (hz : z ∈ Submodule.tensorGrading (grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
      (grading C.pairing (orientedDatum Γ) ν') N) :
    flipPair _ z ∈ Submodule.tensorGrading (grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
      (grading C.pairing (orientedDatum Γ) ν') N :=
  Submodule.tensorGrading_induction (p := fun z => flipPair _ z ∈ Submodule.tensorGrading
      (grading C.pairing (orientedDatum (k := ℝ) Γ) ν) (grading C.pairing (orientedDatum Γ) ν') N)
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ h _ hv _ hw => by
      subst h
      exact Submodule.tmul_mem_tensorGrading (psi_mem_grading _ _ C.symm hv)
        (psi_mem_grading _ _ C.symm hw))
    (fun _ _ h h' => by rw [map_add]; exact add_mem h h')
    (fun _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ _ h) hz

/-- The idempotent of a pair of words. -/
def pairIdem (p : Word (seqWeight ν) × Word (seqWeight ν')) :
    KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν' :=
  idem _ (wordSeq rfl p.1) ⊗ₜ idem _ (wordSeq rfl p.2)

theorem juxt_pairIdem (p : Word (seqWeight ν) × Word (seqWeight ν')) :
    KLRAlgebra.juxt _ ν ν' (pairIdem Γ p) =
      (words Γ L hΓ (seqWeight_add ν ν')).idem (appendWord _ _ p.1 p.2) := by
  rw [pairIdem, juxt_idem_tmul_idem, ← wordSeq_appendWord]
  rfl

theorem pairIdem_mul_self (p : Word (seqWeight ν) × Word (seqWeight ν')) :
    pairIdem Γ p * pairIdem Γ p = pairIdem Γ p := by
  rw [pairIdem, Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem, idem_mul_idem]

theorem flipPair_pairIdem (p : Word (seqWeight ν) × Word (seqWeight ν')) :
    flipPair _ (pairIdem Γ p) = pairIdem Γ p := by
  rw [pairIdem, flipPair, TensorProduct.map_tmul, psi_idem, psi_idem]

omit [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] in
theorem pairIdem_mem (p : Word (seqWeight ν) × Word (seqWeight ν')) : pairIdem Γ p ∈
    Submodule.tensorGrading (grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
      (grading C.pairing (orientedDatum Γ) ν') 0 := by
  have h := Submodule.tmul_mem_tensorGrading
    (idem_mem_grading C.pairing (orientedDatum (k := ℝ) Γ) ν (wordSeq rfl p.1))
    (idem_mem_grading C.pairing (orientedDatum (k := ℝ) Γ) ν' (wordSeq rfl p.2))
  rwa [zero_add] at h

/-- The idempotents of the pairs of words have the sum one. -/
theorem sum_pairIdem : ∑ q : Seq ν × Seq ν', pairIdem Γ (seqWord q.1, seqWord q.2) = 1 := by
  have h : ∀ {ν : Multiset I} (i : Seq ν), wordSeq rfl (seqWord i) = i :=
    seqWordEquiv.symm_apply_apply
  simp only [Fintype.sum_prod_type, pairIdem, h]
  simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_idem]
  rfl

/-- **The operators between pairs of words are the elements of `R(ν) ⊗ R(ν')`** between the
idempotents of the pairs of sequences. -/
def pairs : Realisation (L.pairHoms (seqWeight ν) (seqWeight ν'))
    (Submodule.tensorGrading (grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
      (grading C.pairing (orientedDatum Γ) ν')) where
  idem := pairIdem Γ
  operator := pairOperator Γ
  operator_mul {p q r a} b ha := by
    rw [pairOperator_apply, map_mul]
    refine (words Γ L hΓ (seqWeight_add ν ν')).operator_mul _ ?_
    rw [← juxt_pairIdem, ← map_mul, ha]
  operator_mem {p q N a} ha := by
    rw [pairHoms_eq_map Γ L hΓ, pairOperator_eq_pairOp]
    exact ⟨_, flipPair_mem_tensorGrading Γ ha, rfl⟩
  exists_element {p q N f} hf := by
    rw [pairHoms_eq_map Γ L hΓ] at hf
    obtain ⟨z, hz, rfl⟩ := hf
    refine ⟨pairIdem Γ p * flipPair _ z * pairIdem Γ q, ?_, ?_, ?_, ?_⟩
    · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (pairIdem_mem Γ p)
        (flipPair_mem_tensorGrading Γ hz)) (pairIdem_mem Γ q)
      rwa [zero_add, add_zero] at h
    · rw [← mul_assoc, ← mul_assoc, pairIdem_mul_self]
    · rw [mul_assoc, pairIdem_mul_self]
    · rw [pairOperator_eq_pairOp, flipPair_mul, flipPair_mul, flipPair_flipPair,
        flipPair_pairIdem, flipPair_pairIdem, ← mul_assoc]
      exact pairOp_idem_mul_mul_idem Γ _ _ _ _ z
  eq_zero {p q a} ha ha' h0 := by
    have h1 := (words Γ L hΓ (seqWeight_add ν ν')).eq_zero (u := appendWord _ _ p.1 p.2)
      (v := appendWord _ _ q.1 q.2) (a := KLRAlgebra.juxt _ ν ν' a)
      (by rw [← juxt_pairIdem, ← map_mul, ha]) (by rw [← juxt_pairIdem, ← map_mul, ha']) h0
    exact eq_zero_of_juxt_eq_zero C.pairing _ (fun i => by rw [L.pairing_self]; exact two_pos)
      (PieceComultiplication.orientedDatum_ne_zero_and_symm Γ) ha' h1

end Published3.Links.WordModule

end
