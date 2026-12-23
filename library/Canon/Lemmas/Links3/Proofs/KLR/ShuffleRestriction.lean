import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.ParabolicWords
import Canon.Lemmas.KLR.Positivity.OrientedParameters
import Canon.Lemmas.KLR.Positivity.RealFrame
import Canon.Lemmas.KLR.RestrictionWord
import Canon.Lemmas.Links3.KLR.ShuffleDiagram
import Canon.Lemmas.Links3.Proofs.KLR.OperatorJuxtaposition
import Canon.Lemmas.Links3.Proofs.KLR.PieceClass
import Canon.Lemmas.QuantumGroup.Positivity.Objects.LawsProofs
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Restriction

/-!
# Shuffles and the restriction of a word

The proof that the structure constants are positive works with operators on polynomials. It
restricts the word of a sequence `u` to two weights along operators that form a basis. The diagrams
of the shuffles with the sequence `u`, flipped, act by such operators.

## Main definitions

* `Published3.Links.ShuffleRestriction.diagramOp`: the operator of the diagram of a shuffle.
* `Published3.Links.ShuffleRestriction.wordRestriction`: these operators are a restriction of a
  word.
-/

open KLRAlgebra QuantumGroup QuantumGroup.PositivityRoute
open Published3.KLR Published3.Links.OperatorJuxtaposition
open scoped TensorProduct

noncomputable section

universe u v w

namespace Published3.Links.ShuffleRestriction

section Flip

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν ν' : Multiset I}

/-- The flip of pairs of diagrams. -/
def flipPair : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₗ[k] KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' :=
  TensorProduct.map (psi Q ν) (psi Q ν')

theorem flipPair_flipPair (z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    flipPair Q (flipPair Q z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [flipPair, psi_psi]
  | add a b h h' => rw [map_add, map_add, h, h']

theorem flipPair_mul (z z' : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    flipPair Q (z * z') = flipPair Q z' * flipPair Q z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b h h' => rw [add_mul, map_add, h, h', map_add, mul_add]
  | tmul a b =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add a b h h' => rw [mul_add, map_add, h, h', map_add, add_mul]
    | tmul a b => simp [flipPair, psi_mul]

/-- The flip of two diagrams side by side. -/
theorem psi_juxt_eq (z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    psi Q (ν + ν') (KLRAlgebra.juxt Q ν ν' z) = KLRAlgebra.juxt Q ν ν' (flipPair Q z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact psi_juxt Q a b
  | add a b h h' => rw [map_add, map_add, h, h', map_add, map_add]

/-- A concatenation ends at a pair of sequences. -/
theorem idem_append_mul_splitIdem (i : Seq ν) (j : Seq ν') :
    idem Q (i.append j) * splitIdem Q ν ν' = idem Q (i.append j) := by
  rw [← psi_idem, ← psi_splitIdem, ← psi_mul, splitIdem_mul_idem_append]

/-- Two diagrams side by side between pairs of sequences. -/
theorem juxt_idem_mul_mul_idem (i i₀ : Seq ν) (j j₀ : Seq ν')
    (z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    KLRAlgebra.juxt Q ν ν' ((idem Q i ⊗ₜ idem Q j) * z * (idem Q i₀ ⊗ₜ idem Q j₀)) =
      idem Q (i.append j) * KLRAlgebra.juxt Q ν ν' z * idem Q (i₀.append j₀) := by
  rw [map_mul, map_mul, juxt_idem_tmul_idem, juxt_idem_tmul_idem]

/-- The shuffles with a given sequence. -/
abbrev ShufflesOf (s : Seq (ν + ν')) : Type u :=
  {p : (i : Seq ν) × (j : Seq ν') × KLR.Shuffle i j // p.2.2.seq = s}

/-- The shuffles with a given sequence are its markings. -/
def shufflesOfEquiv (s : Seq (ν + ν')) :
    ShufflesOf s ≃ {t : Fin (Multiset.card (ν + ν')) → Bool // s.IsMarking t} where
  toFun p := ⟨fun x => decide (x ∈ p.1.2.2.positions), by
    have h := p.1.2.2.isMarking
    rwa [p.2] at h⟩
  invFun t := ⟨⟨_, _, Shuffle.ofMarking t.2⟩, rfl⟩
  left_inv p := Subtype.ext (Shuffle.sigma_ext p.2.symm (by simp [Shuffle.ofMarking]))
  right_inv t := Subtype.ext (funext fun x => by simp [Shuffle.ofMarking])

instance (s : Seq (ν + ν')) : Finite (ShufflesOf s) := .of_equiv _ (shufflesOfEquiv s).symm

/-- The diagram of a shuffle, flipped. -/
def flipDiagram {s : Seq (ν + ν')} (p : ShufflesOf s) : KLRAlgebra Q (ν + ν') :=
  psi Q (ν + ν') (p.1.2.2.diagram Q)

/-- The flipped diagram begins at the concatenation. -/
theorem flipDiagram_mul_idem {s : Seq (ν + ν')} (p : ShufflesOf s) :
    flipDiagram Q p * idem Q (p.1.1.append p.1.2.1) = flipDiagram Q p := by
  rw [flipDiagram, ← psi_idem, ← psi_mul, Shuffle.idem_append_mul_diagram]

/-- The flipped diagram ends at the sequence of the shuffle. -/
theorem idem_mul_flipDiagram {s : Seq (ν + ν')} (p : ShufflesOf s) :
    idem Q s * flipDiagram Q p = flipDiagram Q p := by
  rw [flipDiagram, ← psi_idem, ← psi_mul, Shuffle.diagram, mul_assoc, p.2, idem_mul_idem]

/-- The flipped diagram has the degree of the shuffle. -/
theorem flipDiagram_mem_grading {c : I → I → ℤ} (hc : ∀ i j, c i j = c j i) {s : Seq (ν + ν')}
    (p : ShufflesOf s) : flipDiagram Q p ∈ grading c Q (ν + ν') (p.1.2.2.degree c) :=
  psi_mem_grading Q c hc (p.1.2.2.diagram_mem_grading Q c)

/-- Two diagrams side by side have the sum of the degrees. -/
theorem juxt_mem_grading_of_mem (c : I → I → ℤ) {z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'} {N : ℤ}
    (hz : z ∈ Submodule.tensorGrading (grading c Q ν) (grading c Q ν') N) :
    KLRAlgebra.juxt Q ν ν' z ∈ grading c Q (ν + ν') N :=
  Submodule.tensorGrading_induction (p := fun z => KLRAlgebra.juxt Q ν ν' z ∈ grading c Q _ N)
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ h _ hv _ hw => by subst h; exact juxt_mem_grading Q c hv hw)
    (fun _ _ h h' => by rw [map_add]; exact add_mem h h')
    (fun _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ _ h) hz

/-- The flip of a combination of the diagrams of the markings of a sequence. -/
theorem psi_sum_marking {s : Seq (ν + ν')} [Fintype (ShufflesOf s)]
    [Fintype {t : Fin (Multiset.card (ν + ν')) → Bool // s.IsMarking t}]
    (z : ShufflesOf s → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    psi Q (ν + ν') (∑ p, flipDiagram Q p * KLRAlgebra.juxt Q ν ν' (z p)) =
      ∑ t : {t : Fin (Multiset.card (ν + ν')) → Bool // s.IsMarking t},
        KLRAlgebra.juxt Q ν ν' (flipPair Q (z ((shufflesOfEquiv s).symm t))) *
          (tauWord Q (shuffleWord t.1) * idem Q s) := by
  rw [map_sum, ← (shufflesOfEquiv s).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [psi_mul, psi_juxt_eq, flipDiagram, psi_psi, Equiv.symm_apply_apply, p.1.2.2.diagram_eq, p.2]
  rfl

end Flip

section Free

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
  {ν ν' : Multiset I} {s : Seq (ν + ν')} [Fintype (ShufflesOf s)]
include c hpos hQ

/-- The flipped diagrams of shuffles generate. -/
theorem exists_sum_flipDiagram {a : KLRAlgebra Q (ν + ν')} (ha : idem Q s * a = a)
    (ha' : a * splitIdem Q ν ν' = a) : ∃ z : ShufflesOf s → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
      ∑ p, flipDiagram Q p * KLRAlgebra.juxt Q ν ν' (z p) = a := by
  have := Fintype.ofFinite {t : Fin (Multiset.card (ν + ν')) → Bool // s.IsMarking t}
  obtain ⟨x, -, hx⟩ := Shuffle.exists_sum_marking c Q hpos hQ (u := s) (y := psi Q _ a)
    (by rw [← psi_splitIdem, ← psi_mul, ha']) (by rw [← psi_idem, ← psi_mul, ha])
  refine ⟨fun p => flipPair Q (x (shufflesOfEquiv s p)), ?_⟩
  rw [← psi_psi Q (∑ p, _), psi_sum_marking]
  simp only [flipPair_flipPair, Equiv.apply_symm_apply]
  rw [hx, psi_psi]

/-- The flipped diagrams of shuffles are independent. -/
theorem eq_zero_of_sum_flipDiagram {z : ShufflesOf s → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'}
    (hz : ∀ p, (idem Q p.1.1 ⊗ₜ[k] idem Q p.1.2.1) * z p = z p)
    (h : ∑ p, flipDiagram Q p * KLRAlgebra.juxt Q ν ν' (z p) = 0) : z = 0 := by
  have := Fintype.ofFinite {t : Fin (Multiset.card (ν + ν')) → Bool // s.IsMarking t}
  have h1 := Shuffle.eq_zero_of_sum_marking c Q hpos hQ (u := s)
    (x := fun t => flipPair Q (z ((shufflesOfEquiv s).symm t))) (fun t => ?_)
    ((psi_sum_marking Q z).symm.trans (by rw [h, map_zero]))
  · funext p
    have h2 := congrArg (flipPair Q) (congrFun h1 (shufflesOfEquiv s p))
    simpa [flipPair_flipPair] using h2
  · have h2 : flipPair Q (idem Q (s.markedLeft _ t.2) ⊗ₜ[k] idem Q (s.markedRight _ t.2)) =
        idem Q (s.markedLeft _ t.2) ⊗ₜ[k] idem Q (s.markedRight _ t.2) := by
      simp [flipPair, psi_idem]
    rw [← h2, ← flipPair_mul]
    exact congrArg _ (hz ((shufflesOfEquiv s).symm t))

end Free

variable {I : Type} [LinearOrder I] {ν ν' : Multiset I}

/-- The word of a sequence whose content is a sum. -/
def sumWord (s : Seq (ν + ν')) : Word (seqWeight ν + seqWeight ν') :=
  ⟨(seqWord s).1, fun x => ((seqWord s).2 x).trans (Multiset.count_add x ν ν')⟩

section Terms

variable {s : Seq (ν + ν')}

/-- The positions of the second sequence of a shuffle. -/
def bits (p : ShufflesOf s) (x : Fin (Multiset.card (ν + ν'))) : Bool :=
  !decide (x ∈ p.1.2.2.positions)

omit [LinearOrder I] in
theorem bits_injective : Function.Injective (bits (s := s)) := fun p q h => by
  refine Subtype.ext (Shuffle.sigma_ext (p.2.trans q.2.symm) (Finset.ext fun x => ?_))
  simpa [bits] using congrFun h x

theorem selectLetters_bits_false (p : ShufflesOf s) :
    selectLetters s.1 (bits p) false = (seqWord p.1.1).1 := by
  obtain ⟨⟨i, j, s⟩, rfl⟩ := p
  have h := Seq.ofFn_markedLeft s.isMarking
  rw [s.markedLeft_eq] at h
  simpa [selectLetters, bits, seqWord] using h.symm

theorem selectLetters_bits_true (p : ShufflesOf s) :
    selectLetters s.1 (bits p) true = (seqWord p.1.2.1).1 := by
  obtain ⟨⟨i, j, s⟩, rfl⟩ := p
  have h := Seq.ofFn_markedRight s.isMarking
  rw [s.markedRight_eq] at h
  simpa [selectLetters, bits, seqWord] using h.symm

omit [LinearOrder I] in
theorem splitDegree_bits (C : CartanDatum I) (p : ShufflesOf s) :
    splitDegree C s.1 (bits p) = p.1.2.2.degree C.pairing := by
  obtain ⟨⟨i, j, s⟩, rfl⟩ := p
  rw [splitDegree, Shuffle.degree, ← Fintype.sum_prod_type', ← Finset.sum_filter,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp [bits, and_comm]

/-- The shuffles with a given sequence are the terms of the comultiplication of its word in the two
weights. -/
theorem terms_eq [Fintype I] (C : CartanDatum I) (s : Seq (ν + ν')) [Fintype (ShufflesOf s)] :
    (Finset.univ.val.map fun p : ShufflesOf s =>
      (((seqWord p.1.1).1, (seqWord p.1.2.1).1), p.1.2.2.degree C.pairing)) =
    (((splits C (sumWord s).1).filter fun t => decide (∀ i, t.1.1.count i = seqWeight ν i)) :
      Multiset ((List I × List I) × ℤ)) := by
  have key : ∀ G : (List I × List I) × ℤ → Multiset ((List I × List I) × ℤ),
      ∑ p : ShufflesOf s, G (((seqWord p.1.1).1, (seqWord p.1.2.1).1),
        p.1.2.2.degree C.pairing) =
      (((splits C (sumWord s).1).filter fun t =>
        decide (∀ i, t.1.1.count i = seqWeight ν i)).map G).sum := fun G => by
    rw [sum_map_filter_eq_sum_map_ite, show (sumWord s).1 = List.ofFn s.1 from rfl, sum_map_splits]
    refine Finset.sum_of_injOn bits bits_injective.injOn (fun _ _ => Finset.mem_univ _)
      (fun b _ hb => if_neg fun hb' => hb ?_) fun p _ => ?_
    · have ht : s.IsMarking fun x => !b x := by
        have hν : ((selectLetters s.1 b false : List I) : Multiset I) = ν :=
          Multiset.ext.2 fun x => (Multiset.coe_count _ _).trans (of_decide_eq_true hb' x)
        refine (Seq.isMarking_iff_coe_subword _ _).2 (Eq.trans ?_ hν)
        simp [selectLetters, LusztigFree.subword]
      exact ⟨(shufflesOfEquiv s).symm ⟨_, ht⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        funext fun x => (congrArg not (congrFun (congrArg Subtype.val
          ((shufflesOfEquiv s).apply_symm_apply ⟨_, ht⟩)) x)).trans (Bool.not_not _)⟩
    · rw [selectLetters_bits_false, selectLetters_bits_true, splitDegree_bits, if_pos]
      exact decide_eq_true (seqWord p.1.1).2
  have h := key fun s => {s}
  rw [Finset.sum_eq_multiset_sum] at h
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map _), Multiset.map_map]
  exact h.trans ((Multiset.sum_coe _).symm.trans
    ((congrArg Multiset.sum (Multiset.map_coe _ _).symm).trans (Multiset.sum_map_singleton _)))

end Terms

variable [Fintype I] {s : Seq (ν + ν')} (Γ : Quiver.{w} I)

/-- The operator of the diagram of a shuffle, flipped. -/
def diagramOp (p : ShufflesOf s) : Module.End ℝ (Pol (seqWeight ν + seqWeight ν')) :=
  (sumPol ν ν').toLinearEquiv.conj
    (operatorEntry Γ s (p.1.1.append p.1.2.1) (flipDiagram (orientedDatum Γ) p))

/-- The operators of the elements of `R(ν) ⊗ R(ν')`. -/
def pairOp (i i₀ : Seq ν) (j j₀ : Seq ν') :
    KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν' →ₗ[ℝ]
      Module.End ℝ (Pol (seqWeight ν + seqWeight ν')) :=
  (sumPol ν ν').toLinearEquiv.conj.toLinearMap ∘ₗ
    operatorEntry Γ (i.append j) (i₀.append j₀) ∘ₗ
      ((parabolicInclusion (orientedDatum (k := ℝ) Γ) ν ν') : _ →ₗ[ℝ] _)

/-- An element that begins at an idempotent has no entries elsewhere. -/
theorem operatorEntry_eq_zero_of_mul_idem {i m : Seq ν}
    {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν} (h : a * idem (orientedDatum Γ) i = a)
    (hm : m ≠ i) (j : Seq ν) : operatorEntry Γ j m a = 0 := by
  rw [← h, operatorEntry_mul]
  exact Finset.sum_eq_zero fun n _ => by
    rw [operatorEntry_idem, if_neg fun e => hm e.2, mul_zero]

/-- The entry between two idempotents. -/
theorem operatorEntry_idem_mul_mul_idem (j i : Seq ν)
    (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) :
    operatorEntry Γ j i (idem (orientedDatum Γ) j * a * idem (orientedDatum Γ) i) =
      operatorEntry Γ j i a := by
  rw [operatorEntry_mul, Finset.sum_eq_single i, operatorEntry_mul, Finset.sum_eq_single j,
    operatorEntry_idem, operatorEntry_idem, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, one_mul, mul_one]
  · exact fun m _ hm => by rw [operatorEntry_idem, if_neg fun e => hm e.2, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun m _ hm => by rw [operatorEntry_idem _ m, if_neg fun e => hm e.1, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The operator between pairs of sequences. -/
theorem pairOp_idem_mul_mul_idem (i i₀ : Seq ν) (j j₀ : Seq ν')
    (z : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν') :
    pairOp Γ i i₀ j j₀ ((idem (orientedDatum Γ) i ⊗ₜ idem (orientedDatum Γ) j) * z *
      (idem (orientedDatum Γ) i₀ ⊗ₜ idem (orientedDatum Γ) j₀)) = pairOp Γ i i₀ j j₀ z :=
  congrArg (sumPol ν ν').toLinearEquiv.conj
    ((congrArg _ (juxt_idem_mul_mul_idem _ i i₀ j j₀ z)).trans
      (operatorEntry_idem_mul_mul_idem Γ _ _ _))

/-- The operator of a combination of flipped diagrams of shuffles. -/
theorem sum_diagramOp_mul_pairOp [Fintype (ShufflesOf s)] (i₀ : Seq ν) (j₀ : Seq ν')
    (z : ShufflesOf s →
      KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν') :
    ∑ p, diagramOp Γ p * pairOp Γ p.1.1 i₀ p.1.2.1 j₀ (z p) =
      (sumPol ν ν').toLinearEquiv.conj (operatorEntry Γ s (i₀.append j₀)
        (∑ p, flipDiagram (orientedDatum Γ) p *
          KLRAlgebra.juxt (orientedDatum Γ) ν ν' (z p))) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [operatorEntry_mul, Finset.sum_eq_single (p.1.1.append p.1.2.1)
    (fun m _ hm => by
      rw [operatorEntry_eq_zero_of_mul_idem Γ (flipDiagram_mul_idem _ p) hm, zero_mul])
    fun h => absurd (Finset.mem_univ _) h]
  exact (LinearEquiv.conj_comp _ _ _).symm

/-- Equal weights have the same graded operators. -/
theorem conj_mem_gradedOperators_iff (C : CartanDatum I) {μ μ' : I → ℕ} (h : μ = μ')
    {v w : Word μ} {v' w' : Word μ'} (hv : v.1 = v'.1) (hw : w.1 = w'.1) {N : ℤ}
    {f : Module.End ℝ (Pol μ)} :
    (MvPolynomial.renameEquiv ℝ (Equiv.sigmaCongrRight fun x => finCongr (congrFun h x))
      : Pol μ ≃ₐ[ℝ] Pol μ').toLinearEquiv.conj f ∈ gradedOperators C μ' v' w' N ↔
      f ∈ gradedOperators C μ v w N := by
  subst h
  obtain rfl : v = v' := Subtype.ext hv
  obtain rfl : w = w' := Subtype.ext hw
  have h : (MvPolynomial.renameEquiv ℝ (Equiv.sigmaCongrRight fun x => finCongr (congrFun rfl x))
      : Pol μ ≃ₐ[ℝ] Pol μ) = .refl := AlgEquiv.ext MvPolynomial.rename_id_apply
  rw [h]
  rfl

/-- The graded operators of a sum. -/
theorem conj_sumPol_mem_iff (C : CartanDatum I) (i : Seq ν) (j : Seq ν') (s : Seq (ν + ν')) {N : ℤ}
    {f : Module.End ℝ (Pol (seqWeight (ν + ν')))} :
    (sumPol ν ν').toLinearEquiv.conj f ∈ gradedOperators C (seqWeight ν + seqWeight ν')
        (appendWord _ _ (seqWord i) (seqWord j)) (sumWord s) N ↔
      f ∈ gradedOperators C (seqWeight (ν + ν')) (seqWord (i.append j)) (seqWord s) N :=
  conj_mem_gradedOperators_iff C (seqWeight_add ν ν') (Seq.ofFn_append i j) rfl

variable (C : CartanDatum I) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  (hC : ∀ x, C.pairing x x = 2)
include hΓ hC

/-- The operator of a shuffle has the degree of the shuffle. -/
theorem diagramOp_mem (p : ShufflesOf s) :
    diagramOp Γ p ∈ gradedOperators C (seqWeight ν + seqWeight ν')
      (appendWord _ _ (seqWord p.1.1) (seqWord p.1.2.1)) (sumWord s)
        (p.1.2.2.degree C.pairing) :=
  (conj_sumPol_mem_iff C _ _ s).2 <| operatorEntry_mem_gradedOperators Γ C hΓ hC C.pairing
    (fun _ _ => rfl) (psi_mem_grading _ _ C.symm (p.1.2.2.diagram_mem_grading _ _)) _ _

/-- The entries of all elements are operators between words. -/
theorem operatorEntry_mem_operators (j i : Seq ν) (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) :
    operatorEntry Γ j i a ∈ operators C (seqWeight ν) (seqWord i) (seqWord j) := by
  have : Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ)) :=
    ⟨isHomogeneous_orientedDatum_pairing Γ C.pairing C hΓ hC fun _ _ => rfl⟩
  have ha : a ∈ ⨆ N, grading C.pairing (orientedDatum (k := ℝ) Γ) ν N := by
    rw [(DirectSum.Decomposition.isInternal _).submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | mem N a ha =>
    exact (operatorEntry_mem_gradedOperators Γ C hΓ hC C.pairing (fun _ _ => rfl) ha j i).1
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ h h' => rw [map_add]; exact add_mem h h'

/-- The operators of the elements of `R(ν) ⊗ R(ν')` are sums of juxtapositions. -/
theorem pairOp_mem_juxtOperators (i i₀ : Seq ν) (j j₀ : Seq ν')
    (z : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) ν') :
    pairOp Γ i i₀ j j₀ z ∈ juxtOperators C (seqWeight ν) (seqWeight ν') (seqWord i₀, seqWord j₀)
      (seqWord i, seqWord j) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a b =>
    rw [show pairOp Γ i i₀ j j₀ (a ⊗ₜ[ℝ] b) = _ from
      operatorEntry_parabolicInclusion Γ i i₀ j j₀ a b]
    exact Submodule.subset_span
      (Set.mem_image2_of_mem (operatorEntry_mem_operators Γ C hΓ hC i i₀ a)
        (operatorEntry_mem_operators Γ C hΓ hC j j₀ b))
  | add a b h h' => rw [map_add]; exact add_mem h h'

/-- The diagrams of the shuffles with a given sequence are a basis of the operators out of
juxtapositions over pairs of operators. -/
theorem existsUnique_sum_diagramOp [Fintype (ShufflesOf s)] (x : Word (seqWeight ν))
    (y : Word (seqWeight ν')) (N : ℤ) {f : Module.End ℝ (Pol (seqWeight ν + seqWeight ν'))}
    (hf : f ∈ gradedOperators C (seqWeight ν + seqWeight ν') (appendWord _ _ x y) (sumWord s) N) :
    ∃! F : ShufflesOf s → Module.End ℝ (Pol (seqWeight ν + seqWeight ν')),
      (∀ p, F p ∈ juxtHom C (seqWeight ν) (seqWeight ν') (x, y) (seqWord p.1.1, seqWord p.1.2.1)
        (N - p.1.2.2.degree C.pairing)) ∧ f = ∑ p, diagramOp Γ p * F p := by
  have hQ : ∀ c d, c ≠ d → orientedDatum (k := ℝ) Γ c d ≠ 0 ∧ orientedDatum (k := ℝ) Γ d c =
      MvPolynomial.rename (Equiv.swap 0 1) (orientedDatum Γ c d) := fun c d h =>
    ⟨by
      have : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
        sub_ne_zero.2 fun h => zero_ne_one (MvPolynomial.X_injective h)
      simp [orientedDatum, h, this], orientedDatum_swap Γ c d⟩
  have : Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ)) :=
    ⟨isHomogeneous_orientedDatum_pairing Γ C.pairing C hΓ hC fun _ _ => rfl⟩
  have hpos : ∀ i, 0 < C.pairing i i := fun i => by rw [hC]; exact two_pos
  obtain ⟨i₀, rfl⟩ := seqWordEquiv.surjective x
  obtain ⟨j₀, rfl⟩ := seqWordEquiv.surjective y
  refine existsUnique_of_exists_of_unique ?_ fun F F' hF hF' => ?_
  · obtain ⟨f, rfl⟩ := (sumPol ν ν').toLinearEquiv.conj.surjective f
    obtain ⟨⟨a, ha⟩, rfl⟩ := (range_operatorEntry Γ C.pairing C hΓ hC (fun _ _ => rfl) _ _ N).ge
      ((conj_sumPol_mem_iff C i₀ j₀ s).1 hf)
    obtain ⟨h1, h2⟩ := PieceClass.idem_mul_eq_of_mem Γ ha
    obtain ⟨z, rfl⟩ := exists_sum_flipDiagram C.pairing (orientedDatum Γ) hpos hQ h1
      (by rw [← h2, mul_assoc, idem_append_mul_splitIdem])
    have h := sum_diagramOp_mul_pairOp Γ i₀ j₀ z
    have hN : ∑ p, diagramOp Γ p * pairOp Γ p.1.1 i₀ p.1.2.1 j₀ (z p) ∈
        shiftMaps C _ (appendWord _ _ (seqWord i₀) (seqWord j₀)) (sumWord s) N := by
      rw [h]
      exact hf.2
    obtain ⟨Y, hY, hYz⟩ := exists_homogeneous_sum C hC (w := sumWord s)
      (v := (seqWord i₀, seqWord j₀))
      (u := fun p : ShufflesOf s => (seqWord p.1.1, seqWord p.1.2.1))
      (d := fun p => p.1.2.2.degree C.pairing) (ι := diagramOp Γ)
      (fun p => diagramOp_mem Γ C hΓ hC p) (N := N)
      (X := fun p => pairOp Γ p.1.1 i₀ p.1.2.1 j₀ (z p))
      (fun p => pairOp_mem_juxtOperators Γ C hΓ hC _ i₀ _ j₀ (z p)) hN
    exact ⟨Y, hY, h.symm.trans hYz⟩
  · have hD : ∀ p, ∃ z ∈ Submodule.tensorGrading (grading C.pairing (orientedDatum (k := ℝ) Γ) ν)
        (grading C.pairing (orientedDatum Γ) ν') (N - p.1.2.2.degree C.pairing),
          pairOp Γ p.1.1 i₀ p.1.2.1 j₀ z = F p - F' p := fun p =>
      (pairHoms_eq Γ C hΓ hC (operatorLaws C hC) p.1.1 i₀ p.1.2.1 j₀ _).le
        (sub_mem (hF.1 p) (hF'.1 p))
    choose z hz hzF using hD
    have h := sum_diagramOp_mul_pairOp Γ i₀ j₀ z
    simp only [hzF, mul_sub, Finset.sum_sub_distrib] at h
    rw [← hF.2, ← hF'.2, sub_self] at h
    set b := ∑ p, flipDiagram (orientedDatum Γ) p * KLRAlgebra.juxt (orientedDatum Γ) ν ν' (z p)
      with hb
    have hbN : b ∈ grading C.pairing (orientedDatum (k := ℝ) Γ) (ν + ν') N := by
      refine Submodule.sum_mem _ fun p _ => ?_
      have h3 := SetLike.mul_mem_graded
        (flipDiagram_mem_grading (c := C.pairing) (orientedDatum (k := ℝ) Γ) C.symm p)
        (juxt_mem_grading_of_mem _ _ (hz p))
      rwa [add_sub_cancel] at h3
    have hb0 : idem (orientedDatum Γ) s * b * idem _ (i₀.append j₀) = 0 := by
      refine eq_zero_of_operatorEntry_eq_zero Γ C.pairing (N := N) ⟨?_, ?_⟩
        ((operatorEntry_idem_mul_mul_idem Γ _ _ b).trans
          ((sumPol ν ν').toLinearEquiv.conj.injective (h.symm.trans (map_zero _).symm)))
      · rw [← mul_assoc, ← mul_assoc, idem_mul_idem, mul_assoc _ (idem _ (i₀.append j₀)),
          idem_mul_idem]
      · simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded
          (idem_mem_grading C.pairing _ _ s) hbN) (idem_mem_grading _ _ _ (i₀.append j₀))
    have h0 := eq_zero_of_sum_flipDiagram C.pairing (orientedDatum Γ) hpos hQ
      (z := fun p : ShufflesOf s => (idem (orientedDatum (k := ℝ) Γ) p.1.1 ⊗ₜ[ℝ]
        idem (orientedDatum Γ) p.1.2.1) * z p * (idem (orientedDatum Γ) i₀ ⊗ₜ idem _ j₀))
      (fun p => by
        rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem,
          idem_mul_idem]) (by
        rw [← hb0, hb, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [juxt_idem_mul_mul_idem, ← mul_assoc, ← mul_assoc, flipDiagram_mul_idem,
          ← mul_assoc (idem _ s), idem_mul_flipDiagram])
    funext p
    rw [← sub_eq_zero, ← hzF, ← pairOp_idem_mul_mul_idem, ← map_zero (pairOp Γ _ _ _ _)]
    exact congrArg _ (congrFun h0 p)

/-- For a quiver whose arrows are counted by the Cartan datum, **the shuffles with a given
sequence**, with the operators of their diagrams, are a restriction of the word of the sequence. -/
def wordRestriction (s : Seq (ν + ν')) :
    WordRestriction C (seqWeight ν) (seqWeight ν') (sumWord s) :=
  let _ := Fintype.ofFinite (ShufflesOf s)
  { Index := ShufflesOf s
    left := fun p => seqWord p.1.1
    right := fun p => seqWord p.1.2.1
    shift := fun p => p.1.2.2.degree C.pairing
    crossing := diagramOp Γ
    terms_eq := terms_eq C s
    crossing_mem := diagramOp_mem Γ C hΓ hC
    existsUnique := fun x y N _ hf => existsUnique_sum_diagramOp Γ C hΓ hC x y N hf }

end Published3.Links.ShuffleRestriction

end
