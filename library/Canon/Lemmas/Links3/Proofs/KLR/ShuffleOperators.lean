/-
The operators of the diagrams of shuffles are generators of the restriction of a word.
-/
import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.Positivity.OrientedParameters
import Canon.Lemmas.KLR.Positivity.RealFrame
import Canon.Lemmas.Links3.KLR.ShuffleDiagram
import Canon.Lemmas.Links3.Proofs.KLR.ParabolicInclusion
import Canon.Lemmas.Links3.Proofs.KLR.ShuffleDegree
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Restriction
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Restriction

/-!
# Diagrams of shuffles as operators

The proof that the structure constants are positive works with operators on polynomials between
words. It restricts a word of content `ν + ν'` along a system of generators of the operators from
concatenations to the word. The diagrams of the shuffles with this word, turned upside down, are
such generators.

## Main results

* `Published3.Links.ShuffleOperators.exists_restrictionBasis`: the diagrams are generators.
* `Published3.Links.ShuffleOperators.exists_wordRestriction`: the coefficients are unique.
-/

open KLRAlgebra MvPolynomial QuantumGroup QuantumGroup.PositivityRoute Published3.KLR

open scoped TensorProduct

noncomputable section

universe u v w

namespace Published3.Links.ShuffleOperators

section Flip

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν ν' : Multiset I}

variable (Q ν ν') in
/-- Two diagrams are turned upside down. -/
def flipPair : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₗ[k] KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' :=
  TensorProduct.map (psi Q ν) (psi Q ν')

theorem flipPair_flipPair (z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    flipPair Q ν ν' (flipPair Q ν ν' z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' h h' => rw [map_add, map_add, h, h']
  | tmul x y => rw [flipPair, TensorProduct.map_tmul, TensorProduct.map_tmul, psi_psi, psi_psi]

theorem flipPair_tmul_mul (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν')
    (z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    flipPair Q ν ν' ((x ⊗ₜ y) * z) = flipPair Q ν ν' z * (psi Q ν x ⊗ₜ psi Q ν' y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' h h' => rw [mul_add, map_add, h, h', map_add, add_mul]
  | tmul x' y' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, flipPair, TensorProduct.map_tmul,
      TensorProduct.map_tmul, psi_mul, psi_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Two diagrams side by side are turned upside down. -/
theorem psi_juxt_eq (z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    psi Q (ν + ν') (juxt Q ν ν' z) = juxt Q ν ν' (flipPair Q ν ν' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul x y => rw [psi_juxt, flipPair, TensorProduct.map_tmul]

variable (u : Seq (ν + ν'))

/-- The shuffles with a given sequence. -/
abbrev ShufflesOf : Type _ :=
  {s : (i : Seq ν) × (j : Seq ν') × Shuffle i j // s.2.2.seq = u}

/-- They are the markings of the sequence. -/
def markingEquiv :
    ShufflesOf u ≃ {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} where
  toFun s := ⟨fun x => decide (x ∈ s.1.2.2.positions), by
    obtain ⟨⟨i, j, s⟩, rfl⟩ := s
    exact s.isMarking⟩
  invFun t := ⟨⟨_, _, Shuffle.ofMarking t.2⟩, rfl⟩
  left_inv s := Subtype.ext (Shuffle.sigma_ext s.2.symm (by simp [Shuffle.ofMarking]))
  right_inv t := Subtype.ext (funext fun x => by simp [Shuffle.ofMarking])

instance : Finite (ShufflesOf u) :=
  .of_equiv _ (markingEquiv u).symm

variable {u}

/-- The flipped diagram of a shuffle has the two sequences at the bottom. -/
theorem psi_diagram_mul_idem (s : ShufflesOf u) :
    psi Q (ν + ν') (s.1.2.2.diagram Q) * idem Q (s.1.1.append s.1.2.1) =
      psi Q (ν + ν') (s.1.2.2.diagram Q) := by
  rw [← psi_idem, ← psi_mul, s.1.2.2.idem_append_mul_diagram]

/-- The flipped diagram of a shuffle has its sequence at the top. -/
theorem idem_mul_psi_diagram (s : ShufflesOf u) :
    idem Q u * psi Q (ν + ν') (s.1.2.2.diagram Q) = psi Q (ν + ν') (s.1.2.2.diagram Q) := by
  obtain ⟨⟨i, j, s⟩, rfl⟩ := s
  rw [← psi_idem, ← psi_mul, Shuffle.diagram, mul_assoc, idem_mul_idem]

variable [Fintype (ShufflesOf u)] (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]
  (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
include c hpos hQ

/-- The elements of `1_u R(ν + ν') 1_{ν,ν'}` are combinations of the flipped diagrams of the
shuffles with the sequence `u`. -/
theorem exists_sum_psi_diagram {a : KLRAlgebra Q (ν + ν')} (ha : idem Q u * a = a)
    (ha' : a * splitIdem Q ν ν' = a) : ∃ z : ShufflesOf u → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
      ∑ s, psi Q (ν + ν') (s.1.2.2.diagram Q) * juxt Q ν ν' (z s) = a := by
  classical
  let _ := Fintype.ofEquiv _ (markingEquiv u)
  obtain ⟨x, -, hx⟩ := Shuffle.exists_sum_marking c Q hpos hQ (u := u)
    (y := psi Q (ν + ν') a) (by rw [← psi_splitIdem, ← psi_mul, ha'])
    (by rw [← psi_idem, ← psi_mul, ha])
  refine ⟨fun s => flipPair Q ν ν' (x (markingEquiv u s)), ?_⟩
  refine Eq.trans ?_ (psi_psi Q a)
  rw [← hx, map_sum, ← (markingEquiv u).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨⟨i, j, s⟩, rfl⟩ := s
  rw [psi_mul, psi_juxt_eq, s.diagram_eq]
  rfl

/-- A combination of the flipped diagrams vanishes only if its coefficients do. -/
theorem eq_zero_of_sum_psi_diagram {z : ShufflesOf u → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'}
    (hz : ∀ s, (idem Q s.1.1 ⊗ₜ idem Q s.1.2.1) * z s = z s)
    (h : ∑ s, psi Q (ν + ν') (s.1.2.2.diagram Q) * juxt Q ν ν' (z s) = 0) : z = 0 := by
  classical
  let _ := Fintype.ofEquiv _ (markingEquiv u)
  have h1 := Shuffle.eq_zero_of_sum_marking c Q hpos hQ (u := u)
    (x := fun t => flipPair Q ν ν' (z ((markingEquiv u).symm t))) (fun t => ?_) ?_
  · funext s
    have h2 := congrFun h1 (markingEquiv u s)
    simp only [Equiv.symm_apply_apply] at h2
    rw [← flipPair_flipPair (z s), h2]
    simp
  · have h2 := hz ((markingEquiv u).symm t)
    have h3 := congrArg (flipPair Q ν ν') h2
    rw [flipPair_tmul_mul, psi_idem, psi_idem] at h3
    exact h3
  · have h2 := congrArg (psi Q (ν + ν')) h
    rw [map_sum, map_zero] at h2
    refine Eq.trans ?_ h2
    rw [← (markingEquiv u).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Equiv.symm_apply_apply, psi_mul, psi_psi, psi_juxt_eq]
    obtain ⟨⟨i, j, s⟩, rfl⟩ := s
    rw [s.diagram_eq]
    rfl

end Flip

section Operators

open ParabolicInclusion

variable {I : Type} [Fintype I] [LinearOrder I] {Γ : Quiver.{w} I} (C : CartanDatum I)
  {ν ν' : Multiset I}

/-- Equal weights have the same operators. -/
theorem conj_mem_gradedOperators {μ μ' : I → ℕ} (h : μ' = μ) {u v : Word μ} {u' v' : Word μ'}
    (hu : u.1 = u'.1) (hv : v.1 = v'.1) {N : ℤ} {f : Module.End ℝ (Pol μ)} :
    (renameEquiv ℝ (Equiv.sigmaCongrRight fun x =>
        finCongr (congrFun h x))).symm.toLinearEquiv.conj f ∈ gradedOperators C μ' u' v' N ↔
      f ∈ gradedOperators C μ u v N := by
  subst h
  obtain rfl := Subtype.ext hu
  obtain rfl := Subtype.ext hv
  have h1 : (renameEquiv ℝ (Equiv.sigmaCongrRight fun x : I =>
      finCongr (rfl : μ' x = μ' x))).symm.toLinearEquiv.conj f = f :=
    LinearMap.ext fun p => by simp [LinearEquiv.conj_apply]
  rw [h1]

/-- The operator of a product with the sequence `m` between the factors. -/
theorem operatorEntry_mul_of_idem {m : Seq ν} {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν}
    (ha : a * idem _ m = a) (j i : Seq ν) (b : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) :
    operatorEntry Γ j i (a * b) = operatorEntry Γ j m a * operatorEntry Γ m i b := by
  rw [operatorEntry_mul]
  refine Finset.sum_eq_single m (fun n _ hn => ?_) fun h => absurd (Finset.mem_univ m) h
  rw [← ha, operatorEntry_mul, Finset.sum_eq_zero fun l _ => ?_, zero_mul]
  rw [operatorEntry_idem, if_neg fun h => hn h.2, mul_zero]

/-- The operator only depends on the part between the idempotents. -/
theorem operatorEntry_idem_mul_mul_idem (j i : Seq ν)
    (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) :
    operatorEntry Γ j i (idem _ j * a * idem _ i) = operatorEntry Γ j i a := by
  rw [← sub_eq_zero, ← map_sub, ← idem_mul_mul_idem_eq_zero_iff, mul_sub, sub_mul, sub_eq_zero,
    ← mul_assoc, ← mul_assoc, idem_mul_idem, mul_assoc, idem_mul_idem]

/-- The word of a sequence of content `ν + ν'`. -/
def sumWord (u : Seq (ν + ν')) : Word (seqWeight ν + seqWeight ν') :=
  ⟨List.ofFn u.1, fun x => ((seqWord u).2 x).trans (Multiset.count_add x ν ν')⟩

variable (Γ) in
/-- The operator of the flipped diagram of a shuffle. -/
def diagramOperator {u : Seq (ν + ν')} (s : ShufflesOf u) :
    Module.End ℝ (Pol (seqWeight ν + seqWeight ν')) :=
  (OperatorJuxtaposition.sumPol ν ν').toLinearEquiv.conj (operatorEntry Γ u
    (s.1.1.append s.1.2.1) (psi _ (ν + ν') (s.1.2.2.diagram (orientedDatum Γ))))

/-- The operator of a flipped diagram after diagrams side by side. -/
theorem diagramOperator_mul {u : Seq (ν + ν')} (s : ShufflesOf u) (i : Seq ν) (j : Seq ν')
    (b : KLRAlgebra (orientedDatum (k := ℝ) Γ) (ν + ν')) :
    diagramOperator Γ s * splitEntry Γ i s.1.1 j s.1.2.1 b =
      (OperatorJuxtaposition.sumPol ν ν').toLinearEquiv.conj (operatorEntry Γ u (i.append j)
        (psi _ (ν + ν') (s.1.2.2.diagram (orientedDatum Γ)) * b)) := by
  rw [operatorEntry_mul_of_idem (psi_diagram_mul_idem s)]
  exact (LinearEquiv.conj_comp _ _ _).symm

/-- The shuffles with a given sequence are the terms of the comultiplication of its word. -/
theorem map_shuffles_eq_splits (u : Seq (ν + ν')) [Fintype (ShufflesOf u)] :
    (Finset.univ.val.map fun s : ShufflesOf u =>
        ((List.ofFn s.1.1, List.ofFn s.1.2.1), s.1.2.2.degree C.pairing)) =
      (((splits C (List.ofFn u)).filter fun s => decide (∀ i, s.1.1.count i = ν.count i)) :
        Multiset ((List I × List I) × ℤ)) := by
  have key (G : (List I × List I) × ℤ → Multiset ((List I × List I) × ℤ)) :
      ∑ s : ShufflesOf u, G ((List.ofFn s.1.1, List.ofFn s.1.2.1), s.1.2.2.degree C.pairing) =
        (((splits C (List.ofFn u)).filter fun s =>
          decide (∀ i, s.1.1.count i = ν.count i)).map G).sum := by
    rw [sum_map_filter_eq_sum_map_ite, sum_map_splits]
    refine Fintype.sum_of_injective (fun (s : ShufflesOf u) x => decide (x ∉ s.1.2.2.positions))
      (fun s s' h => ?_) _ _ (fun b hb => ?_) fun s => ?_
    · refine Subtype.ext (Shuffle.sigma_ext (s.2.trans s'.2.symm) (Finset.ext fun x => ?_))
      simpa using congrFun h x
    · refine if_neg fun h => hb ?_
      have h1 : u.IsMarking fun x => !b x := by
        rw [Seq.isMarking_iff_coe_subword, Multiset.ext]
        simpa [selectLetters, LusztigFree.subword] using h
      exact ⟨⟨⟨_, _, Shuffle.ofMarking h1⟩, rfl⟩, funext fun x => by simp [Shuffle.ofMarking]⟩
    · obtain ⟨⟨i, j, s⟩, rfl⟩ := s
      have h := (ShuffleDegree.shuffleEquiv i j s).2
      have h1 := ShuffleDegree.splitDegree_eq C (ShuffleDegree.shuffleEquiv i j s)
      rw [Equiv.symm_apply_apply] at h1
      refine Eq.trans ?_ (if_pos (decide_eq_true ?_)).symm
      · exact congrArg G (Prod.ext (Prod.ext h.1.symm h.2.symm) h1.symm)
      · exact fun x => (congrArg (List.count x) h.1).trans ((seqWord i).2 x)
  have h := key fun s => {s}
  rw [Finset.sum_eq_multiset_sum] at h
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map _), Multiset.map_map]
  exact h.trans ((Multiset.sum_coe _).symm.trans
    ((congrArg Multiset.sum (Multiset.map_coe _ _).symm).trans (Multiset.sum_map_singleton _)))

variable (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  (hC : ∀ x, C.pairing x x = 2)
include hΓ hC

/-- Every juxtaposition of operators is the operator of diagrams side by side. -/
theorem exists_splitEntry_juxt_eq {j i : Seq ν} {j' i' : Seq ν'}
    {X : Module.End ℝ (Pol (seqWeight ν + seqWeight ν'))}
    (hX : X ∈ juxtOperators C (seqWeight ν) (seqWeight ν') (seqWord i, seqWord i')
      (seqWord j, seqWord j')) :
    ∃ z, (idem _ j ⊗ₜ idem _ j') * z * (idem _ i ⊗ₜ idem _ i') = z ∧
      splitEntry Γ i j i' j' (KLRAlgebra.juxt (orientedDatum Γ) ν ν' z) = X := by
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := (map_range_parabolicInclusion i j i' j' C hΓ hC).ge hX
  refine ⟨(idem _ j ⊗ₜ idem _ j') * z * (idem _ i ⊗ₜ idem _ i'), ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, mul_assoc _ (_ ⊗ₜ _) (_ ⊗ₜ _),
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem,
      idem_mul_idem, idem_mul_idem, idem_mul_idem]
  · rw [map_mul (KLRAlgebra.juxt _ _ _), map_mul (KLRAlgebra.juxt _ _ _), juxt_idem_tmul_idem,
      juxt_idem_tmul_idem, splitEntry_idem_mul_mul_idem]
    rfl

/-- The operator of a diagram has the degree of the shuffle. -/
theorem diagramOperator_mem_gradedOperators {u : Seq (ν + ν')} (s : ShufflesOf u) :
    diagramOperator Γ s ∈ gradedOperators C (seqWeight ν + seqWeight ν')
      (appendWord (seqWeight ν) (seqWeight ν') (seqWord s.1.1) (seqWord s.1.2.1)) (sumWord u)
      (s.1.2.2.degree C.pairing) :=
  (conj_mem_gradedOperators C (funext fun x => (Multiset.count_add x ν ν').symm)
    (Seq.ofFn_append s.1.1 s.1.2.1) rfl).2
    (operatorEntry_mem_gradedOperators Γ C hΓ hC C.pairing (fun _ _ => rfl)
      (psi_mem_grading _ C.pairing C.symm (s.1.2.2.diagram_mem_grading _ C.pairing)) _ _)

/-- **The diagrams of shuffles are generators of the restriction.**  The proof restricts a word
along generators of the operators from concatenations to the word, one for each term of its
comultiplication. The diagrams of the shuffles with this word, turned upside down, are such
generators, with the same words and degrees. -/
theorem exists_restrictionBasis (u : Seq (ν + ν')) :
    ∃ (R : RestrictionBasis C (sumWord u)) (e : ShufflesOf u ≃ R.index), ∀ s : ShufflesOf u,
      R.word (e s) = (seqWord s.1.1, seqWord s.1.2.1) ∧
      R.degree (e s) = s.1.2.2.degree C.pairing ∧
      R.map (e s) = (OperatorJuxtaposition.sumPol ν ν').toLinearEquiv.conj
        (operatorEntry Γ u (s.1.1.append s.1.2.1)
          (psi _ (ν + ν') (s.1.2.2.diagram (orientedDatum Γ)))) := by
  classical
  let _ := Fintype.ofFinite (ShufflesOf u)
  have := Fact.mk (isHomogeneous_orientedDatum_pairing Γ C.pairing C hΓ hC fun _ _ => rfl)
  have hpos (x : I) : 0 < C.pairing x x := by rw [hC]; exact two_pos
  have hQ (x y : I) (hxy : x ≠ y) : orientedDatum (k := ℝ) Γ x y ≠ 0 ∧
      orientedDatum (k := ℝ) Γ y x = rename (Equiv.swap 0 1) (orientedDatum (k := ℝ) Γ x y) := by
    refine ⟨fun h => ?_, orientedDatum_swap Γ x y⟩
    have h1 := coeff_single_orientedDatum (k := ℝ) Γ hxy
    rw [h, MvPolynomial.coeff_zero] at h1
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h1.symm
  refine ⟨{ index := ShufflesOf u, word := fun s => (seqWord s.1.1, seqWord s.1.2.1),
            degree := fun s => s.1.2.2.degree C.pairing, map := diagramOperator Γ,
            map_mem := diagramOperator_mem_gradedOperators C hΓ hC,
            exists_eq_sum := fun v N F hF => ?_,
            eq_zero_of_sum := fun v X hX h => ?_, terms_eq := map_shuffles_eq_splits C u },
    Equiv.refl _, fun s => ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨v, v'⟩ := v
    obtain ⟨i, rfl⟩ := seqWord_bijective.surjective v
    obtain ⟨j, rfl⟩ := seqWord_bijective.surjective v'
    obtain ⟨F, rfl⟩ := (OperatorJuxtaposition.sumPol ν ν').toLinearEquiv.conj.surjective F
    have hF' := ((conj_mem_gradedOperators C (funext fun x => (Multiset.count_add x ν ν').symm)
      (u := seqWord (i.append j)) (v := seqWord u)
      (u' := appendWord _ _ (seqWord i) (seqWord j)) (v' := sumWord u)
      (Seq.ofFn_append i j) rfl).1 hF).1
    obtain ⟨a, rfl⟩ := (range_operatorEntry (i.append j) u C hΓ hC).ge hF'
    obtain ⟨z, hz⟩ := exists_sum_psi_diagram C.pairing hpos hQ (u := u)
      (a := idem _ u * a * idem _ (i.append j))
      (by rw [← mul_assoc, ← mul_assoc, idem_mul_idem])
      (by rw [mul_assoc, ← juxt_idem_tmul_idem, juxt_mul_splitIdem])
    have hsum := congrArg (fun a => (OperatorJuxtaposition.sumPol ν ν').toLinearEquiv.conj
      (operatorEntry Γ u (i.append j) a)) hz
    simp only [map_sum, ← diagramOperator_mul, operatorEntry_idem_mul_mul_idem] at hsum
    rw [← hsum] at hF ⊢
    exact exists_homogeneous_sum C hC (w := sumWord u) (v := (seqWord i, seqWord j))
      (u := fun s : ShufflesOf u => (seqWord s.1.1, seqWord s.1.2.1))
      (d := fun s : ShufflesOf u => s.1.2.2.degree C.pairing) (ι := diagramOperator Γ)
      (diagramOperator_mem_gradedOperators C hΓ hC) (N := N)
      (fun s => (map_range_parabolicInclusion i s.1.1 j s.1.2.1 C hΓ hC).le
        ⟨_, ⟨z s, rfl⟩, rfl⟩) hF.2
  · obtain ⟨v, v'⟩ := v
    obtain ⟨i, rfl⟩ := seqWord_bijective.surjective v
    obtain ⟨j, rfl⟩ := seqWord_bijective.surjective v'
    choose z hz hzX using fun s => exists_splitEntry_juxt_eq C hΓ hC (hX s)
    have h0 : z = 0 := by
      refine eq_zero_of_sum_psi_diagram C.pairing hpos hQ (fun s => ?_) ?_
      · rw [← hz s, ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem,
          idem_mul_idem]
      · have h1 : idem _ u * (∑ s : ShufflesOf u, psi _ (ν + ν') (s.1.2.2.diagram
            (orientedDatum Γ)) * KLRAlgebra.juxt (orientedDatum Γ) ν ν' (z s)) *
              idem _ (i.append j) = 0 := by
          rw [idem_mul_mul_idem_eq_zero_iff]
          refine (OperatorJuxtaposition.sumPol ν ν').toLinearEquiv.conj.injective ?_
          rw [map_zero, ← h]
          simp only [map_sum, ← diagramOperator_mul, hzX]
        refine Eq.trans ?_ h1
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, idem_mul_psi_diagram, mul_assoc, ← juxt_idem_tmul_idem,
          ← map_mul (KLRAlgebra.juxt _ _ _), ← hz s, mul_assoc _ (_ ⊗ₜ _) (_ ⊗ₜ _),
          Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem, idem_mul_idem]
    funext s
    rw [← hzX s, h0]
    simp

/-- **Their coefficients are unique**: the diagrams of the shuffles with a word are the crossings of
this word. -/
theorem exists_wordRestriction (u : Seq (ν + ν')) :
    ∃ (R : WordRestriction C (seqWeight ν) (seqWeight ν') (sumWord u)) (e : ShufflesOf u ≃ R.Index),
      ∀ s : ShufflesOf u, R.left (e s) = seqWord s.1.1 ∧ R.right (e s) = seqWord s.1.2.1 ∧
        R.shift (e s) = s.1.2.2.degree C.pairing ∧
        R.crossing (e s) = (OperatorJuxtaposition.sumPol ν ν').toLinearEquiv.conj
          (operatorEntry Γ u (s.1.1.append s.1.2.1)
            (psi _ (ν + ν') (s.1.2.2.diagram (orientedDatum Γ)))) := by
  obtain ⟨B, e, he⟩ := exists_restrictionBasis C hΓ hC u
  refine ⟨{ Index := B.index, left := fun s => (B.word s).1, right := fun s => (B.word s).2,
            shift := B.degree, crossing := B.map, terms_eq := B.terms_eq,
            crossing_mem := B.map_mem, existsUnique := fun x y N f hf => ?_ }, e, fun s =>
    ⟨congrArg Prod.fst (he s).1, congrArg Prod.snd (he s).1, (he s).2⟩⟩
  obtain ⟨X, hX, hfX⟩ := B.exists_eq_sum (x, y) N f hf
  refine ⟨X, ⟨hX, hfX⟩, fun Y hY => ?_⟩
  refine sub_eq_zero.1 (B.eq_zero_of_sum (x, y) (Y - X) (fun k => ?_) ?_)
  · exact sub_mem (juxtHom_le_juxtOperators C _ _ _ (hY.1 k))
      (juxtHom_le_juxtOperators C _ _ _ (hX k))
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← hY.2, ← hfX, sub_self]

end Operators

end Published3.Links.ShuffleOperators
