import Canon.Lemmas.KLR.Extremal.Lower

/-!
# Dots on a strand that is added

Let no diagram end in a given label, up to the cyclotomic ideal. On a further strand with this label
as many dots as the weight tells are zero, beside an idempotent with a line between two copies.

## Main definitions

* `KLR.Extremal.sandwich`: the diagrams that are in an ideal between two copies of an element.

## Main results

* `KLR.Extremal.exists_loop_sub_mem_beside`: the loop of the new strand around all others.
* `KLR.Extremal.juxt_pow_mem_cycIdeal`: the dots.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

section Loops

variable {I k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {lam : I → ℕ}
  {ν : Multiset I} {i : I}

/-- The last strand moves to some place. -/
theorem chain_mul_idem_append (s : Seq ν) (t : Seq ({i} : Multiset I)) (r : ℕ) : ∀ q,
    q + r = Multiset.card ν → chain Q (ν + {i}) q r * idem Q (s.append t) =
      idem Q (insertSeq s q t) * chain Q (ν + {i}) q r := by
  induction r with
  | zero =>
    rintro q rfl
    rw [chain_zero, one_mul, mul_one]
    exact congrArg _ (insertSeq_card s t).symm
  | succ r ih =>
    intro q hq
    have h1 : q < Multiset.card (ν + {i}) - 1 := by
      rw [Multiset.card_add, Multiset.card_singleton]
      omega
    rw [chain_succ, mul_assoc, ih (q + 1) (by omega), ← mul_assoc, tau_of_lt Q h1,
      crossSum_mul_idem_comm, insertSeq_succ_swap s t (by omega), mul_assoc]

/-- All sequences. -/
theorem tailIdem_zero : tailIdem Q ν i 0 = 1 := eq_of_mul_idem Q fun s => by
  rw [one_mul, tailIdem_mul_idem ⟨Nat.zero_le _, fun a ha => absurd a.isLt (by omega)⟩]

/-- The strands with the last label `i`. -/
theorem tailIdem_one : tailIdem Q (ν + {i}) i 1 = splitIdem Q ν {i} := by
  rw [← juxtFirst_tailIdem, tailIdem_zero, juxtFirst_one]

/-- **If no diagram of the other strands ends in `i`** at the top, a strand that stops before the
end leaves something in their ideal. -/
theorem splitIdem_mul_mem_beside (h : tailIdem Q ν i 1 ∈ cycIdeal Q lam ν) {p : ℕ}
    (hp : p < Multiset.card ν) {Y : KLRAlgebra Q (ν + {i})}
    (hY : ∀ (s : Seq ν) (t : Seq ({i} : Multiset I)), idem Q (insertSeq s p t) *
      (Y * idem Q (s.append t)) = Y * idem Q (s.append t))
    (x : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q {i}) :
    splitIdem Q ν {i} * (Y * juxt Q ν {i} x) ∈ beside (cycIdeal Q lam ν) {i} := by
  have h1 : Y * juxt Q ν {i} x = ∑ s : Seq ν, ∑ t : Seq ({i} : Multiset I),
      Y * idem Q (s.append t) * juxt Q ν {i} x := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [mul_assoc]
    exact congrArg _ (splitIdem_mul_juxt Q ν {i} x).symm
  rw [h1, Finset.mul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases hs : EndsIn i 1 (insertSeq s p t)
  · have h2 : EndsIn i 1 s := endsIn_iff.2 ⟨by omega, fun q hq hq' => by
      have h3 := (endsIn_iff.1 hs).2 (q + 1) (by simpa using hq) (by simp; omega)
      rwa [label_insertSeq s hp.le, if_neg (by omega), if_neg (by simp; omega)] at h3⟩
    rw [mul_assoc Y, ← juxt_idem_tmul_idem]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (mul_juxt_mem_beside
      (juxt_mem_beside ?_ _) _))
    rw [← tailIdem_mul_idem h2]
    exact (cycIdeal Q lam ν).mul_mem_right _ h
  · rw [← hY, ← mul_assoc, ← mul_assoc, ← tailIdem_one, tailIdem_mul_idem_of_not hs, zero_mul,
      zero_mul]
    exact zero_mem _

/-- The diagrams in the ideal beside one more strand are in the ideal. -/
theorem mem_cycIdeal_of_mem_beside {x : KLRAlgebra Q (ν + {i})}
    (hx : x ∈ beside (cycIdeal Q lam ν) {i}) : x ∈ cycIdeal Q lam (ν + {i}) := by
  refine Submodule.span_le.2 ?_ hx
  rintro _ ⟨b, hb, y, rfl⟩
  rw [juxt_tmul]
  exact (cycIdeal Q lam (ν + {i})).mul_mem_right _ (juxtFirst_mem_cycIdeal {i} hb)

/-- The last strand has its label at the bottom. -/
theorem turn_mul_splitIdem : turn Q lam ν i * splitIdem Q ν {i} = turn Q lam ν i := by
  rw [turn, mul_assoc, splitIdem_mul_self]

/-- A loop is in the ideal. -/
theorem loop_mem_cycIdeal (p : ℕ) :
    nilCyc (tau Q (ν + {i})) p * turn Q lam ν i ∈ cycIdeal Q lam (ν + {i}) := by
  rw [← firstDots_mul_nilCycUp, mul_assoc (firstDots _ _ _), ← mul_assoc]
  exact mul_firstDots_mul_mem _ _

/-- The diagrams of one strand are polynomials in the dot. -/
theorem mem_span_dotAt_pow (x : KLRAlgebra Q {i}) :
    x ∈ Submodule.span k (Set.range fun l => dotAt Q {i} 0 ^ l) := by
  obtain ⟨f, rfl⟩ := (dotHom_bijective Q i).surjective x
  have h1 : dotSum Q (singlePos i) = dotAt Q {i} 0 := (dotAt_of_lt Q (by simp)).symm
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, pow_zero _⟩)
  | add f f' h h' => rw [map_add]; exact add_mem h h'
  | mul_X f _ h =>
    rw [map_mul, dotHom_X, h1]
    generalize dotHom Q i f = y at h ⊢
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact Submodule.subset_span ⟨l + 1, pow_succ _ _⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

variable (c : I → I → ℤ)

/-- The degree of dots on one strand. -/
theorem dotAt_pow_mem_grading_singleton (l : ℕ) :
    dotAt Q {i} 0 ^ l ∈ grading c Q {i} (l * c i i) := by
  rw [dotAt_of_lt Q (by simp : 0 < Multiset.card ({i} : Multiset I)), ← mul_one (_ ^ l), ← sum_idem,
    Finset.mul_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  have h := dotSum_pow_mul_idem_mem_grading Q c ⟨0, by simp⟩ l t
  rwa [Multiset.mem_singleton.1 (t.mem _)] at h

end Loops

section Sandwich

variable {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}
  (J : Ideal (KLRAlgebra Q ν)) [J.IsTwoSided] (e : KLRAlgebra Q ν)

/-- The diagrams that are in an ideal between two copies of `e`. -/
def sandwich : Ideal (KLRAlgebra Q ν) where
  carrier := {z | ∀ b b', e * b * z * b' * e ∈ J}
  zero_mem' b b' := by
    rw [mul_zero, zero_mul, zero_mul]
    exact zero_mem _
  add_mem' {x y} hx hy b b' := by
    rw [mul_add, add_mul, add_mul]
    exact add_mem (hx b b') (hy b b')
  smul_mem' a x hx b b' := by
    rw [smul_eq_mul, ← mul_assoc, mul_assoc e b a]
    exact hx _ _

instance : (sandwich J e).IsTwoSided where
  mul_mem_of_left {x} a hx b b' := by
    rw [← mul_assoc, mul_assoc _ a b']
    exact hx _ _

/-- They contain the ideal. -/
theorem le_sandwich : J ≤ sandwich J e := fun _ hx _ _ =>
  J.mul_mem_right _ (J.mul_mem_right _ (J.mul_mem_left _ hx))

end Sandwich

variable {I k : Type*} [Field k] {c : I → I → ℤ} {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsHomogeneous c Q)] {lam : I → ℕ} {ν : Multiset I} {i : I}
  (hsym : ∀ a b, c a b = c b a) (hpos : ∀ a, 0 < c a a) (hQ0 : ∀ a b, a ≠ b → Q a b ≠ 0)
  (hQ : ∀ a b, Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))

omit [Fact (IsHomogeneous c Q)] in
/-- The loop around all other strands has one degree. -/
theorem loop_card_mem_grading (hsym : ∀ a b, c a b = c b a) :
    nilCyc (tau Q (ν + {i})) (Multiset.card ν) * turn Q lam ν i ∈
      grading c Q (ν + {i}) (lam i * c i i - 2 * (ν.map fun x => c x i).sum) := by
  have h : nilCyc (tau Q (ν + {i})) (Multiset.card ν) * turn Q lam ν i =
      ∑ s : Seq ν, ∑ t : Seq ({i} : Multiset I),
        nilCyc (tau Q (ν + {i})) (Multiset.card ν) * turn Q lam ν i * idem Q (s.append t) := by
    simp only [← Finset.mul_sum]
    refine Eq.trans ?_ (mul_assoc _ _ _).symm
    exact congrArg _ turn_mul_splitIdem.symm
  rw [h]
  refine Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ => ?_
  have h1 := loop_mem_grading (Q := Q) c hsym (lam := lam) s t le_rfl
  rw [pairSum_card] at h1
  convert h1 using 2
  ring

include hsym in
/-- **The loop around all other strands** is a polynomial in the dots of the strand, up to the ideal
of the other strands, if none of their diagrams ends in its label. -/
theorem exists_loop_sub_mem_beside (h : tailIdem Q ν i 1 ∈ cycIdeal Q lam ν) {d : ℤ}
    (hd : lam i * c i i - 2 * (ν.map fun x => c x i).sum = d) :
    ∃ t : ℕ →₀ KLRAlgebra Q ν, (∀ l : ℕ, t l ∈ grading c Q ν (d - l * c i i)) ∧
      nilCyc (tau Q (ν + {i})) (Multiset.card ν) * turn Q lam ν i -
        (t.sum fun l b => juxt Q ν {i} (b ⊗ₜ (dotAt Q {i} 0 ^ l))) ∈
          beside (cycIdeal Q lam ν) {i} := by
  let T : Set (KLRAlgebra Q (ν + {i})) :=
    {y | ∃ l : ℕ, ∃ e, ∃ b ∈ grading c Q ν e, y = juxt Q ν {i} (b ⊗ₜ (dotAt Q {i} 0 ^ l))} ∪
      {y | y ∈ beside (cycIdeal Q lam ν) {i} ∧ ∃ d, y ∈ grading c Q (ν + {i}) d}
  have hpow : ∀ l : ℕ, ∀ e, ∀ b ∈ grading c Q ν e, juxt Q ν {i} (b ⊗ₜ (dotAt Q {i} 0 ^ l)) ∈
      grading c Q (ν + {i}) (e + l * c i i) := fun l e b hb =>
    juxt_mem_grading Q c hb (dotAt_pow_mem_grading_singleton c l)
  have hjuxt : ∀ x, juxt Q ν {i} x ∈ Submodule.span k T := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul b y =>
      have hy := mem_span_dotAt_pow y
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l, rfl⟩ := hy
        exact induction_homogeneous (c := c) (p := fun b =>
          juxt Q ν {i} (b ⊗ₜ (dotAt Q {i} 0 ^ l)) ∈ Submodule.span k T)
            (fun e b hb => Submodule.subset_span (Or.inl ⟨l, e, b, hb, rfl⟩))
          (fun b b' h h' => by rw [TensorProduct.add_tmul, map_add]; exact add_mem h h') b
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add, map_add]; exact add_mem h h'
      | smul a y _ h => rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ a h
  obtain ⟨W, hW⟩ : ∃ W, W = nilCyc (tau Q (ν + {i})) (Multiset.card ν) * turn Q lam ν i := ⟨_, rfl⟩
  have hWP : W * splitIdem Q ν {i} = W := by
    rw [hW, mul_assoc, turn_mul_splitIdem]
  have hPW : splitIdem Q ν {i} * W = W := by
    have h1 : W = ∑ s : Seq ν, ∑ t : Seq ({i} : Multiset I), W * idem Q (s.append t) := by
      simp only [← Finset.mul_sum]
      exact hWP.symm
    refine (congrArg _ h1).trans (Eq.trans ?_ h1.symm)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hW, ← idem_mul_loop s t le_rfl, insertSeq_card, ← mul_assoc, splitIdem_mul_idem_append]
  have hWT : W ∈ Submodule.span k T := by
    rw [← hPW, ← hWP]
    refine mul_mem_of_forall_mem Q _ ?_ (mul_splitIdem_mem_span W)
    rintro _ ⟨q, r, hqr, x, rfl⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [chain_zero, one_mul, splitIdem_mul_juxt]
      exact hjuxt x
    · refine Submodule.span_mono Set.subset_union_right (mem_homogeneousPart_of_mem_beside
        (fun x hx => mem_homogeneousPart_of_mem_cycIdeal hx)
        (splitIdem_mul_mem_beside h (p := q) (by omega) (fun s t => ?_) x))
      rw [chain_mul_idem_append s t r q hqr, ← mul_assoc, idem_mul_idem]
  have hWd : W ∈ grading c Q (ν + {i}) d := by
    rw [hW, ← hd]
    exact loop_card_mem_grading hsym
  rw [← hW]
  have key := mem_span_inter_grading (fun y hy => by
    rcases hy with ⟨l, e, b, hb, rfl⟩ | hy
    · exact ⟨_, hpow l e b hb⟩
    · exact hy.2) hWd hWT
  clear hWd hWT hPW hWP hW
  induction key using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨l, e, b, hb, rfl⟩ | hy, hyd⟩ := hy
    · by_cases h0 : juxt Q ν {i} (b ⊗ₜ (dotAt Q {i} 0 ^ l)) = 0
      · exact ⟨0, fun l => zero_mem _, by
          rw [Finsupp.sum_zero_index, sub_zero, h0]; exact zero_mem _⟩
      · have h1 := DirectSum.degree_eq_of_mem_mem (grading c Q (ν + {i})) (hpow l e b hb) hyd h0
        refine ⟨Finsupp.single l b, fun l' => ?_, ?_⟩
        · classical
          rw [Finsupp.single_apply]
          split_ifs with h2
          · subst h2
            rwa [← h1, add_sub_cancel_right]
          · exact zero_mem _
        · rw [Finsupp.sum_single_index (by rw [TensorProduct.zero_tmul, map_zero]), sub_self]
          exact zero_mem _
    · exact ⟨0, fun l => zero_mem _, by rw [Finsupp.sum_zero_index, sub_zero]; exact hy.1⟩
  | zero => exact ⟨0, fun l => zero_mem _, by
      rw [Finsupp.sum_zero_index, sub_zero]
      exact zero_mem _⟩
  | add y y' _ _ h h' =>
    obtain ⟨t, h1, h2⟩ := h
    obtain ⟨t', h1', h2'⟩ := h'
    refine ⟨t + t', fun l => add_mem (h1 l) (h1' l), ?_⟩
    rw [Finsupp.sum_add_index' (fun l => by rw [TensorProduct.zero_tmul, map_zero])
      fun l b b' => by rw [TensorProduct.add_tmul, map_add], add_sub_add_comm]
    exact add_mem h2 h2'
  | smul a y _ h =>
    obtain ⟨t, h1, h2⟩ := h
    refine ⟨a • t, fun l => Submodule.smul_mem _ a (h1 l), ?_⟩
    rw [Finsupp.sum_smul_index' fun l => by rw [TensorProduct.zero_tmul, map_zero]]
    simp only [← TensorProduct.smul_tmul', map_smul, ← Finsupp.smul_sum, ← smul_sub]
    exact Submodule.smul_of_tower_mem _ a h2

/-- A multiple of an element of degree `0` has no part of another degree. -/
theorem mem_cycIdeal_of_sub_smul_mem {d : ℤ} (hd : d ≠ 0) {e x : KLRAlgebra Q ν}
    (he : e ∈ grading c Q ν 0) (hx : x ∈ grading c Q ν d) {r : k}
    (h : x - r • e ∈ cycIdeal Q lam ν) : x ∈ cycIdeal Q lam ν := by
  have h1 := proj_mem_of_mem_homogeneousPart (c := c) (mem_homogeneousPart_of_mem_cycIdeal h) d
  rwa [map_sub, map_smul, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same _ hx, DirectSum.decompose_of_mem_ne _ he hd.symm, smul_zero,
    sub_zero] at h1

include hsym hpos hQ0 hQ in
/-- **The dots on a strand that is added** at the right end: the power that the weight tells is
zero, beside an idempotent with a corner that is a line. -/
theorem juxt_pow_mem_cycIdeal {e : KLRAlgebra Q ν} (hee : e * e = e) (he : e ∈ grading c Q ν 0)
    (hline : ∀ x, ∃ r : k, e * x * e - r • e ∈ cycIdeal Q lam ν)
    (h : tailIdem Q ν i 1 ∈ cycIdeal Q lam ν) {m : ℕ}
    (hm : lam i * c i i - 2 * (ν.map fun x => c x i).sum = m * c i i) {M : ℕ}
    (hM : juxt Q ν {i} (1 ⊗ₜ (dotAt Q {i} 0 ^ M)) ∈ cycIdeal Q lam (ν + {i})) :
    juxt Q ν {i} (e ⊗ₜ (dotAt Q {i} 0 ^ m)) ∈ cycIdeal Q lam (ν + {i}) := by
  by_contra hcon
  obtain ⟨t, ht, htW⟩ := exists_loop_sub_mem_beside hsym h hm
  obtain ⟨W, hW⟩ : ∃ W, W = nilCyc (tau Q (ν + {i})) (Multiset.card ν) * turn Q lam ν i := ⟨_, rfl⟩
  rw [← hW] at htW
  have hlow : ∀ l ≤ m, t l ∈ sandwich (cycIdeal Q lam ν) e := fun l hl b b' => by
    refine induction_homogeneous (c := c) (p := fun b => e * b * t l * b' * e ∈ cycIdeal Q lam ν)
      (fun d b hb => ?_) (fun x y hx hy => by simp only [mul_add, add_mul]; exact add_mem hx hy) b
    refine induction_homogeneous (c := c) (p := fun b' => e * b * t l * b' * e ∈ cycIdeal Q lam ν)
      (fun d' b' hb' => ?_) (fun x y hx hy => by
        simp only [mul_add, add_mul]; exact add_mem hx hy) b'
    have hy : ∀ l : ℕ, e * b * t l * b' * e ∈ grading c Q ν (d + (m * c i i - l * c i i) + d') :=
      fun l => by
        have h1 := mul_mem_grading c Q ν (mul_mem_grading c Q ν (mul_mem_grading c Q ν
          (mul_mem_grading c Q ν he hb) (ht l)) hb') he
        rwa [zero_add, add_zero] at h1
    have hr : ∀ l, ∃ r : k, e * b * t l * b' * e - r • e ∈ cycIdeal Q lam ν := fun l => by
      have h1 := hline (b * t l * b')
      simpa only [← mul_assoc] using h1
    have hne : ∀ l : ℕ, d + (m * c i i - l * c i i) + d' ≠ 0 →
        e * b * t l * b' * e ∈ cycIdeal Q lam ν := fun l h0 => by
      obtain ⟨r, hr⟩ := hr l
      exact mem_cycIdeal_of_sub_smul_mem h0 he (hy l) hr
    by_cases h0 : d + (m * c i i - l * c i i) + d' = 0
    swap
    · exact hne l h0
    obtain ⟨r, hr⟩ := hr l
    rcases eq_or_ne r 0 with rfl | hr0
    · rwa [zero_smul, sub_zero] at hr
    refine absurd ?_ hcon
    have h1 : (t.sum fun l b₁ => juxt Q ν {i} ((e * b * b₁ * b' * e) ⊗ₜ (dotAt Q {i} 0 ^ l))) ∈
        cycIdeal Q lam (ν + {i}) := by
      have h2 := mem_cycIdeal_of_mem_beside (mul_juxt_mem_beside (Ideal.mul_mem_left _
        (juxt Q ν {i} ((e * b) ⊗ₜ 1)) htW) ((b' * e) ⊗ₜ 1))
      have h3 := (cycIdeal Q lam (ν + {i})).mul_mem_right (juxt Q ν {i} ((b' * e) ⊗ₜ 1))
        ((cycIdeal Q lam (ν + {i})).mul_mem_left (juxt Q ν {i} ((e * b) ⊗ₜ 1))
          (hW ▸ loop_mem_cycIdeal (Multiset.card ν)))
      have h4 := sub_mem h3 h2
      rw [mul_sub, sub_mul, sub_sub_cancel, Finsupp.mul_sum, Finsupp.sum_mul] at h4
      simpa only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        ← mul_assoc] using h4
    have h2 : juxt Q ν {i} ((e * b * t l * b' * e) ⊗ₜ (dotAt Q {i} 0 ^ l)) ∈
        cycIdeal Q lam (ν + {i}) := by
      by_cases hl' : l ∈ t.support
      · rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hl'] at h1
        refine (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun l' h2 => ?_)).1 h1
        refine mem_cycIdeal_of_mem_beside (juxt_mem_beside (hne l' fun h3 => ?_) _)
        have h4 : ((l : ℤ) - l') * c i i = 0 := by linear_combination h3 - h0
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact Finset.ne_of_mem_erase h2 (by omega)
        · exact (hpos i).ne' h5
      · rw [Finsupp.notMem_support_iff.1 hl', mul_zero, zero_mul, zero_mul, TensorProduct.zero_tmul,
          map_zero]
        exact zero_mem _
    have h3 : juxt Q ν {i} (e ⊗ₜ (dotAt Q {i} 0 ^ l)) ∈ cycIdeal Q lam (ν + {i}) := by
      have h4 := sub_mem h2 (mem_cycIdeal_of_mem_beside (juxt_mem_beside hr (dotAt Q {i} 0 ^ l)))
      rw [← map_sub, ← TensorProduct.sub_tmul, sub_sub_cancel, ← TensorProduct.smul_tmul',
        map_smul] at h4
      have h5 := Submodule.smul_of_tower_mem _ r⁻¹ h4
      rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at h5
    have h4 := (cycIdeal Q lam (ν + {i})).mul_mem_right
      (juxt Q ν {i} (1 ⊗ₜ (dotAt Q {i} 0 ^ (m - l)))) h3
    rwa [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_add,
      Nat.add_sub_cancel' hl] at h4
  have he1 : (1 : KLRAlgebra Q ν) ∉ sandwich (cycIdeal Q lam ν) e := fun h1 => by
    have h2 := h1 1 1
    rw [mul_one, mul_one, mul_one, hee] at h2
    exact hcon (mem_cycIdeal_of_mem_beside (juxt_mem_beside h2 _))
  obtain ⟨m₀, hm₀, -⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν) fun j _ => hpos j
  obtain ⟨d₀, ⟨x, hx, hxJ⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun d => ∃ x ∈ grading c Q ν d, x ∉ sandwich (cycIdeal Q lam ν) e)
    ⟨m₀, fun d ⟨x, hx, hxJ⟩ => by
      by_contra hd
      rw [hm₀ d (by omega)] at hx
      rw [(Submodule.mem_bot k).1 hx] at hxJ
      exact hxJ (zero_mem _)⟩ ⟨0, 1, one_mem_grading c Q ν, he1⟩
  refine hxJ (mem_of_juxt_mem_beside c hpos (fun a b hab => ⟨hQ0 a b hab, hQ a b⟩)
    (y := dotAt Q {i} 0 ^ M) ?_ ?_)
  · have h1 : dotHom Q i (MvPolynomial.X () ^ M) = dotAt Q {i} 0 ^ M := by
      rw [map_pow, dotHom_X, dotAt_of_lt Q (by simp : 0 < Multiset.card ({i} : Multiset I))]
      rfl
    rw [← h1, ← map_zero (dotHom Q i)]
    exact (dotHom_bijective Q i).injective.ne (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  have hxt : ∀ l, x * t l ∈ sandwich (cycIdeal Q lam ν) e := fun l => by
    rcases Nat.lt_or_ge m l with h1 | h1
    · by_contra h2
      have h3 := hmin _ ⟨_, mul_mem_grading c Q ν hx (ht l), h2⟩
      have h4 := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℤ).2 h1) (hpos i)
      omega
    · exact Ideal.mul_mem_left _ _ (hlow l h1)
  have hmono : beside (cycIdeal Q lam ν) {i} ≤ beside (sandwich (cycIdeal Q lam ν) e) {i} :=
    Ideal.span_mono fun z ⟨b, hb, y, hz⟩ => ⟨b, le_sandwich _ e hb, y, hz⟩
  have hxW : juxt Q ν {i} (x ⊗ₜ 1) * W ∈ beside (sandwich (cycIdeal Q lam ν) e) {i} := by
    have h1 := Ideal.mul_mem_left _ (juxt Q ν {i} (x ⊗ₜ 1)) (hmono htW)
    rw [mul_sub, Finsupp.mul_sum] at h1
    refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ fun l _ => ?_)).1 h1
    show juxt Q ν {i} (x ⊗ₜ 1) * juxt Q ν {i} (t l ⊗ₜ (dotAt Q {i} 0 ^ l)) ∈ _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
    exact juxt_mem_beside (hxt l) _
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (mul_splitIdem_mem_of_mem_cycIdeal hQ hM)
  have h1 : juxt Q ν {i} (x ⊗ₜ (dotAt Q {i} 0 ^ M)) = juxt Q ν {i} (x ⊗ₜ 1) * (y + z) := by
    rw [hyz, juxt_mul_splitIdem, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h1, mul_add]
  refine add_mem ?_ (Ideal.mul_mem_left _ _ (hmono hz))
  refine mul_mem_of_forall_mem Q
    (V := (beside (sandwich (cycIdeal Q lam ν) e) {i}).restrictScalars k) _ ?_ hy
  rintro _ ⟨p, hp, t', rfl⟩
  rcases hp.lt_or_eq with hp | rfl
  · rw [← juxt_mul_splitIdem, mul_assoc]
    exact hmono (Ideal.mul_mem_left _ _ (splitIdem_mul_mem_beside h hp
      (fun s t => idem_mul_loop s t hp.le) t'))
  · rw [← hW, ← mul_assoc]
    exact mul_juxt_mem_beside hxW t'

end KLR.Extremal
