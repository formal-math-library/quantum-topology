import Canon.Lemmas.KLR.Extremal.Beside
import Canon.Lemmas.KLR.Extremal.Tails
import Canon.Lemmas.KLR.NilHeckeTwoStrands

/-!
# Strands that can be added

If the weight is positive on a label, one more strand with this label can be added at the right end
of diagrams that are not in the cyclotomic ideal. This is so for degree reasons: all loops of the
new strand have too large a degree.

## Main definitions

* `KLR.Extremal.loopSet`: homogeneous diagrams that span the cyclotomic ideal.

## Main results

* `KLR.Extremal.tailIdem_notMem`: one more strand.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

section Beside

variable {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I} {i : I}

/-- Crossings beside vertical strands on the right. -/
theorem tau_mul_juxtFirst {ν' : Multiset I} {a : ℕ} (ha : a + 1 < Multiset.card ν)
    (y : KLRAlgebra Q ν) :
    tau Q (ν + ν') a * juxtFirst Q ν ν' y = juxtFirst Q ν ν' (tau Q ν a * y) := by
  have h1 : a < Multiset.card ν - 1 := by omega
  rw [map_mul, tau_of_lt Q h1, juxtFirst_crossSum, mul_assoc, ← juxtFirst_one, ← map_mul, one_mul,
    tau_of_lt Q (by rw [Multiset.card_add]; omega)]
  rfl

/-- A dot on the strand on the right. -/
theorem dotAt_card_mul_juxtFirst (y : KLRAlgebra Q ν) :
    dotAt Q (ν + {i}) (Multiset.card ν) * juxtFirst Q ν {i} y =
      juxtFirst Q ν {i} y * juxt Q ν {i} (1 ⊗ₜ dotAt Q {i} 0) := by
  have h1 : 0 < Multiset.card ({i} : Multiset I) := by simp
  have h2 : dotAt Q (ν + {i}) (Multiset.card ν) * splitIdem Q ν {i} =
      juxt Q ν {i} (1 ⊗ₜ dotAt Q {i} 0) := by
    rw [juxt_one_tmul_eq_juxtSecond, dotAt_of_lt Q h1, juxtSecond_dotSum,
      dotAt_of_lt Q (by rw [Multiset.card_add]; omega)]
    rfl
  rw [← juxt_tmul_one_eq_juxtFirst, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, ← splitIdem_mul_juxt, ← mul_assoc, h2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]

/-- There is nothing of negative degree on one strand. -/
theorem eq_zero_of_mem_grading_singleton {c : I → I → ℤ} (hpos : 0 ≤ c i i) {d : ℤ} (hd : d < 0)
    {y : KLRAlgebra Q {i}} (hy : y ∈ grading c Q {i} d) : y = 0 := by
  refine (Submodule.mem_bot k).1 ((Submodule.span_le.2 ?_ : grading c Q {i} d ≤ ⊥) hy)
  rintro _ ⟨l, hl, rfl⟩
  refine absurd hl (ne_of_gt (hd.trans_le (List.sum_nonneg fun x hx => ?_)))
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  rcases g with s | ⟨a, s⟩ | ⟨a, s⟩
  · exact le_rfl
  · show 0 ≤ c (s a) (s a)
    rwa [Multiset.mem_singleton.1 (s.mem a)]
  · exact absurd a.isLt (by simp)

end Beside

variable {I k : Type*} [Field k] {c : I → I → ℤ} {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsHomogeneous c Q)] {lam : I → ℕ} {ν : Multiset I} {i : I}

variable (c Q lam ν i) in
/-- The loops below homogeneous diagrams, and the homogeneous diagrams in the ideal of the other
strands. -/
def loopSet : Set (KLRAlgebra Q (ν + {i})) :=
  {y | ∃ p ≤ Multiset.card ν, ∃ (s : Seq ν) (t : Seq ({i} : Multiset I)), ∃ d,
    ∃ b ∈ grading c Q ν d, ∃ e, ∃ x ∈ grading c Q {i} e,
      y = nilCyc (tau Q (ν + {i})) p * turn Q lam ν i * idem Q (s.append t) *
        juxt Q ν {i} (b ⊗ₜ x)} ∪
    {y | y ∈ beside (cycIdeal Q lam ν) {i} ∧ ∃ d, y ∈ grading c Q (ν + {i}) d}

/-- They span the cyclotomic ideal. -/
theorem mem_span_loopSet (hQ : ∀ a b, Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))
    {x : KLRAlgebra Q (ν + {i})} (hx : x ∈ cycIdeal Q lam (ν + {i})) :
    x * splitIdem Q ν {i} ∈ Submodule.span k (loopSet c Q lam ν i) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (mul_splitIdem_mem_of_mem_cycIdeal hQ hx)
  rw [← hyz]
  refine add_mem ?_ (Submodule.span_mono Set.subset_union_right
    (mem_homogeneousPart_of_mem_beside (fun x hx => mem_homogeneousPart_of_mem_cycIdeal hx) hz))
  refine Submodule.span_le.2 ?_ hy
  rintro _ ⟨p, hp, t, rfl⟩
  rw [← splitIdem_mul_juxt, splitIdem, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun s' _ => ?_
  rw [← mul_assoc]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add t t' h h' =>
    rw [map_add, mul_add]
    exact add_mem h h'
  | tmul b x =>
    refine induction_homogeneous (c := c) (p := fun b => nilCyc (tau Q (ν + {i})) p *
      turn Q lam ν i * idem Q (s.append s') * juxt Q ν {i} (b ⊗ₜ x) ∈
        Submodule.span k (loopSet c Q lam ν i)) (fun d b hb => ?_) (fun b b' h h' => by
          rw [TensorProduct.add_tmul, map_add, mul_add]; exact add_mem h h') b
    refine induction_homogeneous (c := c) (p := fun x => nilCyc (tau Q (ν + {i})) p *
      turn Q lam ν i * idem Q (s.append s') * juxt Q ν {i} (b ⊗ₜ x) ∈
        Submodule.span k (loopSet c Q lam ν i)) (fun e x hx => ?_) (fun b b' h h' => by
          rw [TensorProduct.tmul_add, map_add, mul_add]; exact add_mem h h') x
    exact Submodule.subset_span (Or.inl ⟨p, hp, s, s', d, b, hb, e, x, hx, rfl⟩)

omit [Fact (IsHomogeneous c Q)] in
/-- They are homogeneous. -/
theorem exists_mem_grading_of_mem_loopSet (hc : ∀ i j, c i j = c j i)
    {y : KLRAlgebra Q (ν + {i})} (hy : y ∈ loopSet c Q lam ν i) :
    ∃ d, y ∈ grading c Q (ν + {i}) d := by
  rcases hy with ⟨p, hp, s, t, d, b, hb, e, x, hx, rfl⟩ | ⟨-, h⟩
  · exact ⟨_, mul_mem_grading c Q _ (loop_mem_grading c hc s t hp) (juxt_mem_grading Q c hb hx)⟩
  · exact h

omit [Fact (IsHomogeneous c Q)] in
/-- The labels at the top of a loop. -/
theorem idem_mul_loop (s : Seq ν) (t : Seq ({i} : Multiset I)) {p : ℕ} (hp : p ≤ Multiset.card ν) :
    idem Q (insertSeq s p t) *
      (nilCyc (tau Q (ν + {i})) p * turn Q lam ν i * idem Q (s.append t)) =
        nilCyc (tau Q (ν + {i})) p * turn Q lam ν i * idem Q (s.append t) := by
  rw [loop_mul_idem_append lam s t p, nilCyc_mul_idem_insertSeq s t hp]
  simp only [← mul_assoc]
  rw [idem_mul_idem]

omit [Fact (IsHomogeneous c Q)] in
/-- The pairing of the last labels. -/
theorem pairSum_add_of_endsIn {a p : ℕ} {s : Seq ν} (h : EndsIn i a s)
    (hp : p ≤ Multiset.card ν) (h1 : Multiset.card ν ≤ p + a) :
    pairSum c i s p + (Multiset.card ν - p : ℕ) * c i i = (ν.map fun x => c x i).sum := by
  rw [← pairSum_card c s, pairSum, pairSum, ← Finset.sum_range_add_sum_Ico _ hp]
  refine congrArg _ ?_
  rw [Finset.sum_congr rfl fun q hq => ?_, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have h2 := Finset.mem_Ico.1 hq
  rw [(endsIn_iff.1 h).2 q h2.2 (by omega)]
  rfl

variable (hsym : ∀ a b, c a b = c b a) (hpos : ∀ a, 0 < c a a) (hQ0 : ∀ a b, a ≠ b → Q a b ≠ 0)
  (hQ : ∀ a b, Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))

include hsym hpos hQ0 hQ in
/-- **A strand can be added** at the right end, if the weight allows it. -/
theorem tailIdem_notMem {a : ℕ} (h1 : tailIdem Q ν i a ∉ cycIdeal Q lam ν)
    (h2 : tailIdem Q ν i (a + 1) ∈ cycIdeal Q lam ν)
    (h3 : 2 * (ν.map fun x => c x i).sum < (lam i + a) * c i i) :
    tailIdem Q (ν + {i}) i (a + 1) ∉ cycIdeal Q lam (ν + {i}) := by
  intro h
  have hcard : Multiset.card (ν + {i}) = Multiset.card ν + 1 := by
    rw [Multiset.card_add, Multiset.card_singleton]
  have ha : a ≤ Multiset.card ν := by
    by_contra h4
    exact h1 (by rw [tailIdem_eq_zero_of_card_lt Q (by omega)]; exact zero_mem _)
  obtain ⟨m₀, hm₀, -⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν) fun j _ => hpos j
  obtain ⟨d₀, ⟨v, hv, hvJ⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun d => ∃ v ∈ grading c Q ν d, tailIdem Q ν i a * v ∉ cycIdeal Q lam ν)
    ⟨m₀, fun d ⟨v, hv, hvJ⟩ => by
      by_contra hd
      rw [hm₀ d (by omega)] at hv
      rw [(Submodule.mem_bot k).1 hv, mul_zero] at hvJ
      exact hvJ (zero_mem _)⟩ ⟨0, 1, one_mem_grading c Q ν, by rwa [mul_one]⟩
  have hlow : ∀ d < d₀, ∀ u ∈ grading c Q ν d, tailIdem Q ν i a * u ∈ cycIdeal Q lam ν :=
    fun d hd u hu => by
      by_contra h4
      exact absurd (hmin d ⟨u, hu, h4⟩) (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w = tailIdem Q ν i a * v := ⟨_, rfl⟩
  rw [← hw] at hvJ
  have hw1 : tailIdem Q ν i a * w = w := by rw [hw, ← mul_assoc, tailIdem_mul_self]
  have hw2 : w ∈ grading c Q ν d₀ := by
    have h4 := mul_mem_grading c Q ν (tailIdem_mem_grading (Q := Q) (ν := ν) (i := i) c a) hv
    rwa [zero_add, ← hw] at h4
  let Z : ℕ → KLRAlgebra Q (ν + {i}) := fun r =>
    chain Q (ν + {i}) (Multiset.card ν - r) r * juxtFirst Q ν {i} w
  have hZ0 : Z 0 = juxtFirst Q ν {i} w := one_mul _
  have hZ : ∀ r < a, Z (r + 1) = tau Q (ν + {i}) (Multiset.card ν - (r + 1)) * Z r := fun r hr => by
    show chain _ _ _ _ * _ = _
    rw [chain_succ, mul_assoc, show Multiset.card ν - (r + 1) + 1 = Multiset.card ν - r by omega]
  have hε : ∀ r ≤ a, tailIdem Q (ν + {i}) i (a + 1) * Z r = Z r := fun r => by
    induction r with
    | zero => exact fun _ => by rw [hZ0, ← juxtFirst_tailIdem, ← map_mul, hw1]
    | succ r ih =>
      intro hr
      rw [hZ r hr, ← mul_assoc, ← tau_mul_tailIdem_comm (by omega), mul_assoc, ih (by omega)]
  have hdeg : ∀ r ≤ a, Z r ∈ grading c Q (ν + {i}) (d₀ - r * c i i) := fun r => by
    induction r with
    | zero =>
      intro _
      rw [hZ0, Nat.cast_zero, zero_mul, sub_zero]
      exact juxtFirst_mem_grading Q c hw2
    | succ r ih =>
      intro hr
      rw [hZ r hr, ← hε r (by omega), ← mul_assoc]
      convert mul_mem_grading c Q _ (tau_mul_tailIdem_mem_grading (Q := Q) (i := i) c
        (by omega : Multiset.card (ν + {i}) ≤ Multiset.card ν - (r + 1) + (a + 1)))
        (ih (by omega)) using 2
      push_cast
      ring
  have hP : Z a * splitIdem Q ν {i} = Z a := by
    show _ * _ * _ = _ * _
    rw [mul_assoc, ← juxt_tmul_one_eq_juxtFirst, juxt_mul_splitIdem]
  have hB : Z a ∈ beside (cycIdeal Q lam ν) {i} := by
    have h4 : Z a ∈ Submodule.span k (loopSet c Q lam ν i) := by
      rw [← hP]
      exact mem_span_loopSet hQ (by
        rw [← hε a le_rfl]
        exact (cycIdeal Q lam (ν + {i})).mul_mem_right _ h)
    have h5 := mem_span_inter_grading (fun y => exists_mem_grading_of_mem_loopSet hsym)
      (hdeg a le_rfl) h4
    rw [← hε a le_rfl]
    refine mul_mem_of_forall_mem Q (V := (beside (cycIdeal Q lam ν) {i}).restrictScalars k)
      (tailIdem Q (ν + {i}) i (a + 1)) ?_ h5
    rintro y ⟨hy | hy, hyd⟩
    · obtain ⟨p, hp, s, t, d, b, hb, e, x, hx, rfl⟩ := hy
      have h6 : idem Q (s.append t) * juxt Q ν {i} (b ⊗ₜ[k] x) =
          juxt Q ν {i} ((idem Q s * b) ⊗ₜ[k] (idem Q t * x)) := by
        rw [← juxt_idem_tmul_idem, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
      have h7 : idem Q s * b ∈ cycIdeal Q lam ν →
          tailIdem Q (ν + {i}) i (a + 1) * (nilCyc (tau Q (ν + {i})) p * turn Q lam ν i *
            idem Q (s.append t) * juxt Q ν {i} (b ⊗ₜ[k] x)) ∈ beside (cycIdeal Q lam ν) {i} :=
        fun h8 => by
          rw [mul_assoc (_ * _), h6]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (juxt_mem_beside h8 _))
      by_cases hu : EndsIn i (a + 1) (insertSeq s p t)
      · have h8 := endsIn_iff.1 hu
        simp only [label_insertSeq s hp, hcard, Multiset.card_singleton] at h8
        rcases Nat.lt_or_ge (p + a) (Multiset.card ν) with h9 | h9
        · have hs : EndsIn i (a + 1) s := endsIn_iff.2 ⟨by omega, fun q hq hq' => by
            have h10 := h8.2 (q + 1) (by omega) (by omega)
            rwa [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at h10⟩
          refine h7 ((cycIdeal Q lam ν).mul_mem_right _ ?_)
          rw [← tailIdem_mul_idem hs]
          exact (cycIdeal Q lam ν).mul_mem_right _ h2
        · have hs : EndsIn i a s := endsIn_iff.2 ⟨ha, fun q hq hq' => by
            rcases Nat.lt_or_ge q p with h11 | h11
            · have h10 := h8.2 q (by omega) (by omega)
              rwa [if_pos h11] at h10
            · have h10 := h8.2 (q + 1) (by omega) (by omega)
              rwa [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at h10⟩
          by_cases hy0 : nilCyc (tau Q (ν + {i})) p * turn Q lam ν i * idem Q (s.append t) *
              juxt Q ν {i} (b ⊗ₜ[k] x) = 0
          · rw [hy0, mul_zero]
            exact zero_mem _
          have h10 := DirectSum.degree_eq_of_mem_mem (grading c Q (ν + {i})) (mul_mem_grading c Q _
            (loop_mem_grading c hsym s t hp) (juxt_mem_grading Q c hb hx)) hyd hy0
          have he : 0 ≤ e := by
            by_contra he
            refine hy0 ?_
            rw [eq_zero_of_mem_grading_singleton (hpos i).le (by omega) hx, TensorProduct.tmul_zero,
              map_zero, mul_zero]
          have h11 := pairSum_add_of_endsIn (c := c) hs hp h9
          have h12 : 0 ≤ (Multiset.card ν - p : ℕ) * c i i :=
            mul_nonneg (Int.natCast_nonneg _) (hpos i).le
          refine h7 ?_
          have h13 := hlow d (by linarith) (idem Q s * b) (by
            have h14 := mul_mem_grading c Q ν (idem_mem_grading c Q ν s) hb
            rwa [zero_add] at h14)
          rwa [← mul_assoc, tailIdem_mul_idem hs] at h13
      · rw [← idem_mul_loop s t hp, ← mul_assoc, ← mul_assoc, tailIdem_mul_idem_of_not hu, zero_mul,
          zero_mul]
        exact zero_mem _
    · exact Ideal.mul_mem_left _ _ hy.1
  have hD : ∀ r < a, dotAt Q (ν + {i}) (Multiset.card ν - (r + 1)) * Z (r + 1) -
      Z (r + 1) * juxt Q ν {i} (1 ⊗ₜ dotAt Q {i} 0) - Z r ∈ beside (cycIdeal Q lam ν) {i} :=
      fun r => by
    have hstep : ∀ r < a, dotAt Q (ν + {i}) (Multiset.card ν - (r + 1)) * Z (r + 1) =
        tau Q (ν + {i}) (Multiset.card ν - (r + 1)) *
          (dotAt Q (ν + {i}) (Multiset.card ν - r) * Z r) + Z r := fun r hr => by
      have h4 := dotAt_mul_tau_mul_tailIdem (Q := Q) (ν := ν + {i}) (i := i) (m := a + 1)
        (a := Multiset.card ν - (r + 1)) (by omega) (by omega)
      rw [show Multiset.card ν - (r + 1) + 1 = Multiset.card ν - r by omega] at h4
      have h5 := congrArg (· * Z r) h4
      simp only [add_mul, mul_assoc] at h5
      rwa [hε r (by omega), ← hZ r hr] at h5
    induction r with
    | zero =>
      intro hr
      rw [hstep 0 hr, hZ 0 hr, Nat.sub_zero, hZ0, dotAt_card_mul_juxtFirst, mul_assoc,
        add_sub_cancel_left, sub_self]
      exact zero_mem _
    | succ r ih =>
      intro hr
      have h4 : tau Q (ν + {i}) (Multiset.card ν - (r + 1 + 1)) * Z r ∈
          beside (cycIdeal Q lam ν) {i} := by
        show _ * (_ * _) ∈ _
        rw [← mul_assoc, tau_mul_chain_comm Q _ (by omega), mul_assoc, tau_mul_juxtFirst (by omega),
          ← juxt_tmul_one_eq_juxtFirst]
        refine Ideal.mul_mem_left _ _ (juxt_mem_beside ?_ _)
        have h5 := mul_mem_grading c Q ν (tau_mul_tailIdem_mem_grading (Q := Q) (ν := ν) (i := i) c
          (by omega : Multiset.card ν ≤ Multiset.card ν - (r + 1 + 1) + a)) hw2
        rw [mul_assoc, hw1] at h5
        have h6 := hlow _ (by have := hpos i; omega) _ h5
        rwa [← mul_assoc, ← tau_mul_tailIdem_comm (by omega), mul_assoc, hw1] at h6
      have h5 := Ideal.mul_mem_left _ (tau Q (ν + {i}) (Multiset.card ν - (r + 1 + 1)))
        (ih (by omega))
      have h6 := add_mem h5 h4
      rw [mul_sub, sub_add_cancel, mul_sub, ← mul_assoc _ (Z (r + 1)), ← hZ (r + 1) hr] at h6
      rwa [hstep (r + 1) hr, add_sub_right_comm, add_sub_cancel_right]
  have hdown : ∀ r ≤ a, Z (a - r) ∈ beside (cycIdeal Q lam ν) {i} := fun r => by
    induction r with
    | zero => exact fun _ => hB
    | succ r ih =>
      intro hr
      have h4 := hD (a - (r + 1)) (by omega)
      rw [show a - (r + 1) + 1 = a - r by omega] at h4
      have h5 := sub_mem (sub_mem (Ideal.mul_mem_left _ (dotAt Q (ν + {i}) (Multiset.card ν -
        (a - r))) (ih (by omega))) (mul_juxt_mem_beside (ih (by omega)) (1 ⊗ₜ dotAt Q {i} 0))) h4
      rwa [sub_sub_cancel] at h5
  have h4 := hdown a le_rfl
  rw [Nat.sub_self, hZ0, ← juxt_tmul_one_eq_juxtFirst] at h4
  refine hvJ (mem_of_juxt_mem_beside c hpos (fun a b hab => ⟨hQ0 a b hab, hQ a b⟩) ?_ h4)
  rw [← map_one (dotHom Q i)]
  exact fun h5 => one_ne_zero ((dotHom_bijective Q i).injective (h5.trans (map_zero _).symm))

end KLR.Extremal
