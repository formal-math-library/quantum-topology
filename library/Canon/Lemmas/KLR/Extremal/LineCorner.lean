import Canon.Lemmas.FurtherTheory.Webster.TruncatedNilHecke
import Canon.Lemmas.KLR.Extremal.Characters
import Canon.Lemmas.KLR.Extremal.Upper
import Canon.Lemmas.KLR.TailCoset

/-!
# Idempotents with a line between two copies

Between two copies of some idempotents of a quiver Hecke algebra there are only their multiples, up
to the cyclotomic ideal of a weight. Beside such an idempotent one can put the idempotent of a
divided power, as high as the weight allows, if no diagram of the other strands ends in its label.

## Main definitions

* `KLR.Extremal.IsLine`: all diagrams between two copies are multiples.

## Main results

* `KLR.Extremal.isLine_juxt_nilIdem`: one more divided power.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster QuantumGroup

/-- All diagrams between two copies of a diagram are multiples of it, up to an ideal. -/
def IsLine {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}
    (J : Ideal (KLRAlgebra Q ν)) (e : KLRAlgebra Q ν) : Prop :=
  ∀ x, ∃ r : k, e * x * e - r • e ∈ J

variable {I k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {n : I → ℕ} {ν : Multiset I} {i : I}

omit hQ in
/-- The cyclotomic ideal for equal labels. -/
theorem congr_mem_cycIdeal_iff {μ : Multiset I} (h : ν = μ) {x : KLRAlgebra Q ν} :
    congr Q h x ∈ cycIdeal Q n μ ↔ x ∈ cycIdeal Q n ν := by
  subst h
  exact Iff.rfl

omit hQ in
/-- A diagram in the ideal beside any other one is in the ideal. -/
theorem juxt_mem_cycIdeal {μ : Multiset I} {x : KLRAlgebra Q ν} (hx : x ∈ cycIdeal Q n ν)
    (y : KLRAlgebra Q μ) : juxt Q ν μ (x ⊗ₜ y) ∈ cycIdeal Q n (ν + μ) := by
  rw [juxt_tmul]
  exact Ideal.mul_mem_right _ _ (juxtFirst_mem_cycIdeal μ hx)

variable (C) in
/-- The pairing is positive on the diagonal. -/
theorem pairing_self_pos (i : I) : 0 < C.pairing i i := by
  have := C.d_pos i
  rw [CartanPairing.pairing_self C i]
  omega

variable (C Q n ν i) in
include C hQ in
/-- Some power of a dot on the last strand is in the ideal. -/
theorem exists_juxt_pow_mem :
    ∃ M, juxt Q ν {i} (1 ⊗ₜ (dotAt Q {i} 0 ^ M)) ∈ cycIdeal Q n (ν + {i}) := by
  have hpos := pairing_self_pos C i
  obtain ⟨_, ⟨M, rfl⟩, hM⟩ := (Set.infinite_range_of_injective (f := fun M : ℕ =>
    0 + M * C.pairing i i) fun a b h => by simpa [hpos.ne'] using h).exists_notMem_finite
      (finite_degree C Q n (ν + {i}))
  refine ⟨M, by_contra fun h => hM ⟨_, juxt_mem_grading Q _ (one_mem_grading _ Q ν)
    (dotAt_pow_mem_grading_singleton C.pairing M), h⟩⟩

omit hQ in
/-- Equal strands have one sequence of labels. -/
theorem splitIdem_eq_one {μ : Multiset I} (h : ∀ x ∈ ν + μ, ∀ y ∈ ν + μ, x = y) :
    splitIdem Q ν μ = 1 := by
  obtain ⟨s⟩ := Seq.nonempty ν
  obtain ⟨t⟩ := Seq.nonempty μ
  rw [← mul_one (splitIdem Q ν μ), ← idem_eq_one_of_forall_eq Q h (s.append t),
    splitIdem_mul_idem_append]

variable (C) in
include hQ in
/-- The parameters are not zero. -/
theorem parameter_ne_zero (a b : I) (hab : a ≠ b) : Q a b ≠ 0 := fun h => by
  have h1 := hQ.out.isUnit_coeff a b hab
  rw [h, MvPolynomial.coeff_zero] at h1
  exact not_isUnit_zero h1

/-- **The first dots of a divided power** that is added, beside an idempotent with a line: as many
as there are strands. -/
theorem juxt_dotAt_pow_mem {e : KLRAlgebra Q ν} (hee : e * e = e)
    (he : e ∈ grading C.pairing Q ν 0) (hline : IsLine (cycIdeal Q n ν) e)
    (h : tailIdem Q ν i 1 ∈ cycIdeal Q n ν) {m : ℕ}
    (hm : n i * C.pairing i i - 2 * (ν.map fun x => C.pairing x i).sum = m * C.pairing i i)
    (hm0 : 0 < m) : juxt Q ν (m • ({i} : Multiset I)) (e ⊗ₜ (dotAt Q _ 0 ^ m)) ∈
      cycIdeal Q n (ν + m • ({i} : Multiset I)) := by
  obtain ⟨M, hM⟩ := exists_juxt_pow_mem C Q n ν i
  have h1 := juxt_pow_mem_cycIdeal (c := C.pairing) C.symm (pairing_self_pos C)
    (parameter_ne_zero C) hQ.out.symm hee he hline h hm hM
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hm0
  suffices key : ∀ μ : Multiset I, {i} + b • {i} = μ →
      juxt Q ν μ (e ⊗ₜ (dotAt Q μ 0 ^ (0 + b + 1))) ∈ cycIdeal Q n (ν + μ) from
    key _ (by rw [zero_add, succ_nsmul'])
  rintro _ rfl
  have h2 := (congr_mem_cycIdeal_iff (add_assoc ν {i} (b • ({i} : Multiset I)))).2
    (juxt_mem_cycIdeal h1 (1 : KLRAlgebra Q (b • ({i} : Multiset I))))
  rwa [juxt_assoc, juxt_tmul_one_eq_juxtFirst, ← mul_one (dotAt Q {i} 0 ^ _),
    ← dotAt_pow_mul_juxtFirst (by simp), juxtFirst_one, splitIdem_eq_one, mul_one] at h2
  rw [← succ_nsmul']
  exact forall_eq_nsmul_singleton i _

omit hQ in
/-- Further equal strands. -/
theorem tailIdem_mem_cycIdeal (h : tailIdem Q ν i 1 ∈ cycIdeal Q n ν) (a : ℕ) {μ : Multiset I}
    (hμ : ν + a • {i} = μ) : tailIdem Q μ i (a + 1) ∈ cycIdeal Q n μ := by
  induction a generalizing μ with
  | zero =>
    obtain rfl : ν = μ := by rw [← hμ, zero_nsmul, add_zero]
    exact h
  | succ a ih =>
    obtain rfl : ν + a • {i} + {i} = μ := by rw [← hμ, succ_nsmul, add_assoc]
    rw [← juxtFirst_tailIdem]
    exact juxtFirst_mem_cycIdeal {i} (ih rfl)

include hQ in
/-- **Strands can be added** as long as the weight is positive. -/
theorem tailIdem_notMem_cycIdeal (h0 : (1 : KLRAlgebra Q ν) ∉ cycIdeal Q n ν)
    (h : tailIdem Q ν i 1 ∈ cycIdeal Q n ν) {m : ℕ}
    (hm : n i * C.pairing i i - 2 * (ν.map fun x => C.pairing x i).sum = m * C.pairing i i) {a : ℕ}
    (ha : a ≤ m) {μ : Multiset I} (hμ : ν + a • {i} = μ) :
    tailIdem Q μ i a ∉ cycIdeal Q n μ := by
  induction a generalizing μ with
  | zero =>
    obtain rfl : ν = μ := by rw [← hμ, zero_nsmul, add_zero]
    rwa [tailIdem_zero]
  | succ a ih =>
    obtain rfl : ν + a • {i} + {i} = μ := by rw [← hμ, succ_nsmul, add_assoc]
    refine tailIdem_notMem (c := C.pairing) C.symm (pairing_self_pos C) (parameter_ne_zero C)
      hQ.out.symm (ih (by omega) rfl) (tailIdem_mem_cycIdeal h a rfl) ?_
    have h1 := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℤ).2 (Nat.lt_of_succ_le ha))
      (pairing_self_pos C i)
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
    linarith

/-- **One more divided power** beside an idempotent with a line. -/
theorem isLine_juxt_nilIdem {e : KLRAlgebra Q ν} (hee : e * e = e)
    (he : e ∈ grading C.pairing Q ν 0) (hline : IsLine (cycIdeal Q n ν) e)
    (h : tailIdem Q ν i 1 ∈ cycIdeal Q n ν) {m : ℕ}
    (hm : n i * C.pairing i i - 2 * (ν.map fun x => C.pairing x i).sum = m * C.pairing i i) :
    IsLine (cycIdeal Q n (ν + m • ({i} : Multiset I)))
      (juxt Q ν (m • ({i} : Multiset I)) (e ⊗ₜ nilIdem Q i m)) := fun x => by
  have hmem : ∀ x ∈ m • ({i} : Multiset I), x = i := fun x hx =>
    Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hx).2
  have hcard : Multiset.card (m • ({i} : Multiset I)) = m := by simp
  let J := cycIdeal Q n (ν + m • ({i} : Multiset I))
  let f : KLRAlgebra Q (m • ({i} : Multiset I)) →ₙₐ[k]
      KLRAlgebra Q (ν + m • ({i} : Multiset I)) ⧸ J :=
    (Ideal.Quotient.mkₐ k J : _ →ₙₐ[k] _).comp ((juxt Q ν _).comp (tmulLeftHom e hee))
  have hf : ∀ b, ∃ r : k, f (nilIdem Q i m * b * nilIdem Q i m) = r • f (nilIdem Q i m) := by
    intro b
    obtain ⟨r, hr⟩ := FurtherTheory.Webster.exists_map_longCross_mul_eq_smul Q hmem C.pairing
      (pairing_self_pos C i) f (fun h0 => by
        rw [hcard] at h0 ⊢
        exact Ideal.Quotient.eq_zero_iff_mem.2 (juxt_dotAt_pow_mem hee he hline h hm h0))
      (b * stairDots Q _)
    refine ⟨r, ?_⟩
    have h1 : nilIdem Q i m * b * nilIdem Q i m =
        stairDots Q _ * (longCross Q _ * (b * stairDots Q _) * longCross Q _) := by
      simp only [nilIdem, mul_assoc]
    rw [h1, map_mul, hr, mul_smul_comm, ← map_mul]
    rfl
  obtain ⟨t, ht⟩ := exists_juxt_smul_eq_of_tailIdem_smul Q ν i m x
  obtain ⟨e', he'⟩ : ∃ e', e' = juxt Q ν (m • ({i} : Multiset I)) (e ⊗ₜ nilIdem Q i m) := ⟨_, rfl⟩
  have hP : splitIdem Q ν (m • ({i} : Multiset I)) * e' = e' := by
    rw [he', splitIdem_mul_juxt]
  have h1 := ht (KLRAlgebra Q (ν + m • ({i} : Multiset I)) ⧸ J) (fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (J.mul_mem_right _ (tailIdem_mem_cycIdeal h m rfl))) (Ideal.Quotient.mk J e')
    (congrArg (Ideal.Quotient.mk J) hP)
  have h2 : splitIdem Q ν (m • ({i} : Multiset I)) * (x * e') -
    juxt Q ν (m • ({i} : Multiset I)) t * e' ∈ J := Ideal.Quotient.eq.1 h1
  have h3 := J.mul_mem_left e' h2
  rw [mul_sub, ← mul_assoc e', he', juxt_mul_splitIdem, ← he', ← mul_assoc] at h3
  suffices key : ∃ r : k, e' * (juxt Q ν (m • ({i} : Multiset I)) t * e') - r • e' ∈ J by
    obtain ⟨r, hr⟩ := key
    exact ⟨r, by rw [← he']; simpa using J.add_mem h3 hr⟩
  clear h1 h2 h3 ht
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨r, hr⟩ := hline a
    obtain ⟨r', hr'⟩ := hf b
    refine ⟨r * r', ?_⟩
    rw [he', ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, ← mul_assoc]
    have h1 := juxt_mem_cycIdeal hr (nilIdem Q i m * b * nilIdem Q i m)
    have h2 : juxt Q ν (m • ({i} : Multiset I)) (e ⊗ₜ (nilIdem Q i m * b * nilIdem Q i m)) -
        r' • juxt Q ν (m • ({i} : Multiset I)) (e ⊗ₜ nilIdem Q i m) ∈ J := Ideal.Quotient.eq.1 hr'
    have h3 := J.add_mem h1 (Submodule.smul_of_tower_mem J r h2)
    rwa [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_sub, map_smul, smul_sub,
      sub_add_sub_cancel, smul_smul] at h3
  | add t t' h h' =>
    obtain ⟨r, hr⟩ := h
    obtain ⟨r', hr'⟩ := h'
    refine ⟨r + r', ?_⟩
    rw [map_add, add_mul, mul_add, add_smul, add_sub_add_comm]
    exact J.add_mem hr hr'

end KLR.Extremal
