/-
The relations of the Fuss–Catalan algebras between neighbouring levels, in one order and in both.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalanWords
import Canon.Published.TemperleyLieb.FussCatalanFamily

/-!
# One-sided and two-sided families of Fuss–Catalan projections

Let `e j` and `f j` be two families of idempotents of an algebra. Of the relations between two
neighbouring levels, `TemperleyLiebB.FussCatalanWords.IsFamily` asks for those in which the
projection of the upper level stands on both sides of one of the lower level, and
`Published.TemperleyLieb.IsFussCatalanFamily` also for those in which the projection of the lower
level stands on both sides. The first numbers the levels from `0` and has arbitrary constants, the
second numbers them from `1` and has the constants `s * t` and `s`, `t`, `s`, ….

## Main results

* `Published.Links.FussCatalanFamily.isFussCatalanFamily_iff`: a family satisfies the two-sided
  relations if and only if it satisfies the one-sided relations in both orders of the levels.
* `Published.Links.FussCatalanFamily.isFussCatalanFamily_of_isMarkovTrace`: one order is enough if a
  Markov trace of the family vanishes on no idempotent other than `0`.
* `Published.Links.FussCatalanFamily.exists_isFamily_not_isFussCatalanFamily`: in general one order
  is not enough.
* `Published.Links.FussCatalanFamily.eq_fussCatalanWeight`: the constants of a family of non-zero
  projections are `s * t` and `s`, `t`, `s`, ….
-/

namespace Published.Links.FussCatalanFamily

open TemperleyLieb TemperleyLiebB.FussCatalanWords

section CommRing

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- A family with the one-sided relations satisfies the two-sided relations if it also satisfies
those in which a projection of the lower level stands on both sides of one of the upper level. -/
theorem isFussCatalanFamily_of_isFamily {s t : K} {N : ℕ} {e f : ℕ → A}
    (h : IsFamily (s * t) (fun j => fussCatalanWeight s t (j + 1)) N (fun j => e (j + 1))
      (fun j => f (j + 1)))
    (h' : ∀ i, i + 1 < N → e (i + 1) * e (i + 2) * e (i + 1) = (s * t) • e (i + 1) ∧
      e (i + 1) * f (i + 2) * e (i + 1) = fussCatalanWeight s t (i + 2) • e (i + 1) ∧
      f (i + 1) * e (i + 2) * f (i + 1) =
        fussCatalanWeight s t (i + 1) • (f (i + 1) * f (i + 2))) :
    IsFussCatalanFamily s t (N + 1) e f := by
  have hcomm : ∀ i < N, ∀ j < N, Commute (f (i + 1)) (f (j + 1)) := by
    intro i hi j hj
    obtain hij | rfl | rfl | rfl | hij :
        i + 2 ≤ j ∨ j = i + 1 ∨ i = j ∨ i = j + 1 ∨ j + 2 ≤ i := by omega
    · exact (h.far i j hij hj _ (.inr rfl)).2
    · exact h.f_comm i hj
    · exact .refl _
    · exact (h.f_comm j hi).symm
    · exact (h.far j i hij hi _ (.inr rfl)).2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨hi, hi'⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact ⟨h.e_mul_e i (by omega), h.f_mul_f i (by omega)⟩
  · rintro _ ⟨hi, hi'⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact ⟨h.e_mul_f i (by omega), h.f_mul_e i (by omega)⟩
  · rintro _ ⟨hi, hi'⟩ _ ⟨hj, hj'⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact hcomm i (by omega) j (by omega)
  · rintro _ ⟨hi, hi'⟩ _ ⟨hj, hj'⟩ hij
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rcases hij with hij | hij
    · exact h.far i j (by omega) (by omega) _ (.inl rfl)
    · exact ⟨(h.far j i (by omega) (by omega) _ (.inl rfl)).1.symm,
        (h.far j i (by omega) (by omega) _ (.inr rfl)).1.symm⟩
  · rintro i ⟨hi, hi'⟩ j ⟨hj, hj'⟩ (rfl | rfl)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact h' i (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
      refine ⟨h.e_e_e j (by omega), h.e_f_e j (by omega), ?_⟩
      rw [(hcomm (j + 1) (by omega) j (by omega)).eq]
      exact h.f_e_f j (by omega)

/-- The projections `e 1, …, e N` and `f 1, …, f N` satisfy the relations of
`Published.TemperleyLieb.IsFussCatalanFamily` with the weights `s` and `t` if and only if they
satisfy those of `TemperleyLiebB.FussCatalanWords.IsFamily`, with the constants `s * t` and
`s, t, s, …`, both in their order and in the reverse order. -/
theorem isFussCatalanFamily_iff (s t : K) (N : ℕ) (e f : ℕ → A) :
    IsFussCatalanFamily s t (N + 1) e f ↔
      IsFamily (s * t) (fun j => fussCatalanWeight s t (j + 1)) N (fun j => e (j + 1))
        (fun j => f (j + 1)) ∧
      IsFamily (s * t) (fun j => fussCatalanWeight s t (N - j)) N (fun j => e (N - j))
        (fun j => f (N - j)) := by
  constructor
  · intro h
    have key : ∀ g : ℕ → ℕ, (∀ j < N, g j ∈ Set.Ico 1 (N + 1)) →
        (∀ j, j + 1 < N → g j = g (j + 1) + 1 ∨ g (j + 1) = g j + 1) →
        (∀ i j, i + 2 ≤ j → j < N → g i + 2 ≤ g j ∨ g j + 2 ≤ g i) →
        IsFamily (s * t) (fun j => fussCatalanWeight s t (g j)) N (fun j => e (g j))
          (fun j => f (g j)) := by
      intro g h1 h2 h3
      refine ⟨fun j hj => (h.isIdempotentElem _ (h1 j hj)).1,
        fun j hj => (h.isIdempotentElem _ (h1 j hj)).2, fun j hj => (h.mul_eq _ (h1 j hj)).1,
        fun j hj => (h.mul_eq _ (h1 j hj)).2,
        fun j hj => (h.mul_mul_eq _ (h1 _ hj) _ (h1 j (by omega)) (h2 j hj)).1,
        fun j hj => (h.mul_mul_eq _ (h1 _ hj) _ (h1 j (by omega)) (h2 j hj)).2.1,
        fun j hj => ?_, fun j hj => h.commute _ (h1 _ (by omega)) _ (h1 _ hj), ?_⟩
      · rw [(h.commute _ (h1 j (by omega)) _ (h1 _ hj)).eq]
        exact (h.mul_mul_eq _ (h1 _ hj) _ (h1 j (by omega)) (h2 j hj)).2.2
      · rintro i j hij hj _ (rfl | rfl)
        · exact h.commute_of_two_le _ (h1 i (by omega)) _ (h1 j hj) (h3 i j hij hj)
        · exact ⟨(h.commute_of_two_le _ (h1 j hj) _ (h1 i (by omega)) (h3 i j hij hj).symm).2.symm,
            h.commute _ (h1 i (by omega)) _ (h1 j hj)⟩
    exact ⟨key (· + 1) (fun j hj => ⟨by omega, by omega⟩) (fun j hj => by omega) (by omega),
      key (N - ·) (fun j hj => ⟨by omega, by omega⟩) (fun j hj => by omega) (by omega)⟩
  · rintro ⟨h, h'⟩
    refine isFussCatalanFamily_of_isFamily h fun i hi => ?_
    obtain ⟨m, hm, h1, h2⟩ : ∃ m, m + 1 < N ∧ N - m = i + 2 ∧ N - (m + 1) = i + 1 :=
      ⟨N - (i + 2), by omega, by omega, by omega⟩
    have h3 := h'.e_e_e m hm
    have h4 := h'.e_f_e m hm
    have h5 := h'.f_e_f m hm
    rw [(h'.f_comm m hm).eq] at h5
    simp only [h1, h2] at h3 h4 h5
    exact ⟨h3, h4, h5⟩

/-- The one-sided relations do not imply the two-sided ones: if `s * t ≠ 0`, then two levels with
the projections `1` and `0` satisfy the first and not the second. -/
theorem exists_isFamily_not_isFussCatalanFamily {K : Type*} [CommRing K] {s t : K}
    (hst : s * t ≠ 0) : ∃ e f : ℕ → K,
      IsFamily (s * t) (fun j => fussCatalanWeight s t (j + 1)) 2 (fun j => e (j + 1))
        (fun j => f (j + 1)) ∧ ¬ IsFussCatalanFamily s t 3 e f := by
  refine ⟨Pi.single 1 1, Pi.single 1 1, ?_, fun h => hst ?_⟩
  · constructor <;> intro j hj
    case far => omega
    case f_comm => exact .all _ _
    all_goals
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals first | omega | simp
  · simpa using ((h.mul_mul_eq 1 (by simp) 2 (by simp) (.inl rfl)).1).symm

/-- The constants of a family satisfy `τ = p j * p (j + 1)` on the projection `e (j + 1)`. -/
theorem smul_eq_smul {τ : K} {p : ℕ → K} {N : ℕ} {e f : ℕ → A} (h : IsFamily τ p N e f) {j : ℕ}
    (hj : j + 1 < N) : τ • e (j + 1) = (p j * p (j + 1)) • e (j + 1) := by
  have h1 := congrArg (fun x => e (j + 1) * x * e (j + 1)) (h.f_e_f j hj)
  simp only [mul_smul_comm, smul_mul_assoc] at h1
  have h2 : e (j + 1) * (f (j + 1) * e j * f (j + 1)) * e (j + 1) = τ • e (j + 1) := by
    rw [← h.e_e_e j hj, mul_assoc (f (j + 1)), ← mul_assoc (e (j + 1)), h.e_mul_f _ hj,
      ← mul_assoc, mul_assoc _ (f (j + 1)), h.f_mul_e _ hj]
  rw [h2, ← mul_assoc, mul_assoc _ (f (j + 1)), h.f_mul_e _ hj, h.e_f_e j hj, smul_smul] at h1
  rw [h1, mul_comm]

end CommRing

/-- The constants `τ ≠ 0` and `p` of a family of at least two levels are `s * t` and `s, t, s, …`
for `s = p 0` and `t = p 1`, if no projection `e j` above the lowest level is `0`. -/
theorem eq_fussCatalanWeight {K A : Type*} [Field K] [Ring A] [Algebra K A] {τ : K} {p : ℕ → K}
    {N : ℕ} {e f : ℕ → A} (h : IsFamily τ p N e f) (hτ : τ ≠ 0) (hN : 1 < N)
    (he : ∀ j, j + 1 < N → e (j + 1) ≠ 0) :
    τ = p 0 * p 1 ∧ ∀ j < N, p j = fussCatalanWeight (p 0) (p 1) (j + 1) := by
  have key (j : ℕ) (hj : j + 1 < N) : τ = p j * p (j + 1) :=
    smul_left_injective K (he j hj) (smul_eq_smul h hj)
  refine ⟨key 0 hN, fun j hj => ?_⟩
  induction j using Nat.twoStepInduction with
  | zero => simp [fussCatalanWeight]
  | one => simp [fussCatalanWeight]
  | more j h1 _ =>
    have h2 : p (j + 2) = p j := by
      have h3 := key j (by omega)
      have h4 := key (j + 1) hj
      have h5 : p (j + 1) ≠ 0 := fun h0 => hτ (by rw [h3, h0, mul_zero])
      rw [h3, mul_comm] at h4
      exact (mul_left_cancel₀ h5 h4).symm
    rw [h2, h1 (by omega)]
    simp [fussCatalanWeight, Nat.odd_add, show Even 2 from even_two]

/-- If a Markov trace of a family with the one-sided relations vanishes on no idempotent other than
`0`, then the family satisfies the two-sided relations. -/
theorem isFussCatalanFamily_of_isMarkovTrace {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) {N : ℕ} {e f : ℕ → A} {tr : A →ₗ[K] K}
    (h : IsFamily (s * t) (fun j => fussCatalanWeight s t (j + 1)) N (fun j => e (j + 1))
      (fun j => f (j + 1)))
    (htr : IsMarkovTrace (s * t) (fun j => fussCatalanWeight s t (j + 1)) N (fun j => e (j + 1))
      (fun j => f (j + 1)) tr)
    (h0 : ∀ q ∈ wordAlg K (fun j => e (j + 1)) (fun j => f (j + 1)) N, IsIdempotentElem q →
      tr q = 0 → q = 0) :
    IsFussCatalanFamily s t (N + 1) e f := by
  have hw (j : ℕ) : fussCatalanWeight s t j ≠ 0 := by
    unfold fussCatalanWeight
    split_ifs
    exacts [hs, ht]
  have hww (j : ℕ) : fussCatalanWeight s t j * fussCatalanWeight s t (j + 1) = s * t := by
    unfold fussCatalanWeight
    by_cases hj : Odd j
    · simp [hj, Nat.odd_add_one]
    · simp [hj, Nat.odd_add_one, mul_comm]
  have hmem {j : ℕ} (hj : j < N) := mem_wordAlg (K := K) (e := fun j => e (j + 1))
    (f := fun j => f (j + 1)) hj
  -- an idempotent below another one with the same trace
  have key {p q : A} (hp : p ∈ wordAlg K (fun j => e (j + 1)) (fun j => f (j + 1)) N)
      (hq : q ∈ wordAlg K (fun j => e (j + 1)) (fun j => f (j + 1)) N) (hpp : p * p = p)
      (hqq : q * q = q) (hpq : p * q = q) (hqp : q * p = q) (htr' : tr q = tr p) : q = p := by
    refine (sub_eq_zero.1 (h0 _ (sub_mem hp hq) ?_ (by rw [map_sub, htr', sub_self]))).symm
    rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hpp, hqq, hpq, hqp, sub_self, sub_zero]
  refine isFussCatalanFamily_of_isFamily h fun i hi => ?_
  have hi' : i < N := by omega
  obtain ⟨hE, hF⟩ := hmem hi'
  obtain ⟨hE', hF'⟩ := hmem hi
  obtain ⟨mE, mF⟩ := mem_wordAlg (K := K) (e := fun j => e (j + 1)) (f := fun j => f (j + 1))
    (Nat.lt_succ_self i)
  have ee := h.e_mul_e i hi'
  have ff := h.f_mul_f i hi'
  have ef := h.e_mul_f i hi'
  have fe := h.f_mul_e i hi'
  have fe' := h.f_mul_e (i + 1) hi
  have ef' := h.e_mul_f (i + 1) hi
  have r1 := h.e_e_e i hi
  have r2 := h.e_f_e i hi
  have r3 := h.f_e_f i hi
  have fc := h.f_comm i hi
  have t1 := htr.markov_e (i + 1) hi _ mE
  have t2 := htr.markov_f (i + 1) hi _ mE
  have t3 := htr.markov_e (i + 1) hi _ mF
  have t4 := htr.markov_f (i + 1) hi _ mF
  have c1 := htr.comm _ (mul_mem hE hE') _ hE
  have c2 := htr.comm _ (mul_mem hE hF') _ hE
  have c3 := htr.comm _ (mul_mem hF hE') _ hF
  have ff' := h.f_mul_f (i + 1) hi
  have w := hww (i + 1)
  have wa := hw (i + 1)
  have wb := hw (i + 2)
  clear h htr hww hw hmem
  generalize fussCatalanWeight s t (i + 1) = a at *
  generalize fussCatalanWeight s t (i + 2) = b at *
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  generalize e (i + 1) = E at *
  generalize e (i + 2) = E' at *
  generalize f (i + 1) = F at *
  generalize f (i + 2) = F' at *
  have hst := mul_ne_zero hs ht
  refine ⟨?_, ?_, ?_⟩
  · rw [← inv_smul_eq_iff₀ hst]
    refine key hE (Subalgebra.smul_mem _ (mul_mem (mul_mem hE hE') hE) _) ee ?_ ?_ ?_ ?_
    · rw [smul_mul_smul_comm, show E * E' * E * (E * E' * E) = E * (E' * (E * E) * E') * E by
        simp only [mul_assoc], ee, r1, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc,
        inv_mul_cancel₀ hst, mul_one]
    · rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ee]
    · rw [smul_mul_assoc, mul_assoc _ E, ee]
    · rw [map_smul, c1, ← mul_assoc, ee, t1, smul_eq_mul, inv_mul_cancel_left₀ hst]
  · rw [← inv_smul_eq_iff₀ wb]
    refine key hE (Subalgebra.smul_mem _ (mul_mem (mul_mem hE hF') hE) _) ee ?_ ?_ ?_ ?_
    · rw [smul_mul_smul_comm, show E * F' * E * (E * F' * E) = E * (F' * (E * E) * F') * E by
        simp only [mul_assoc], ee, r3, mul_smul_comm, smul_mul_assoc, smul_smul, ← mul_assoc, ef,
        mul_assoc b⁻¹, inv_mul_cancel₀ wb, mul_one]
    · rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ee]
    · rw [smul_mul_assoc, mul_assoc _ E, ee]
    · rw [map_smul, c2, ← mul_assoc, ee, t2, smul_eq_mul, inv_mul_cancel_left₀ wb]
  · rw [← inv_smul_eq_iff₀ wa]
    refine key (mul_mem hF hF') (Subalgebra.smul_mem _ (mul_mem (mul_mem hF hE') hF) _)
      ?_ ?_ ?_ ?_ ?_
    · exact IsIdempotentElem.mul_of_commute fc ff ff'
    · rw [smul_mul_smul_comm, show F * E' * F * (F * E' * F) = F * (E' * (F * F) * E') * F by
        simp only [mul_assoc], ff, r2, mul_smul_comm, smul_mul_assoc, smul_smul,
        mul_assoc a⁻¹, inv_mul_cancel₀ wa, mul_one]
    · rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc F, ← fc.eq, ← mul_assoc, ff,
        mul_assoc F, fe']
    · rw [smul_mul_assoc, fc.eq, mul_assoc _ F, ← fc.eq, ← mul_assoc F F, ff, fc.eq, ← mul_assoc,
        mul_assoc F, ef']
    · rw [map_smul, c3, ← mul_assoc, ff, t3, t4, ← w, smul_eq_mul, mul_assoc a,
        inv_mul_cancel_left₀ wa]

end Published.Links.FussCatalanFamily
