import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.WStendhalExamples

/-!
# Red strands labelled `1` and `0` with one kind of black strand

With one letter, let the left red strand have the label `1` and the right one the label `0`. Two
black strands leave nothing. One black strand leaves the matrices of size two: it may stand
between the red strands or on the right of both, and slides freely from one place to the other.

## Main results

* `KhovanovStudies.WebsterNegativeCrossing.subsingleton_one_zero`: two strands leave nothing.
* `KhovanovStudies.WebsterNegativeCrossing.exists_corner_one_zero`: with one strand the idempotent
  of the arrangement on the right has scalar corner and is full.
-/

universe u v

namespace KhovanovStudies.WebsterNegativeCrossing

open KLR WStendhalExamples
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 2 → I → ℕ) {ν : Multiset I}

/-- A black strand on the left of the first of two red strands is leftmost. -/
theorem isViolated_of_kappa_zero_ne_zero (s : StendhalTriple lam ν) (hs : (s.kappa 0 : ℕ) ≠ 0) :
    s.IsViolated := by
  have hlt := (s.kappa 0).isLt
  refine ⟨⟨0, by omega⟩, fun m => ?_⟩
  have hle := Fin.le_def.1 (s.kappa.monotone (Fin.zero_le m))
  show 0 < (s.kappa m : ℕ)
  omega

/-- A dot on a strand that stands leftmost between the red strands is zero. -/
theorem dot_between_eq_zero (h0 : ∀ i, lam 0 i = 1) (s : StendhalTriple lam ν)
    (hs0 : (s.kappa 0 : ℕ) = 0) (hs1 : 0 < (s.kappa 1 : ℕ)) (a : Fin (Multiset.card ν))
    (ha : (a : ℕ) = 0) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) = 0 := by
  have hlt := (s.kappa 1).isLt
  obtain ⟨t, hst⟩ := s.exists_step 0 (by omega) fun m hm => by
    fin_cases m
    · exact absurd hm (lt_irrefl _)
    · rw [Fin.lt_def, hs0]
      exact hs1
  have e := TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q lam hst
    (isViolated_of_kappa_zero_ne_zero lam t (by rw [hst.2.1]; omega))
  have ea : hst.strand = a := Fin.ext (by rw [ha]; exact hs0)
  rwa [h0, pow_one, ea, StendhalAlgebra.dot_mul_idem] at e

/-- With two black strands nothing is left. -/
theorem subsingleton_one_zero [Subsingleton I] (h0 : ∀ i, lam 0 i = 1) (h1 : ∀ i, lam 1 i = 0)
    (hν : 2 ≤ Multiset.card ν) : Subsingleton (TensorProductAlgebra Q lam ν) := by
  classical
  suffices h : ∀ (j : ℕ) (s : StendhalTriple lam ν), Multiset.card ν - (s.kappa 1 : ℕ) = j →
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.idem Q lam s) = 0 from
    subsingleton_of_zero_eq_one ((TensorProductAlgebra.sum_idem Q lam).symm.trans
      (Finset.sum_eq_zero fun s _ => h _ s rfl)).symm
  intro j
  induction j with
  | zero =>
    intro s hs
    by_cases h : (s.kappa 0 : ℕ) = 0
    swap
    · exact TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam
        (isViolated_of_kappa_zero_ne_zero lam s h)
    have hlt := (s.kappa 1).isLt
    let a : Fin (Multiset.card ν - 1) := ⟨0, by omega⟩
    have hadj : s.Adjacent a := fun m => by
      show (s.kappa m : ℕ) ≠ 0 + 1
      fin_cases m
      · show (s.kappa 0 : ℕ) ≠ 0 + 1
        omega
      · show (s.kappa 1 : ℕ) ≠ 0 + 1
        omega
    have heq : s.seq (lo a) = s.seq (hi a) := Subsingleton.elim _ _
    have hd : (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.dot Q lam (lo a) s) = 0 :=
      dot_between_eq_zero Q lam h0 s h (by omega) (lo a) rfl
    have hcc : (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.cross Q lam a s hadj) *
        (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.cross Q lam a s hadj) = 0 := by
      have e := congrArg (TensorProductAlgebra.mk Q lam)
        (StendhalAlgebra.cross_mul_cross_of_eq Q lam hadj heq)
      simp only [StendhalTriple.swap_eq_self heq] at e
      rwa [map_mul, map_zero] at e
    have e1 := congrArg (TensorProductAlgebra.mk Q lam)
      (StendhalAlgebra.cross_mul_dot_lo_of_eq Q lam hadj heq)
    have e2 := congrArg (TensorProductAlgebra.mk Q lam)
      (StendhalAlgebra.cross_mul_dot_hi_of_eq Q lam hadj heq)
    rw [map_add, map_mul, map_mul, hd, mul_zero, eq_comm, add_eq_zero_iff_eq_neg'] at e1
    rw [map_add, map_mul, map_mul, hd, zero_mul, add_eq_zero_iff_eq_neg'] at e2
    have ee := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem_mul_idem Q lam s)
    rw [map_mul] at ee
    rw [← ee]
    nth_rw 1 [e1]
    rw [e2, neg_mul_neg, mul_assoc,
      ← mul_assoc ((TensorProductAlgebra.mk Q lam) _) ((TensorProductAlgebra.mk Q lam) _)
        ((TensorProductAlgebra.mk Q lam) _), hcc, zero_mul, mul_zero]
  | succ j ih =>
    intro s hs
    by_cases h : (s.kappa 0 : ℕ) = 0
    swap
    · exact TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam
        (isViolated_of_kappa_zero_ne_zero lam s h)
    obtain ⟨t, hst⟩ := s.exists_step 1 (by omega) fun m hm => by
      fin_cases m <;> simp at hm
    have e := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.down_mul_up Q lam hst)
    rw [h1, pow_zero, one_mul, map_mul, ← StendhalAlgebra.idem_mul_up Q lam hst, map_mul,
      ih t (by rw [hst.2.1]; omega), zero_mul, mul_zero] at e
    exact e.symm

/-- With one letter an arrangement of one black strand is determined by where it stands. -/
theorem eq_of_kappa_eq [Subsingleton I] {i : I} (s t : StendhalTriple lam ({i} : Multiset I))
    (e0 : (s.kappa 0 : ℕ) = t.kappa 0) (e1 : (s.kappa 1 : ℕ) = t.kappa 1) : s = t :=
  StendhalTriple.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
    (OrderHom.ext _ _ (funext fun m => Fin.ext (by fin_cases m <;> assumption)))

/-- With one black strand the idempotent of the arrangement on the right of both red strands has
scalar corner and is full. -/
theorem exists_corner_one_zero [Subsingleton I] (i : I) (h0 : ∀ i, lam 0 i = 1)
    (h1 : ∀ i, lam 1 i = 0) :
    (∀ z : TensorProductAlgebra Q lam ({i} : Multiset I), ∃ r : k,
      TensorProductAlgebra.idem Q lam (last lam i) * z *
          TensorProductAlgebra.idem Q lam (last lam i) =
        algebraMap k _ r * TensorProductAlgebra.idem Q lam (last lam i)) ∧
    ∃ l : List (TensorProductAlgebra Q lam ({i} : Multiset I) ×
        TensorProductAlgebra Q lam ({i} : Multiset I)),
      (l.map fun q => q.1 * TensorProductAlgebra.idem Q lam (last lam i) * q.2).sum = 1 := by
  classical
  let s₀ := last lam i
  let s₁ := middle lam i
  let π := TensorProductAlgebra.mk Q lam (ν := ({i} : Multiset I))
  have hst : s₀.Step 1 s₁ :=
    ⟨rfl, rfl, fun m hm => by fin_cases m <;> first | rfl | exact absurd rfl hm⟩
  let e := π (StendhalAlgebra.idem Q lam s₀)
  let e' := π (StendhalAlgebra.idem Q lam s₁)
  let U := π (StendhalAlgebra.up Q lam hst)
  let V := π (StendhalAlgebra.down Q lam hst)
  have ne01 : s₀ ≠ s₁ := hst.ne
  have hee : e * e = e := by rw [← map_mul, StendhalAlgebra.idem_mul_idem]
  have hee' : e * e' = 0 := by
    rw [← map_mul, StendhalAlgebra.idem_mul_idem_of_ne Q lam ne01, map_zero]
  have he'e : e' * e = 0 := by
    rw [← map_mul, StendhalAlgebra.idem_mul_idem_of_ne Q lam ne01.symm, map_zero]
  have hU : e' * U = U := by rw [← map_mul, StendhalAlgebra.idem_mul_up]
  have hU' : U * e = U := by rw [← map_mul, StendhalAlgebra.up_mul_idem]
  have hV : V * e' = V := by rw [← map_mul, StendhalAlgebra.down_mul_idem]
  have hV' : e * V = V := by rw [← map_mul, StendhalAlgebra.idem_mul_down]
  have hVU : V * U = e := by
    rw [← map_mul, StendhalAlgebra.down_mul_up, h1, pow_zero, one_mul]
  have hUV : U * V = e' := by
    rw [← map_mul, StendhalAlgebra.up_mul_down, h1, pow_zero, one_mul]
  have heU : e * U = 0 := by rw [← hU, ← mul_assoc, hee', zero_mul]
  have hVe : V * e = 0 := by rw [← hV, mul_assoc, he'e, mul_zero]
  have hcases : ∀ s : StendhalTriple lam ({i} : Multiset I),
      s = s₀ ∨ s = s₁ ∨ (s.kappa 0 : ℕ) ≠ 0 := fun s => by
    have hlt := (s.kappa 1).isLt
    simp only [Multiset.card_singleton] at hlt
    by_cases hs : (s.kappa 0 : ℕ) = 0
    · rcases Nat.eq_zero_or_pos (s.kappa 1 : ℕ) with h | h
      · exact Or.inl (eq_of_kappa_eq lam s s₀ hs h)
      · exact Or.inr (Or.inl (eq_of_kappa_eq lam s s₁ hs (by show (s.kappa 1 : ℕ) = 1; omega)))
    · exact Or.inr (Or.inr hs)
  have hviol : ∀ s : StendhalTriple lam ({i} : Multiset I), (s.kappa 0 : ℕ) ≠ 0 →
      π (StendhalAlgebra.idem Q lam s) = 0 := fun s hs =>
    TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam
      (isViolated_of_kappa_zero_ne_zero lam s hs)
  have hone : e + e' = 1 := by
    refine (Finset.sum_eq_add (f := fun s => π (StendhalAlgebra.idem Q lam s)) s₀ s₁ ne01
      (fun s _ hs => hviol s ?_) (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)).symm.trans (TensorProductAlgebra.sum_idem Q lam)
    exact ((hcases s).resolve_left hs.1).resolve_left hs.2
  have hfull : (1 : TensorProductAlgebra Q lam ({i} : Multiset I)) = e + U * V := by rw [hUV, hone]
  have hdot : ∀ a s, π (StendhalAlgebra.dot Q lam a s) = 0 := by
    intro a s
    have ha : (a : ℕ) = 0 := by
      have := a.isLt
      simp only [Multiset.card_singleton] at this
      omega
    have hmid : π (StendhalAlgebra.dot Q lam a s₁) = 0 :=
      dot_between_eq_zero Q lam h0 s₁ rfl Nat.one_pos a ha
    rcases hcases s with rfl | rfl | hs
    · rw [← StendhalAlgebra.idem_mul_dot, map_mul]
      show e * _ = 0
      rw [← hVU, mul_assoc, ← map_mul, StendhalAlgebra.up_mul_dot, map_mul, hmid, zero_mul,
        mul_zero]
    · exact hmid
    · rw [← StendhalAlgebra.dot_mul_idem, map_mul, hviol s hs, mul_zero]
  have hstep : ∀ (m : Fin 2) (s t : StendhalTriple lam ({i} : Multiset I)) (h : s.Step m t),
      (t.kappa 0 : ℕ) ≠ 0 ∨ ∃ _ : m = 1, s = s₀ ∧ t = s₁ := fun m s t h => by
    have hlt := (t.kappa m).isLt
    simp only [Multiset.card_singleton] at hlt
    have h2 := h.2.1
    obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    · left
      omega
    · by_cases h0' : (t.kappa 0 : ℕ) = 0
      · right
        have hs0 : (s.kappa 0 : ℕ) = 0 := by
          rw [← h.2.2 0 (by decide)]
          exact h0'
        exact ⟨rfl, eq_of_kappa_eq lam s s₀ hs0 (by show (s.kappa 1 : ℕ) = 0; omega),
          eq_of_kappa_eq lam t s₁ h0' (by show (t.kappa 1 : ℕ) = 1; omega)⟩
      · exact Or.inl h0'
  let P (z : TensorProductAlgebra Q lam ({i} : Multiset I)) : Prop :=
    (∃ r : k, e * z * e = r • e) ∧ (∃ r : k, e * z * U = r • e) ∧
      (∃ r : k, V * z * e = r • e) ∧ ∃ r : k, V * z * U = r • e
  have hmul : ∀ {a b y x : TensorProductAlgebra Q lam ({i} : Multiset I)},
      (∃ r : k, y * a * e = r • e) → (∃ r : k, e * b * x = r • e) →
      (∃ r : k, y * a * U = r • e) → (∃ r : k, V * b * x = r • e) →
      ∃ r : k, y * (a * b) * x = r • e := by
    rintro a b y x ⟨r, hr⟩ ⟨r', hr'⟩ ⟨t, ht⟩ ⟨t', ht'⟩
    refine ⟨r * r' + t * t', ?_⟩
    have e1 : y * (a * b) * x = y * a * (e + U * V) * (b * x) := by
      rw [← hfull, mul_one, mul_assoc, mul_assoc, mul_assoc]
    have e2 : y * a * e * (b * x) = y * a * e * (e * b * x) := by
      simp only [mul_assoc]
      rw [← mul_assoc e e, hee]
    rw [e1, mul_add, add_mul, e2, hr, hr',
      show y * a * (U * V) * (b * x) = y * a * U * (V * b * x) by simp only [mul_assoc], ht, ht']
    simp only [smul_mul_smul_comm, hee, add_smul]
  let S : Subalgebra k (TensorProductAlgebra Q lam ({i} : Multiset I)) :=
    { carrier := {z | P z}
      mul_mem' := fun {a b} ha hb => ⟨hmul ha.1 hb.1 ha.2.1 hb.2.2.1,
        hmul ha.1 hb.2.1 ha.2.1 hb.2.2.2, hmul ha.2.2.1 hb.1 ha.2.2.2 hb.2.2.1,
        hmul ha.2.2.1 hb.2.1 ha.2.2.2 hb.2.2.2⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨⟨r1, x1⟩, ⟨r2, x2⟩, ⟨r3, x3⟩, r4, x4⟩ := ha
        obtain ⟨⟨t1, y1⟩, ⟨t2, y2⟩, ⟨t3, y3⟩, t4, y4⟩ := hb
        exact ⟨⟨r1 + t1, by rw [mul_add, add_mul, x1, y1, add_smul]⟩,
          ⟨r2 + t2, by rw [mul_add, add_mul, x2, y2, add_smul]⟩,
          ⟨r3 + t3, by rw [mul_add, add_mul, x3, y3, add_smul]⟩,
          r4 + t4, by rw [mul_add, add_mul, x4, y4, add_smul]⟩
      algebraMap_mem' := fun r => ⟨
        ⟨r, by rw [← Algebra.commutes, mul_assoc, hee, ← Algebra.smul_def]⟩,
        ⟨0, by rw [← Algebra.commutes, mul_assoc, heU, mul_zero, zero_smul]⟩,
        ⟨0, by rw [← Algebra.commutes, mul_assoc, hVe, mul_zero, zero_smul]⟩,
        r, by rw [← Algebra.commutes, mul_assoc, hVU, ← Algebra.smul_def]⟩ }
  have hS : ∀ x : TensorProductAlgebra Q lam ({i} : Multiset I), x ∈ S := fun x => by
    obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q lam x
    have hSe : e ∈ S := ⟨⟨1, by rw [hee, hee, one_smul]⟩, ⟨0, by rw [hee, heU, zero_smul]⟩,
      ⟨0, by rw [hVe, zero_mul, zero_smul]⟩, 0, by rw [hVe, zero_mul, zero_smul]⟩
    have hSU : U ∈ S := ⟨⟨0, by rw [heU, zero_mul, zero_smul]⟩,
      ⟨0, by rw [heU, zero_mul, zero_smul]⟩, ⟨1, by rw [hVU, hee, one_smul]⟩,
      0, by rw [hVU, heU, zero_smul]⟩
    have hSV : V ∈ S := ⟨⟨0, by rw [hV', hVe, zero_smul]⟩, ⟨1, by rw [hV', hVU, one_smul]⟩,
      ⟨0, by rw [mul_assoc, hVe, mul_zero, zero_smul]⟩,
      0, by rw [mul_assoc, hVU, hVe, zero_smul]⟩
    refine StendhalAlgebra.mem_of_generators Q lam (S.comap π) (fun s => ?_) (fun a s => ?_)
      (fun a _ _ => ?_) (fun m s t h => ?_) (fun m s t h => ?_) y
    · show π _ ∈ S
      rcases hcases s with rfl | rfl | hs
      · exact hSe
      · show e' ∈ S
        rw [← hUV]
        exact S.mul_mem hSU hSV
      · rw [hviol s hs]
        exact S.zero_mem
    · show π _ ∈ S
      rw [hdot]
      exact S.zero_mem
    · have := a.isLt
      simp only [Multiset.card_singleton] at this
      omega
    · show π _ ∈ S
      rcases hstep m s t h with ht | ⟨rfl, rfl, rfl⟩
      · rw [← StendhalAlgebra.idem_mul_up Q lam h, map_mul, hviol t ht, zero_mul]
        exact S.zero_mem
      · exact hSU
    · show π _ ∈ S
      rcases hstep m s t h with ht | ⟨rfl, rfl, rfl⟩
      · rw [← StendhalAlgebra.down_mul_idem Q lam h, map_mul, hviol t ht, mul_zero]
        exact S.zero_mem
      · exact hSV
  refine ⟨fun z => ?_, [(1, 1), (U, V)], ?_⟩
  · obtain ⟨r, hr⟩ := (hS z).1
    exact ⟨r, hr.trans (Algebra.smul_def r e)⟩
  · show 1 * e * 1 + (U * e * V + 0) = 1
    rw [one_mul, mul_one, add_zero, hU', ← hfull]

end KhovanovStudies.WebsterNegativeCrossing
