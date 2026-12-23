import Canon.Lemmas.KLR.Tail

/-!
# The idempotents of the sequences ending in `j^n`

For `ν ∈ ℕ[I]`, a colour `j` and `n : ℕ`, the element `KLRAlgebra.tailIdem Q ν j n` of `R(ν)` is
the sum of the idempotents `1_i` over the sequences `i` of content `ν` whose last `n` entries are
`j`.  This file identifies it with the idempotent `1_{ν',nj}` when `ν = ν' + n j`, and shows that
a nonzero module over `R(ν)`, `ν ≠ 0`, has a colour `j` and a largest `n ≥ 1` such that
`tailIdem Q ν j n` does not act by zero on it.

## Main statements

* `KLRAlgebra.tailIdem_add_nsmul`: on `R(ν' + n j)` the idempotent of the sequences ending in
  `j^n` is `1_{ν',nj}`.
* `KLRAlgebra.exists_eq_add_of_tailIdem_ne_zero`: if a sequence of content `ν` ends in `j^n`,
  then `ν = ν' + n j`.
* `KLRAlgebra.exists_tail`: the last colour and its largest multiplicity in a nonzero module.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u}

/-- The values of a function on `m + n` positions, counted with multiplicities: those on the
first `m` positions together with those on the last `n`. -/
theorem map_univ_val_fin_add {m n : ℕ} (f : Fin (m + n) → I) :
    (univ : Finset (Fin (m + n))).val.map f =
      (univ : Finset (Fin m)).val.map (fun a => f (Fin.castAdd n a)) +
        (univ : Finset (Fin n)).val.map fun b => f (Fin.natAdd m b) := by
  have h : f = Fin.append (fun a => f (Fin.castAdd n a)) fun b => f (Fin.natAdd m b) := by
    funext c
    refine Fin.addCases (fun a => ?_) (fun b => ?_) c
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  calc (univ : Finset (Fin (m + n))).val.map f
      = (univ : Finset (Fin (m + n))).val.map
          (Fin.append (fun a => f (Fin.castAdd n a)) fun b => f (Fin.natAdd m b)) := by rw [← h]
    _ = (univ : Finset (Fin m)).val.map (fun a => f (Fin.castAdd n a)) +
          (univ : Finset (Fin n)).val.map fun b => f (Fin.natAdd m b) := by
      rw [Fin.univ_val_map, List.ofFn_fin_append, ← Multiset.coe_add, ← Fin.univ_val_map,
        ← Fin.univ_val_map]

variable {ν ν' : Multiset I}

/-- The values of a function on the positions of a sequence of content `ν + ν'`, counted with
multiplicities: those on the first part together with those on the second part. -/
theorem map_univ_val_card_add (s : Fin (Multiset.card (ν + ν')) → I) :
    (univ : Finset (Fin (Multiset.card (ν + ν')))).val.map s =
      (univ : Finset (Fin (Multiset.card ν))).val.map (fun a => s (posLeft ν ν' a)) +
        (univ : Finset (Fin (Multiset.card ν'))).val.map fun b => s (posRight ν ν' b) := by
  rw [← Multiset.map_univ_val_equiv (finCongr (Multiset.card_add ν ν').symm), Multiset.map_map,
    map_univ_val_fin_add]
  rfl

/-- A sequence of content `ν + ν'` whose second part has content `ν'` is the concatenation of a
sequence of content `ν` and a sequence of content `ν'`. -/
theorem Seq.exists_append_eq (s : Seq (ν + ν'))
    (h : (univ : Finset (Fin (Multiset.card ν'))).val.map (fun b => s (posRight ν ν' b)) = ν') :
    ∃ (i : Seq ν) (t : Seq ν'), i.append t = s := by
  have h1 := map_univ_val_card_add (ν := ν) (ν' := ν') s.1
  rw [s.2] at h1
  have h2 : (univ : Finset (Fin (Multiset.card ν))).val.map (fun a => s (posLeft ν ν' a)) = ν := by
    have h3 : (univ : Finset (Fin (Multiset.card ν))).val.map (fun a => s.1 (posLeft ν ν' a)) +
        ν' = ν + ν' := by
      conv_rhs => rw [h1]
      rw [h]
    exact add_right_cancel h3
  refine ⟨⟨fun a => s (posLeft ν ν' a), h2⟩, ⟨fun b => s (posRight ν ν' b), h⟩, Seq.ext fun c => ?_⟩
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Seq.append_posLeft _ _ a
  · exact Seq.append_posRight _ _ b

/-- The sequences of content `ν' + n j` whose last `n` entries are `j` are the concatenations
of a sequence of content `ν'` and the sequence `j^n`. -/
theorem Seq.exists_append_eq_iff {j : I} {n : ℕ} (s : Seq (ν' + n • ({j} : Multiset I))) :
    (∃ (i : Seq ν') (t : Seq (n • ({j} : Multiset I))), i.append t = s) ↔
      n ≤ Multiset.card (ν' + n • ({j} : Multiset I)) ∧
        ∀ a : Fin (Multiset.card (ν' + n • ({j} : Multiset I))),
          Multiset.card (ν' + n • ({j} : Multiset I)) ≤ a.1 + n → s a = j := by
  have hcard : Multiset.card (ν' + n • ({j} : Multiset I)) = Multiset.card ν' + n := by
    rw [Multiset.card_add, card_nsmul_singleton]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨by omega, fun a ha => ?_⟩
    rcases pos_cases a with ⟨a', rfl⟩ | ⟨b, rfl⟩
    · have := a'.2
      rw [posLeft_val] at ha
      omega
    · rw [Seq.append_posRight]
      exact Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 (t.mem b)).2
  · rintro ⟨-, hs⟩
    refine Seq.exists_append_eq s ?_
    have h1 : ∀ b ∈ (univ : Finset (Fin (Multiset.card (n • ({j} : Multiset I))))).val,
        s (posRight ν' (n • ({j} : Multiset I)) b) = j := fun b _ =>
      hs _ (by rw [posRight_val]; omega)
    rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.nsmul_singleton]
    rw [Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.card_replicate]

section Idem

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The product of the sum of the idempotents `1_i` over a set of sequences and the sum over a
larger set is the first sum. -/
theorem sum_idem_mul_sum_idem_of_subset {A B : Finset (Seq ν)} (h : A ⊆ B) :
    (∑ i ∈ A, idem Q i) * ∑ i ∈ B, idem Q i = ∑ i ∈ A, idem Q i := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => idem_mul_idem_of_ne Q hj.symm)
    (fun hi' => absurd (h hi) hi'), idem_mul_idem]

/-- The idempotent of a sequence ending in `j^n` is absorbed by `tailIdem Q ν j n`. -/
theorem idem_mul_tailIdem {j : I} {n : ℕ} {s : Seq ν}
    (hs : n ≤ Multiset.card ν ∧
      ∀ a : Fin (Multiset.card ν), Multiset.card ν ≤ a.1 + n → s a = j) :
    idem Q s * tailIdem Q ν j n = idem Q s := by
  classical
  have h := sum_idem_mul_sum_idem_of_subset Q (A := {s})
    (B := (Finset.univ : Finset (Seq ν)).filter fun i =>
      n ≤ Multiset.card ν ∧ ∀ a : Fin (Multiset.card ν), Multiset.card ν ≤ a.1 + n → i a = j)
    (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩))
  rw [Finset.sum_singleton] at h
  rw [tailIdem]
  convert h

/-- No sequence of content `ν` ends in `j^n` when `ν` has fewer than `n` strands. -/
theorem tailIdem_eq_zero_of_card_lt {j : I} {n : ℕ} (h : Multiset.card ν < n) :
    tailIdem Q ν j n = 0 := by
  classical
  rw [tailIdem]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := (Finset.mem_filter.1 hi).2.1
  omega

/-- If `tailIdem Q ν j n` is not zero, some sequence of content `ν` ends in `j^n`. -/
theorem exists_seq_of_tailIdem_ne_zero {j : I} {n : ℕ} (h : tailIdem Q ν j n ≠ 0) :
    ∃ s : Seq ν, n ≤ Multiset.card ν ∧
      ∀ a : Fin (Multiset.card ν), Multiset.card ν ≤ a.1 + n → s a = j := by
  classical
  by_contra hne
  push Not at hne
  refine h ?_
  rw [tailIdem]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨a, ha, hia⟩ := hne i (Finset.mem_filter.1 hi).2.1
  exact absurd ((Finset.mem_filter.1 hi).2.2 a ha) hia

/-- On `R(ν' + n j)` the idempotent of the sequences ending in `j^n` is `1_{ν',nj}`. -/
theorem tailIdem_add_nsmul (ν' : Multiset I) (j : I) (n : ℕ) :
    tailIdem Q (ν' + n • ({j} : Multiset I)) j n = splitIdem Q ν' (n • ({j} : Multiset I)) := by
  classical
  have hinj : Function.Injective fun p : Seq ν' × Seq (n • ({j} : Multiset I)) =>
      p.1.append p.2 := fun p q h => Prod.ext (Seq.append_inj h).1 (Seq.append_inj h).2
  rw [tailIdem, splitIdem, ← Finset.sum_product', ← Finset.sum_image fun p _ q _ h => hinj h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  rw [Finset.mem_filter, ← Seq.exists_append_eq_iff, Finset.mem_image]
  constructor
  · rintro ⟨-, i, t, h⟩
    exact ⟨(i, t), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩
  · rintro ⟨p, -, h⟩
    exact ⟨Finset.mem_univ _, p.1, p.2, h⟩

/-- If some sequence of content `ν` ends in `j^n`, then `ν = ν' + n j`. -/
theorem exists_eq_add_of_tailIdem_ne_zero {ν : Multiset I} {j : I} {n : ℕ}
    (h : tailIdem Q ν j n ≠ 0) : ∃ ν' : Multiset I, ν = ν' + n • ({j} : Multiset I) := by
  obtain ⟨s, hn, hs⟩ := exists_seq_of_tailIdem_ne_zero Q h
  have hm : Multiset.card ν - n + n = Multiset.card ν := Nat.sub_add_cancel hn
  refine ⟨(univ : Finset (Fin (Multiset.card ν - n))).val.map
    fun a => s (Fin.cast hm (Fin.castAdd n a)), ?_⟩
  have h1 : ∀ b ∈ (univ : Finset (Fin n)).val,
      s (Fin.cast hm (Fin.natAdd (Multiset.card ν - n) b)) = j := fun b _ =>
    hs _ (by rw [Fin.val_cast, Fin.val_natAdd]; omega)
  have h2 := map_univ_val_fin_add fun c : Fin (Multiset.card ν - n + n) => s (Fin.cast hm c)
  rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.nsmul_singleton] at *
  have h3 : Multiset.card (univ : Finset (Fin n)).val = n := by
    rw [Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rw [h3] at h2
  rw [← h2]
  have h4 : (fun c : Fin (Multiset.card ν - n + n) => s (Fin.cast hm c)) =
      s.1 ∘ finCongr hm := rfl
  rw [h4, ← Multiset.map_map, Multiset.map_univ_val_equiv, s.2]

end Idem

section Module

variable {k : Type v} [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)]

/-- A nonzero module over `R(ν)`, `ν ≠ 0`, has a colour `j` such that some sequence ending in
`j` occurs in it. -/
theorem exists_tailIdem_one_smul_ne_zero {ν : Multiset I} (hν : ν ≠ 0)
    (L : GradedModuleCatB (grading c Q ν)) (hL : ∃ x : L, x ≠ 0) :
    ∃ (j : I) (x : L), tailIdem Q ν j 1 • x ≠ 0 := by
  obtain ⟨x, hx⟩ := hL
  have hpos : 0 < Multiset.card ν := Multiset.card_pos.2 hν
  obtain ⟨i, hi⟩ : ∃ i : Seq ν, idem Q i • x ≠ 0 := by
    by_contra hne
    push Not at hne
    refine hx ?_
    rw [← one_smul (KLRAlgebra Q ν) x, ← sum_idem Q, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => hne i
  refine ⟨i ⟨Multiset.card ν - 1, by omega⟩, x, fun h0 => hi ?_⟩
  rw [← idem_mul_tailIdem Q (s := i) (j := i ⟨Multiset.card ν - 1, by omega⟩) (n := 1)
    ⟨hpos, fun a ha => congrArg i (Fin.ext (by have := a.2; simp only; omega))⟩, mul_smul, h0,
    smul_zero]

/-- If some sequence ending in `j` occurs in a module over `R(ν)`, there is a largest `n ≥ 1`
such that some sequence ending in `j^n` occurs in it. -/
theorem exists_tail_of_tailIdem_one_smul_ne_zero {ν : Multiset I}
    (L : GradedModuleCatB (grading c Q ν)) {j : I} (hj : ∃ x : L, tailIdem Q ν j 1 • x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (∃ x : L, tailIdem Q ν j n • x ≠ 0) ∧
      ∀ x : L, tailIdem Q ν j (n + 1) • x = 0 := by
  classical
  have hbound : ∀ n : ℕ, (∃ x : L, tailIdem Q ν j n • x ≠ 0) → n ≤ Multiset.card ν := by
    rintro n ⟨x, hx⟩
    by_contra hn
    exact hx (by rw [tailIdem_eq_zero_of_card_lt Q (not_le.1 hn), zero_smul])
  refine ⟨Nat.findGreatest (fun n => ∃ x : L, tailIdem Q ν j n • x ≠ 0) (Multiset.card ν),
    Nat.le_findGreatest (P := fun n => ∃ x : L, tailIdem Q ν j n • x ≠ 0) (hbound 1 hj) hj,
    Nat.findGreatest_spec (P := fun n => ∃ x : L, tailIdem Q ν j n • x ≠ 0) (hbound 1 hj) hj,
    fun x => ?_⟩
  by_contra hx
  have h1 := Nat.le_findGreatest (P := fun n => ∃ x : L, tailIdem Q ν j n • x ≠ 0)
    (hbound _ ⟨x, hx⟩) ⟨x, hx⟩
  omega

/-- A nonzero module over `R(ν)`, `ν ≠ 0`, has a colour `j` and a largest `n ≥ 1` such that some
sequence ending in `j^n` occurs in it. -/
theorem exists_tail {ν : Multiset I} (hν : ν ≠ 0) (L : GradedModuleCatB (grading c Q ν))
    (hL : ∃ x : L, x ≠ 0) :
    ∃ (j : I) (n : ℕ), 0 < n ∧ (∃ x : L, tailIdem Q ν j n • x ≠ 0) ∧
      ∀ x : L, tailIdem Q ν j (n + 1) • x = 0 := by
  obtain ⟨j, hj⟩ := exists_tailIdem_one_smul_ne_zero c Q hν L hL
  exact ⟨j, exists_tail_of_tailIdem_one_smul_ne_zero c Q L hj⟩

end Module

end KLRAlgebra
