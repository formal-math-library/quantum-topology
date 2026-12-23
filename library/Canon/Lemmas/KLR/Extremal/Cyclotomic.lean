import Canon.Lemmas.KLR.HeadSpanning
import Canon.Lemmas.FurtherNotions.WebsterBox.CutPaths

/-!
# The cyclotomic ideal of a quiver Hecke algebra

For a weight `λ` the diagrams of `R(ν)` with `λ_a` dots on the first strand, `a` being its label,
generate a two-sided ideal. It is stable under the reflection of diagrams, and diagrams in the
ideal stay there beside further vertical strands on their right.

## Main definitions

* `KLR.Extremal.firstDots`: dots on the first strand.
* `KLR.Extremal.cycIdeal`: the ideal.

## Main results

* `KLR.Extremal.cycIdeal_induction`: the elements of the ideal.
* `KLR.Extremal.juxtFirst_mem_cycIdeal`: vertical strands on the right.
-/

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

variable {I k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : I → ℕ)
  (ν : Multiset I)

/-- The vertical strands with as many dots on the first one as the weight of its label. -/
noncomputable def firstDots : KLRAlgebra Q ν :=
  ∑ s : Seq ν, (label s 0).elim 0 fun a => dotAt Q ν 0 ^ lam a * idem Q s

/-- The two-sided ideal that these diagrams generate. -/
noncomputable def cycIdeal : Ideal (KLRAlgebra Q ν) :=
  Ideal.span (Set.range fun r => firstDots Q lam ν * r)

variable {Q lam ν}

/-- Powers of dots commute with vertical strands. -/
theorem dotAt_pow_mul_idem_comm (a n : ℕ) (s : Seq ν) :
    dotAt Q ν a ^ n * idem Q s = idem Q s * dotAt Q ν a ^ n :=
  (Commute.pow_left (dotAt_mul_idem_comm a s) n).eq

/-- The dots on the first of given vertical strands. -/
theorem firstDots_mul_idem {s : Seq ν} {a : I} (h : label s 0 = some a) :
    firstDots Q lam ν * idem Q s = dotAt Q ν 0 ^ lam a * idem Q s := by
  rw [firstDots, Finset.sum_mul, Finset.sum_eq_single s (fun t _ hts => ?_)
    fun hs => absurd (Finset.mem_univ s) hs, h]
  · exact (mul_assoc _ _ _).trans (congrArg _ (idem_mul_idem Q s))
  · rcases label t 0 with _ | b
    · exact zero_mul _
    · exact (mul_assoc _ _ _).trans (by rw [idem_mul_idem_of_ne Q hts, mul_zero])

/-- Without strands there are no dots. -/
theorem firstDots_eq_zero (h : Multiset.card ν = 0) : firstDots Q lam ν = 0 :=
  Finset.sum_eq_zero fun s _ => by rw [label_of_le s h.le, Option.elim_none]

/-- The first strand has a label, or there are no strands. -/
theorem firstDots_mul_idem_or (s : Seq ν) : (firstDots Q lam ν = 0) ∨
    ∃ a, label s 0 = some a ∧ firstDots Q lam ν * idem Q s = dotAt Q ν 0 ^ lam a * idem Q s := by
  rcases Nat.eq_zero_or_pos (Multiset.card ν) with h | h
  · exact Or.inl (firstDots_eq_zero h)
  · exact Or.inr ⟨_, label_of_lt s h, firstDots_mul_idem (label_of_lt s h)⟩

/-- The dots on the first strand are reflected to themselves. -/
theorem psi_firstDots : psi Q ν (firstDots Q lam ν) = firstDots Q lam ν := by
  rw [firstDots, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases label s 0 with _ | a
  · exact map_zero _
  · show psi Q ν (dotAt Q ν 0 ^ lam a * idem Q s) = dotAt Q ν 0 ^ lam a * idem Q s
    rw [psi_mul, psi_idem, psi_dotAt_pow, dotAt_pow_mul_idem_comm]

/-- They commute with what does not touch the first strand. -/
theorem firstDots_mul_comm {h : KLRAlgebra Q ν} (hh : h ∈ headSub Q ν) :
    firstDots Q lam ν * h = h * firstDots Q lam ν := by
  have key : headSub Q ν ≤ Subalgebra.centralizer k {firstDots Q lam ν} := by
    refine Algebra.adjoin_le ?_
    have hidem : ∀ s, firstDots Q lam ν * idem Q s = idem Q s * firstDots Q lam ν := fun s => by
      rcases firstDots_mul_idem_or (Q := Q) (lam := lam) s with h0 | ⟨a, -, ha⟩
      · rw [h0, zero_mul, mul_zero]
      · have h2 := congrArg (psi Q ν) ha
        rw [psi_mul, psi_mul, psi_idem, psi_firstDots, psi_dotAt_pow] at h2
        rw [ha, h2, dotAt_pow_mul_idem_comm]
    rintro x ((⟨s, rfl⟩ | ⟨a, rfl⟩) | ⟨a, ha, rfl⟩) <;> rw [SetLike.mem_coe,
      Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
    · exact hidem s
    · refine eq_of_mul_idem Q fun s => ?_
      rcases firstDots_mul_idem_or (Q := Q) (lam := lam) s with h0 | ⟨b, -, hb⟩
      · rw [h0, zero_mul, mul_zero]
      · rw [mul_assoc, dotSum_mul_idem_comm, ← mul_assoc, hb, mul_assoc, mul_assoc, hb,
          ← dotSum_mul_idem_comm, ← mul_assoc, ← mul_assoc, ← dotAt_val]
        exact congrArg (· * _) (Commute.pow_left (dotAt_comm Q ν 0 a) _).eq
    · refine eq_of_mul_idem Q fun s => ?_
      have ha : 1 ≤ a := ha
      by_cases h1 : a < Multiset.card ν - 1
      · rcases firstDots_mul_idem_or (Q := Q) (lam := lam) s with h0 | ⟨b, hb, hb'⟩
        · rw [h0, zero_mul, mul_zero]
        · have h2 : label (s.swap ⟨a, h1⟩) 0 = some b := by
            rw [label_swap, Equiv.swap_apply_of_ne_of_ne (by simp; omega) (by simp), hb]
          rw [mul_assoc, mul_assoc, hb', tau_of_lt Q h1, crossSum_mul_idem_comm, ← mul_assoc,
            firstDots_mul_idem h2, mul_assoc, ← crossSum_mul_idem_comm, ← mul_assoc, ← mul_assoc,
            ← tau_of_lt Q h1]
          exact congrArg (· * _)
            (Commute.pow_right (commute_tau_dotAt (by omega) (by omega)) _).symm.eq
      · simp [tau_of_not_lt Q h1]
  exact (Subalgebra.mem_centralizer_iff k).1 (key hh) _ rfl

/-- The elements of the ideal are the sums of products with these diagrams in the middle. -/
theorem cycIdeal_induction {p : KLRAlgebra Q ν → Prop}
    (h : ∀ a b, p (a * firstDots Q lam ν * b)) (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    {x : KLRAlgebra Q ν} (hx : x ∈ cycIdeal Q lam ν) : p x := by
  suffices key : ∀ a, p (a * x) from (one_mul x) ▸ key 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact fun a => by simpa only [mul_assoc] using h a r
  | zero => exact fun a => by rwa [mul_zero]
  | add x y _ _ hx hy => exact fun a => by rw [mul_add]; exact hadd _ _ (hx a) (hy a)
  | smul b x _ hx => exact fun a => by rw [smul_eq_mul, ← mul_assoc]; exact hx _

/-- Products with these diagrams in the middle are in the ideal. -/
theorem mul_firstDots_mul_mem (a b : KLRAlgebra Q ν) :
    a * firstDots Q lam ν * b ∈ cycIdeal Q lam ν := by
  rw [mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)

/-- The dots on the first of given vertical strands are in the ideal. -/
theorem dotAt_pow_mul_idem_mem_cycIdeal {s : Seq ν} {a : I} (h : label s 0 = some a) :
    dotAt Q ν 0 ^ lam a * idem Q s ∈ cycIdeal Q lam ν := by
  rw [← firstDots_mul_idem h, ← one_mul (firstDots Q lam ν)]
  exact mul_firstDots_mul_mem 1 _

instance : (cycIdeal Q lam ν).IsTwoSided where
  mul_mem_of_left {x} c hx := cycIdeal_induction (p := fun x => x * c ∈ cycIdeal Q lam ν)
    (fun a b => by rw [mul_assoc]; exact mul_firstDots_mul_mem a _)
    (by rw [zero_mul]; exact zero_mem _) (fun x y hx hy => by rw [add_mul]; exact add_mem hx hy) hx

/-- The ideal is stable under reflection. -/
theorem psi_mem_cycIdeal {x : KLRAlgebra Q ν} (hx : x ∈ cycIdeal Q lam ν) :
    psi Q ν x ∈ cycIdeal Q lam ν :=
  cycIdeal_induction (p := fun x => psi Q ν x ∈ cycIdeal Q lam ν)
    (fun a b => by
      rw [psi_mul, psi_mul, psi_firstDots, ← mul_assoc]
      exact mul_firstDots_mul_mem _ _)
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) hx

/-- The first strand of two diagrams is that of the first one. -/
theorem label_append {ν' : Multiset I} (i : Seq ν) (j : Seq ν') {p : ℕ}
    (h : p < Multiset.card ν) : label (i.append j) p = label i p := by
  rw [label_of_lt _ (by rw [Multiset.card_add]; omega), label_of_lt _ h]
  exact congrArg some (Seq.append_posLeft i j ⟨p, h⟩)

/-- Dots beside vertical strands on the right. -/
theorem dotAt_pow_mul_juxtFirst {ν' : Multiset I} {a : ℕ} (ha : a < Multiset.card ν) (n : ℕ)
    (y : KLRAlgebra Q ν) : dotAt Q (ν + ν') a ^ n * juxtFirst Q ν ν' y =
      juxtFirst Q ν ν' (dotAt Q ν a ^ n * y) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ih, map_mul _ (dotAt Q ν a), dotAt_of_lt Q ha,
      juxtFirst_dotSum, mul_assoc, ← juxtFirst_one, ← map_mul, one_mul,
      dotAt_of_lt Q (by rw [Multiset.card_add]; omega)]
    rfl

/-- The dots on the first strand beside vertical strands on the right. -/
theorem juxtFirst_firstDots (ν' : Multiset I) (h : 0 < Multiset.card ν) :
    juxtFirst Q ν ν' (firstDots Q lam ν) = firstDots Q lam (ν + ν') * splitIdem Q ν ν' := by
  rw [firstDots, map_sum, splitIdem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [label_of_lt s h, Option.elim_some, ← dotAt_pow_mul_juxtFirst h, juxtFirst_idem,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ =>
    (firstDots_mul_idem ((label_append s t h).trans (label_of_lt s h))).symm

/-- Diagrams in the ideal beside vertical strands on the right. -/
theorem juxtFirst_mem_cycIdeal (ν' : Multiset I) {x : KLRAlgebra Q ν} (hx : x ∈ cycIdeal Q lam ν) :
    juxtFirst Q ν ν' x ∈ cycIdeal Q lam (ν + ν') := by
  refine cycIdeal_induction (p := fun x => juxtFirst Q ν ν' x ∈ cycIdeal Q lam (ν + ν'))
    (fun a b => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) hx
  rcases Nat.eq_zero_or_pos (Multiset.card ν) with h | h
  · rw [firstDots_eq_zero h, mul_zero, zero_mul, map_zero]
    exact zero_mem _
  · rw [map_mul, map_mul, juxtFirst_firstDots ν' h, ← mul_assoc, mul_assoc _ (splitIdem Q ν ν')]
    exact mul_firstDots_mul_mem _ _

end KLR.Extremal
