import Canon.Lemmas.KLR.Extremal.Cyclotomic
import Canon.Lemmas.KLR.TailCoset

/-!
# Diagrams in the cyclotomic ideal beside one more strand

A diagram in the cyclotomic ideal that ends in one more strand on the right is a combination of two
kinds of diagrams. In the first kind the last strand moves to the left end, gets its dots and moves
back to some place. In the second kind the diagram of the other strands is in their ideal.

## Main definitions

* `KLR.Extremal.beside`: the diagrams that begin with one of an ideal beside vertical strands.
* `KLR.Extremal.turn`: the last strand moves to the left end and gets its dots.

## Main results

* `KLR.Extremal.mul_splitIdem_mem_of_mem_cycIdeal`: the two kinds.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

section Mirror

variable {I k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}
  (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))

/-- The last strand that moves to the left, read from the other end. -/
theorem exists_mirror_chain_mul_idem (r : ℕ) : ∀ (j : ℕ) (_ : j + r + 1 = Multiset.card ν)
    (v : Seq ν), ∃ ε : k, mirror Q hQ (chain Q ν j r * idem Q v) =
      ε • (nilCyc (tau Q ν) r * idem Q v.rev) := by
  induction r with
  | zero => exact fun j _ v => ⟨1, by rw [chain_zero, nilCyc_zero, one_mul, one_mul, one_smul,
      mirror_idem]⟩
  | succ r ih =>
    intro j hj v
    obtain ⟨ε, hε⟩ := ih (j + 1) (by omega) v
    obtain ⟨g, hg, -⟩ := exists_chain_mul_idem Q (ν := ν) (j + 1) r (by omega)
    have h1 : j < Multiset.card ν - 1 := by omega
    have h2 : chain Q ν j (r + 1) * idem Q v =
        cross Q ⟨j, h1⟩ (g v) * (chain Q ν (j + 1) r * idem Q v) := by
      rw [chain_succ, mul_assoc, hg, ← mul_assoc, tau_of_lt Q h1, crossSum_mul_idem, ← mul_assoc,
        cross_mul_idem]
    have h3 : mirror Q hQ (cross Q ⟨j, h1⟩ (g v)) =
        eqSign k (g v (lo ⟨j, h1⟩)) (g v (hi ⟨j, h1⟩)) •
          (tau Q ν r * mirror Q hQ (idem Q (g v))) := by
      have h4 : revPair ⟨j, h1⟩ = ⟨r, by omega⟩ := Fin.ext (by
        show Multiset.card ν - 2 - j = r
        omega)
      rw [mirror_cross, mirror_idem, tau_of_lt Q (by omega : r < Multiset.card ν - 1), h4,
        crossSum_mul_idem]
    refine ⟨eqSign k (g v (lo ⟨j, h1⟩)) (g v (hi ⟨j, h1⟩)) * ε, ?_⟩
    rw [h2, map_mul, h3, smul_mul_assoc, mul_assoc, ← map_mul, hg, ← mul_assoc (idem Q _),
      idem_mul_idem, ← hg, hε, mul_smul_comm, smul_smul, nilCyc_succ, mul_assoc]

include hQ in
/-- **The first strand leaves once**: the diagrams are spanned by those in which the first strand
moves to some place after diagrams that do not touch it. -/
theorem mem_span_nilCyc_mul_headSub (hν : 0 < Multiset.card ν) (x : KLRAlgebra Q ν) :
    x ∈ Submodule.span k {y | ∃ p < Multiset.card ν, ∃ h ∈ headSub Q ν,
      y = nilCyc (tau Q ν) p * h} := by
  obtain ⟨n, hn⟩ : ∃ n, Multiset.card ν = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hν).symm⟩
  have h1 : mirror Q hQ x ∈ cosetSpan Q ν n n := by
    refine strandSub_succ_le Q n ?_
    rw [strandSub_eq_top Q hn.le]
    exact Algebra.mem_top (R := k)
  have key : ∀ y ∈ cosetSpan Q ν n n, mirror Q hQ y ∈ Submodule.span k
      {y | ∃ p < Multiset.card ν, ∃ h ∈ headSub Q ν, y = nilCyc (tau Q ν) p * h} := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, r, hj, -, s, hs, rfl⟩ := hy
      have h2 : chain Q ν j r * s = ∑ v : Seq ν, chain Q ν j r * idem Q v * s := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_idem, mul_one]
      rw [h2, map_sum]
      refine Submodule.sum_mem _ fun v _ => ?_
      obtain ⟨ε, hε⟩ := exists_mirror_chain_mul_idem Q hQ r j (by omega) v
      rw [map_mul, hε, smul_mul_assoc, mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, by omega, _,
        mul_mem (idem_mem_headSub Q _) (mirror_mem_headSub Q hQ (by rwa [hn])), rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  exact mirror_mirror Q hQ x ▸ key _ h1

end Mirror

section Beside

variable {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

/-- The left ideal of the diagrams that begin with a diagram of `J` beside vertical strands. -/
noncomputable def beside (J : Ideal (KLRAlgebra Q ν)) (ν' : Multiset I) :
    Ideal (KLRAlgebra Q (ν + ν')) :=
  Ideal.span {z | ∃ b ∈ J, ∃ y, z = juxt Q ν ν' (b ⊗ₜ[k] y)}

variable {J : Ideal (KLRAlgebra Q ν)} {ν' : Multiset I}

/-- Diagrams of `J` beside others. -/
theorem juxt_mem_beside {b : KLRAlgebra Q ν} (hb : b ∈ J) (y : KLRAlgebra Q ν') :
    juxt Q ν ν' (b ⊗ₜ[k] y) ∈ beside J ν' :=
  Ideal.subset_span ⟨b, hb, y, rfl⟩

/-- Further diagrams of the two blocks below. -/
theorem mul_juxt_mem_beside [J.IsTwoSided] {z : KLRAlgebra Q (ν + ν')} (hz : z ∈ beside J ν')
    (t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') : z * juxt Q ν ν' t ∈ beside J ν' := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add t t' ht ht' => rw [map_add, mul_add]; exact add_mem ht ht'
  | tmul b' y' =>
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, y, rfl⟩ := hz
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
      exact juxt_mem_beside (J.mul_mem_right _ hb) _
    | zero => rw [zero_mul]; exact zero_mem _
    | add z z' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul a z _ h => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ h

end Beside

section Turn

variable {I k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : I → ℕ)
  (ν : Multiset I) (i : I)

/-- The last of the strands, with the label `i`, moves to the left end and gets its dots. -/
noncomputable def turn : KLRAlgebra Q (ν + {i}) :=
  dotAt Q (ν + {i}) 0 ^ lam i * nilCycUp (tau Q (ν + {i})) (Multiset.card ν) * splitIdem Q ν {i}

variable {Q lam ν i}

/-- A strand that moves to the left, written in two ways. -/
theorem chain_zero_eq {μ : Multiset I} (r : ℕ) : chain Q μ 0 r = nilCycUp (tau Q μ) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [chain_add, ih, nilCycUp_succ, chain_succ, chain_zero, mul_one, zero_add]

/-- The dots on the first strand after the last one has moved there. -/
theorem firstDots_mul_nilCycUp : firstDots Q lam (ν + {i}) *
    nilCycUp (tau Q (ν + {i})) (Multiset.card ν) * splitIdem Q ν {i} = turn Q lam ν i := by
  rw [turn, splitIdem, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨j, h1, h2⟩ := exists_nilCycUp_mul_idem Q (q := 0) (r := Multiset.card ν)
    (by rw [Multiset.card_add, Multiset.card_singleton]; omega) (s.append t)
  simp only [zero_add] at h1 h2
  have h3 : label (s.append t) (Multiset.card ν) = some i := by
    rw [label_of_lt _ (by rw [Multiset.card_add, Multiset.card_singleton]; omega)]
    refine congrArg some ((Seq.append_posRight s t ⟨0, by simp⟩).trans ?_)
    exact Multiset.mem_singleton.1 (t.mem _)
  rw [mul_assoc, mul_assoc, show (tau Q (ν + {i})) = fun a => tau Q (ν + {i}) a from rfl, h2,
    ← mul_assoc, firstDots_mul_idem (h1.trans h3), mul_assoc]

/-- The last strand leaves once. -/
theorem mul_splitIdem_mem_span (x : KLRAlgebra Q (ν + {i})) : x * splitIdem Q ν {i} ∈
    Submodule.span k {y | ∃ q r, q + r = Multiset.card ν ∧ ∃ t,
      y = chain Q (ν + {i}) q r * juxt Q ν {i} t} := by
  have h1 : x ∈ cosetSpan Q (ν + {i}) (Multiset.card ν) (Multiset.card ν) := by
    refine strandSub_succ_le Q _ ?_
    rw [strandSub_eq_top Q (by rw [Multiset.card_add, Multiset.card_singleton])]
    exact Algebra.mem_top (R := k)
  induction h1 using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, r, hqr, -, s, hs, rfl⟩ := hy
    obtain ⟨t, ht⟩ := exists_juxt_eq_mul_splitIdem Q hs
    exact Submodule.subset_span ⟨q, r, hqr, t, by rw [mul_assoc, ht]⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- A strand that moves to the second place or further does not touch the first one. -/
theorem chain_mem_headSub {μ : Multiset I} {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    chain Q μ q r ∈ headSub Q μ := by
  induction r generalizing q with
  | zero => exact one_mem _
  | succ r ih => exact mul_mem (tau_mem_headSub Q hq) (ih (by omega))

/-- Dots on the first strand at the top: either it is the last strand of the bottom, or they are in
the ideal. -/
theorem firstDots_mul_mul_splitIdem_mem (x : KLRAlgebra Q (ν + {i})) :
    firstDots Q lam (ν + {i}) * (x * splitIdem Q ν {i}) ∈
      Submodule.span k {y | ∃ t, y = turn Q lam ν i * juxt Q ν {i} t} ⊔
        (beside (cycIdeal Q lam ν) {i}).restrictScalars k := by
  refine mul_mem_of_forall_mem Q _ ?_ (mul_splitIdem_mem_span x)
  rintro _ ⟨q, r, hqr, t, rfl⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine Submodule.mem_sup_left (Submodule.subset_span ⟨t, ?_⟩)
    rw [← splitIdem_mul_juxt, ← firstDots_mul_nilCycUp, chain_zero_eq, ← hqr, zero_add]
    simp only [mul_assoc]
    rw [← mul_assoc (splitIdem Q ν {i}), splitIdem_mul_self]
  · refine Submodule.mem_sup_right ?_
    rw [← mul_assoc, firstDots_mul_comm (chain_mem_headSub hq r), mul_assoc, ← splitIdem_mul_juxt,
      ← mul_assoc (firstDots _ _ _), ← juxtFirst_firstDots _ (by omega),
      ← juxt_tmul_one_eq_juxtFirst]
    refine Ideal.mul_mem_left _ _ (mul_juxt_mem_beside (juxt_mem_beside ?_ _) _)
    exact (one_mul (firstDots Q lam ν)) ▸ (mul_one (1 * firstDots Q lam ν)) ▸
      mul_firstDots_mul_mem 1 1

variable (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
include hQ

/-- **The diagrams in the cyclotomic ideal** that end in one strand with the label `i` on the right:
this strand moves to the left end, gets its dots and moves back to some place, or the diagram of
the other strands is in their ideal. -/
theorem mul_splitIdem_mem_of_mem_cycIdeal {x : KLRAlgebra Q (ν + {i})}
    (hx : x ∈ cycIdeal Q lam (ν + {i})) : x * splitIdem Q ν {i} ∈
      Submodule.span k {y | ∃ p ≤ Multiset.card ν, ∃ t,
        y = nilCyc (tau Q (ν + {i})) p * turn Q lam ν i * juxt Q ν {i} t} ⊔
          (beside (cycIdeal Q lam ν) {i}).restrictScalars k := by
  refine cycIdeal_induction (p := fun x => x * splitIdem Q ν {i} ∈ _) (fun a b => ?_)
    (by rw [zero_mul]; exact zero_mem _) (fun x y hx hy => by rw [add_mul]; exact add_mem hx hy) hx
  rw [mul_assoc, mul_assoc]
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (firstDots_mul_mul_splitIdem_mem
    (lam := lam) (ν := ν) (i := i) b)
  rw [← hyz, mul_add]
  refine add_mem ?_ (Submodule.mem_sup_right (Ideal.mul_mem_left _ a hz))
  refine mul_mem_of_forall_mem Q _ ?_ hy
  rintro _ ⟨t, rfl⟩
  have ha := mem_span_nilCyc_mul_headSub Q hQ (ν := ν + {i}) (by simp) a
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨p, hp, h, hh, rfl⟩ := ha
    rw [Multiset.card_add, Multiset.card_singleton] at hp
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (firstDots_mul_mul_splitIdem_mem
      (lam := lam) (ν := ν) (i := i) (h * nilCycUp (tau Q (ν + {i})) (Multiset.card ν)))
    have e : h * turn Q lam ν i = y + z := by
      rw [hyz, ← firstDots_mul_nilCycUp, ← mul_assoc, ← mul_assoc, ← firstDots_mul_comm hh]
      simp only [mul_assoc]
    rw [mul_assoc, ← mul_assoc h, e, add_mul, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (mul_juxt_mem_beside hz t)))
    clear hyz e
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t', rfl⟩ := hy
      exact Submodule.subset_span ⟨p, by omega, t' * t, by rw [map_mul]; simp only [mul_assoc]⟩
    | zero => rw [zero_mul, mul_zero]; exact zero_mem _
    | add y y' _ _ h h' => rw [add_mul, mul_add]; exact add_mem h h'
    | smul c y _ h =>
      rw [smul_mul_assoc, mul_smul_comm]
      exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add a a' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

end Turn

end KLR.Extremal
