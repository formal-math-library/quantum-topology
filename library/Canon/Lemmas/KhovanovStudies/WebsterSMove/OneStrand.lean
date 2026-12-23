/-
Products of the diagrams of one black strand among red strands of weight one.
-/
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Block

/-!
# One black strand among fundamental ends

The diagrams `y^a π_{qp}` of one black strand multiply by adding dots: one for every red strand
that is crossed and crossed back. For red strands of weight one the number of red strands on the
left of the black one is also the number of dots that kills it, so the block has the basis
`y^a π_{qp}` with `a < p` and `a < q`.

## Main definitions

* `KhovanovStudies.WebsterSMove.arc`: the class of `y^a π_{qp}`.

## Main results

* `KhovanovStudies.WebsterSMove.word_mul_word`: the product of two diagrams of one black strand.
* `KhovanovStudies.WebsterSMove.arc_mul_arc`: the same for red strands of weight one.
-/

universe u v

noncomputable section

namespace KhovanovStudies.WebsterSMove

open KLR Polynomial
open WebsterCapBeside (allOnes)
open StendhalTriple (onePos)
open TensorProductAlgebra (idem lamSum oneBasis)
open StendhalAlgebra (word idemAt polyRep)

section Word

attribute [local instance] StendhalAlgebra.redPosFintype

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : I)

/-- Diagrams of one black strand multiply by adding their dots, and those of the red strands
that are crossed and crossed back. -/
theorem word_mul_word (a b : ℕ) {p q r : ℕ} (hp : p ≤ l) (hq : q ≤ l) (hr : r ≤ l) :
    word Q lam i a p q * word Q lam i b r p =
      word Q lam i (a + (lamSum lam i q - lamSum lam i p) + (b + (lamSum lam i p - lamSum lam i r))
        - (lamSum lam i q - lamSum lam i r)) r q := by
  set e := lamSum lam i q - lamSum lam i r
  set N := a + (lamSum lam i q - lamSum lam i p) + (b + (lamSum lam i p - lamSum lam i r))
  set z := word Q lam i a p q * word Q lam i b r p with hz
  have hfix : idemAt Q lam i q * z * idemAt Q lam i r = z := by
    rw [hz, ← mul_assoc, StendhalAlgebra.idemAt_mul_word, mul_assoc,
      StendhalAlgebra.word_mul_idemAt]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (StendhalAlgebra.mem_span_word Q lam i hr hq hfix)
  have hentry : polyRep Q lam i z (onePos lam i q).kappa (onePos lam i r).kappa = X ^ N := by
    rw [hz, map_mul, StendhalAlgebra.polyRep_word Q lam i a hp hq,
      StendhalAlgebra.polyRep_word Q lam i b hr hp, Matrix.single_mul_single_same, ← pow_add,
      Matrix.single_apply_same]
  have hsum : (c.sum fun n x => x • (X : k[X]) ^ (n + e)) = X ^ N := by
    rw [← hentry, ← hc, map_finsuppSum, Finsupp.sum, Finsupp.sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, Matrix.smul_apply, StendhalAlgebra.polyRep_word Q lam i n hr hq,
      Matrix.single_apply_same]
  have hle : e ≤ N := by omega
  have hcoef : c = Finsupp.single (N - e) 1 := Finsupp.ext fun n => by
    have h := congrArg (fun f => coeff f (n + e)) hsum
    simp only [Finsupp.sum, finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite,
      mul_one, mul_zero, add_left_inj] at h
    rw [Finset.sum_ite_eq] at h
    rw [Finsupp.single_apply]
    have h' : (if n ∈ c.support then c n else 0) = c n := by
      split_ifs with hn
      · rfl
      · exact (Finsupp.notMem_support_iff.1 hn).symm
    rw [h'] at h
    rw [h]
    exact if_congr (by omega) rfl rfl
  rw [← hc, hcoef, Finsupp.sum_single_index (by exact zero_smul k _)]
  exact one_smul k (word Q lam i (N - e) r q)

end Word

section AllOnes

variable {I : Type u} {k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (l : ℕ)
  (i : I)

/-- The first `p` of them weigh `p`. -/
theorem lamSum_allOnes {p : ℕ} (hp : p ≤ l + 2) : lamSum (allOnes (I := I) l) i p = p := by
  induction p with
  | zero => exact TensorProductAlgebra.lamSum_zero _ _
  | succ p ih => rw [TensorProductAlgebra.lamSum_succ _ _ (show p < l + 2 from hp), ih (by omega)]

/-- The idempotent of the position `p`. -/
abbrev posIdem (p : ℕ) : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) :=
  idem Q (allOnes (I := I) l) (onePos (allOnes (I := I) l) i p)

/-- The class of the diagram `y^a π_{qp}`. -/
abbrev arc (a p q : ℕ) : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I) :=
  TensorProductAlgebra.mk Q _ (word Q (allOnes (I := I) l) i a p q)

/-- The diagram without dots from a position to itself is its idempotent. -/
theorem arc_zero_self (p : ℕ) : arc Q l i 0 p p = posIdem Q l i p :=
  congrArg (TensorProductAlgebra.mk Q _) (StendhalAlgebra.word_zero_self Q _ i p)

/-- A diagram ends at its top position. -/
theorem posIdem_mul_arc (a p q : ℕ) : posIdem Q l i q * arc Q l i a p q = arc Q l i a p q :=
  (map_mul (TensorProductAlgebra.mk Q _) _ _).symm.trans
    (congrArg (TensorProductAlgebra.mk Q _) (StendhalAlgebra.idemAt_mul_word Q _ i a p q))

/-- A diagram starts at its bottom position. -/
theorem arc_mul_posIdem (a p q : ℕ) : arc Q l i a p q * posIdem Q l i p = arc Q l i a p q :=
  (map_mul (TensorProductAlgebra.mk Q _) _ _).symm.trans
    (congrArg (TensorProductAlgebra.mk Q _) (StendhalAlgebra.word_mul_idemAt Q _ i a p q))

/-- Two positions are orthogonal. -/
theorem posIdem_mul_posIdem_of_ne {p q : ℕ} (hp : p ≤ l + 2) (hq : q ≤ l + 2) (h : p ≠ q) :
    posIdem Q l i p * posIdem Q l i q = 0 :=
  TensorProductAlgebra.idem_mul_idem_of_ne Q _ fun e =>
    h (StendhalTriple.onePos_injective hp hq e)

/-- The position left of all red strands is violated. -/
theorem posIdem_zero : posIdem Q l i 0 = 0 :=
  TensorProductAlgebra.idem_eq_zero_of_isViolated Q _
    ((StendhalTriple.onePos_isViolated_iff (Nat.zero_le _)).2 rfl)

/-- A diagram with as many dots as there are red strands on the left of one end is zero. -/
theorem arc_eq_zero {a p q : ℕ} (hp : p ≤ l + 2) (hq : q ≤ l + 2) (h : p ≤ a ∨ q ≤ a) :
    arc Q l i a p q = 0 := by
  rcases h with h | h
  · exact TensorProductAlgebra.mk_word_eq_zero_of_le_bot Q _ i hp
      (le_of_eq_of_le (lamSum_allOnes l i hp) h)
  · exact TensorProductAlgebra.mk_word_eq_zero_of_le_top Q _ i hq
      (le_of_eq_of_le (lamSum_allOnes l i hq) h)

/-- The product of two diagrams. -/
theorem arc_mul_arc (a b : ℕ) {p q r : ℕ} (hp : p ≤ l + 2) (hq : q ≤ l + 2) (hr : r ≤ l + 2) :
    arc Q l i a p q * arc Q l i b r p =
      arc Q l i (a + (q - p) + (b + (p - r)) - (q - r)) r q := by
  refine (map_mul (TensorProductAlgebra.mk Q _) _ _).symm.trans (congrArg _ ?_)
  rw [word_mul_word Q (allOnes (I := I) l) i a b hp hq hr, lamSum_allOnes l i hp,
    lamSum_allOnes l i hq,
    lamSum_allOnes l i hr]

/-- The diagrams between two positions with few dots are independent. -/
theorem eq_zero_of_sum_smul_arc {m p q : ℕ} (hp : p ≤ l + 2) (hq : q ≤ l + 2) (f : Fin m → ℕ)
    (hf : Function.Injective f) (hfp : ∀ a, f a < p) (hfq : ∀ a, f a < q)
    {g : Fin m → k} (h : ∑ a : Fin m, g a • arc Q l i (f a) p q = 0) : g = 0 := by
  have hm : ∀ a, f a < min (lamSum (allOnes (I := I) l) i p) (lamSum (allOnes (I := I) l) i q) :=
      fun a => by
    rw [lamSum_allOnes l i hp, lamSum_allOnes l i hq]
    exact lt_min (hfp a) (hfq a)
  have hli := (TensorProductAlgebra.linearIndependent_oneBasis Q (allOnes (I := I) l) i hp hq).comp
    (fun a => ⟨f a, hm a⟩) fun a b e => hf (congrArg Fin.val e)
  exact funext fun a => (@Fintype.linearIndependent_iff (Fin m) k
    (TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I)) _ _ Algebra.toModule _ _).1 hli
      g h a

/-- The diagrams between two positions span what lies between their idempotents. -/
theorem posIdem_mul_mul_posIdem_mem
    (x : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I))
    {p q : ℕ} (hp : p ≤ l + 2) (hq : q ≤ l + 2) :
    posIdem Q l i q * x * posIdem Q l i p ∈
      Submodule.span k (Set.range fun a : Fin (min p q) => arc Q l i a p q) := by
  refine Submodule.span_mono ?_
    ((TensorProductAlgebra.idem_mul_mul_idem_eq_iff Q _ i hp hq _).1 (by
      rw [← mul_assoc, ← mul_assoc, TensorProductAlgebra.idem_mul_idem,
        mul_assoc _ _ (posIdem Q l i p), TensorProductAlgebra.idem_mul_idem]))
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a, lt_of_lt_of_eq a.isLt (by rw [lamSum_allOnes l i hp, lamSum_allOnes l i hq])⟩, rfl⟩

/-- What holds for the diagrams starting at a position holds for the left ideal of its
idempotent. -/
theorem mul_posIdem_mem {p : ℕ} (hp : p ≤ l + 2)
    (S : Submodule k (TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I)))
    (h : ∀ a q, q ≤ l + 2 → a < p → a < q → arc Q l i a p q ∈ S)
    (x : TensorProductAlgebra Q (allOnes (I := I) l) ({i} : Multiset I)) :
    x * posIdem Q l i p ∈ S := by
  rw [← one_mul x, ← TensorProductAlgebra.sum_idem_onePos Q (allOnes (I := I) l) i]
  erw [Finset.sum_mul, Finset.sum_mul]
  refine Submodule.sum_mem _ fun q _ => ?_
  have hq : (q : ℕ) ≤ l + 2 := Nat.le_of_lt_succ q.isLt
  refine Submodule.span_le.2 ?_ (posIdem_mul_mul_posIdem_mem Q l i x hp hq)
  rintro _ ⟨a, rfl⟩
  exact h a q hq (lt_of_lt_of_le a.isLt (min_le_left _ _))
    (lt_of_lt_of_le a.isLt (min_le_right _ _))

end AllOnes

end KhovanovStudies.WebsterSMove
