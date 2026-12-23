/-
One black strand among three fundamental ends: the maps of the resolution of the middle simple.
-/
import Canon.Lemmas.KhovanovStudies.WebsterSMove.OneStrand

/-!
# One black strand among three fundamental ends

In the block of one black strand among three red strands of weight one let `e p` be the idempotent
with `p` red strands on the left of the black one.  Right multiplication by the crossings gives
maps `T e₂ → T (e₁ + e₃) → T e₂`.  They compose to zero, the first is injective, the kernel of
the second is the image of the first, and the image of the second has `e₂` for a complement.

## Main results

* `KhovanovStudies.WebsterSMove.eq_zero_of_mul_inward`
* `KhovanovStudies.WebsterSMove.exists_mul_inward`
* `KhovanovStudies.WebsterSMove.exists_smul_add_mul_outward`
-/

universe u

noncomputable section

namespace KhovanovStudies.WebsterSMove

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open WebsterCapBeside (allOnes)
open StendhalTriple (onePos)

/-- A combination with opposite coefficients. -/
theorem smul_add_neg_smul {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (c : R) (x y : V) :
    c • x + -c • y = c • (x - y) := by
  rw [smul_sub, neg_smul, sub_eq_add_neg]

variable {I k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- The idempotent of the two outer positions. -/
abbrev outer : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I) :=
  posIdem Q 1 i 1 + posIdem Q 1 i 3

/-- The crossings from the outer positions to the middle one, with signs. -/
abbrev inward : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I) :=
  arc Q 1 i 0 1 2 - arc Q 1 i 0 3 2

/-- The crossings from the middle position to the outer ones. -/
abbrev outward : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I) :=
  arc Q 1 i 0 2 1 + arc Q 1 i 0 2 3

/-- The three positions exhaust the block. -/
theorem posIdem_one_add_two_add_three :
    posIdem Q 1 i 1 + posIdem Q 1 i 2 + posIdem Q 1 i 3 = 1 := by
  have h : ∑ p : Fin 4, posIdem Q 1 i p = 1 :=
    TensorProductAlgebra.sum_idem_onePos Q (allOnes (I := I) 1) i
  rw [Fin.sum_univ_four] at h
  rwa [show posIdem Q 1 i ((0 : Fin 4) : ℕ) = 0 from posIdem_zero Q 1 i, zero_add] at h

/-- The outer idempotent is an idempotent. -/
theorem outer_mul_outer : outer Q i * outer Q i = outer Q i := by
  rw [mul_add, add_mul, add_mul, TensorProductAlgebra.idem_mul_idem,
    TensorProductAlgebra.idem_mul_idem,
    posIdem_mul_posIdem_of_ne Q 1 i (p := 3) (q := 1) (by omega) (by omega) (by omega),
    posIdem_mul_posIdem_of_ne Q 1 i (p := 1) (q := 3) (by omega) (by omega) (by omega),
    add_zero, zero_add]

/-- A diagram starting at a position is killed by the idempotent of another. -/
theorem arc_mul_posIdem_of_ne (a : ℕ) {p q r : ℕ} (hp : p ≤ 3) (hr : r ≤ 3) (h : p ≠ r) :
    arc Q 1 i a p q * posIdem Q 1 i r = 0 := by
  rw [← arc_mul_posIdem Q 1 i a p q, mul_assoc, posIdem_mul_posIdem_of_ne Q 1 i hp hr h, mul_zero]

/-- Diagrams that do not meet at one position compose to zero. -/
theorem arc_mul_arc_of_ne (a b : ℕ) {p q r s : ℕ} (hp : p ≤ 3) (hs : s ≤ 3) (h : p ≠ s) :
    arc Q 1 i a p q * arc Q 1 i b r s = 0 := by
  rw [← posIdem_mul_arc Q 1 i b r s, ← mul_assoc, arc_mul_posIdem_of_ne Q i a hp hs h, zero_mul]

/-- A product of diagrams, with its number of dots worked out. -/
theorem arc_mul_arc_eq {a b c p q r : ℕ} (hp : p ≤ 3) (hq : q ≤ 3) (hr : r ≤ 3)
    (h : a + (q - p) + (b + (p - r)) - (q - r) = c) :
    arc Q 1 i a p q * arc Q 1 i b r p = arc Q 1 i c r q :=
  h ▸ arc_mul_arc Q 1 i a b hp hq hr

/-- The inward crossings end at the outer positions. -/
theorem inward_mul_outer : inward Q i * outer Q i = inward Q i := by
  rw [sub_mul, mul_add, mul_add, arc_mul_posIdem, arc_mul_posIdem,
    arc_mul_posIdem_of_ne Q i 0 (q := 2) (by omega) (by omega) (show (1 : ℕ) ≠ 3 by omega),
    arc_mul_posIdem_of_ne Q i 0 (q := 2) (by omega) (by omega) (show (3 : ℕ) ≠ 1 by omega),
    add_zero, zero_add]

/-- The outward crossings end at the middle position. -/
theorem outward_mul_middle : outward Q i * posIdem Q 1 i 2 = outward Q i := by
  rw [add_mul, arc_mul_posIdem, arc_mul_posIdem]

/-- The outward crossings start at the outer positions. -/
theorem outer_mul_outward : outer Q i * outward Q i = outward Q i := by
  have h1 : posIdem Q 1 i 1 * arc Q 1 i 0 2 3 = 0 := by
    rw [← posIdem_mul_arc Q 1 i 0 2 3, ← mul_assoc,
      posIdem_mul_posIdem_of_ne Q 1 i (p := 1) (q := 3) (by omega) (by omega) (by omega), zero_mul]
  have h3 : posIdem Q 1 i 3 * arc Q 1 i 0 2 1 = 0 := by
    rw [← posIdem_mul_arc Q 1 i 0 2 1, ← mul_assoc,
      posIdem_mul_posIdem_of_ne Q 1 i (p := 3) (q := 1) (by omega) (by omega) (by omega), zero_mul]
  rw [mul_add, add_mul, add_mul, posIdem_mul_arc, posIdem_mul_arc, h1, h3, add_zero, zero_add]

/-- The outer idempotent kills the middle one. -/
theorem outer_mul_middle : outer Q i * posIdem Q 1 i 2 = 0 := by
  rw [add_mul,
    posIdem_mul_posIdem_of_ne Q 1 i (p := 1) (q := 2) (by omega) (by omega) (by omega),
    posIdem_mul_posIdem_of_ne Q 1 i (p := 3) (q := 2) (by omega) (by omega) (by omega), add_zero]

/-- The two maps compose to zero. -/
theorem inward_mul_outward : inward Q i * outward Q i = 0 := by
  rw [sub_mul, mul_add, mul_add,
    arc_mul_arc_of_ne Q i 0 0 (r := 2) (q := 2) (by omega) (by omega) (show (1 : ℕ) ≠ 3 by omega),
    arc_mul_arc_of_ne Q i 0 0 (r := 2) (q := 2) (by omega) (by omega) (show (3 : ℕ) ≠ 1 by omega),
    arc_mul_arc_eq Q i (p := 1) (q := 2) (r := 2) (c := 1) (by omega) (by omega) (by omega) rfl,
    arc_mul_arc_eq Q i (p := 3) (q := 2) (r := 2) (c := 1) (by omega) (by omega) (by omega) rfl,
    add_zero, zero_add, sub_self]

/-- What lies between two positions is a combination of few diagrams. -/
theorem exists_coord (v : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I))
    {m p q : ℕ} (hp : p ≤ 3) (hq : q ≤ 3) (hm : min p q = m) : ∃ g : Fin m → k,
      ∑ a : Fin m, g a • arc Q 1 i a p q = posIdem Q 1 i q * v * posIdem Q 1 i p := by
  subst hm
  exact (Submodule.mem_span_range_iff_exists_fun k).1 (posIdem_mul_mul_posIdem_mem Q 1 i v hp hq)

/-- An element between a position and the middle one, as a combination. -/
theorem eq_sum_posIdem_mul (v : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)) :
    v = posIdem Q 1 i 1 * v + posIdem Q 1 i 2 * v + posIdem Q 1 i 3 * v := by
  rw [← add_mul, ← add_mul, posIdem_one_add_two_add_three, one_mul]

/-- **The first map is injective.** -/
theorem eq_zero_of_mul_inward {v : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)}
    (hv : v * posIdem Q 1 i 2 = v) (h : v * inward Q i = 0) : v = 0 := by
  have h3 : v * arc Q 1 i 0 3 2 = 0 := by
    have := congrArg (· * posIdem Q 1 i 3) h
    rw [zero_mul, mul_assoc, sub_mul, arc_mul_posIdem,
      arc_mul_posIdem_of_ne Q i 0 (q := 2) (by omega) (by omega) (show (1 : ℕ) ≠ 3 by omega),
      zero_sub, mul_neg, neg_eq_zero] at this
    exact this
  have key : ∀ q, q ≤ 3 → posIdem Q 1 i q * v * posIdem Q 1 i 2 = 0 := by
    intro q hq
    obtain ⟨g, hg⟩ := exists_coord Q i v (p := 2) (by omega) hq rfl
    have h' : ∑ a, g a • arc Q 1 i (a + (q - 2)) 3 q = 0 := by
      have h0 : posIdem Q 1 i q * v * posIdem Q 1 i 2 * arc Q 1 i 0 3 2 = 0 := by
        rw [mul_assoc, posIdem_mul_arc, mul_assoc, h3, mul_zero]
      rw [← hg] at h0
      erw [Finset.sum_mul] at h0
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h0
      rw [smul_mul_assoc, arc_mul_arc_eq Q i (p := 2) (q := q) (r := 3) (c := a + (q - 2))
        (by omega) hq (by omega) (by omega)]
    have hg0 := eq_zero_of_sum_smul_arc Q 1 i (p := 3) (q := q) (by omega) hq
      (fun a : Fin (min 2 q) => (a : ℕ) + (q - 2))
      (fun a b e => Fin.ext (Nat.add_right_cancel e)) (fun a => by have := a.isLt; omega)
      (fun a => by have := a.isLt; omega) h'
    rw [← hg]
    exact Finset.sum_eq_zero fun a _ => by rw [hg0, Pi.zero_apply, zero_smul]
  rw [eq_sum_posIdem_mul Q i v, ← hv, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    key 1 (by omega), key 2 (by omega), key 3 (by omega), add_zero, add_zero]

/-- **The kernel of the second map is the image of the first.** -/
theorem exists_mul_inward {v : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)}
    (hv : v * outer Q i = v) (h : v * outward Q i = 0) :
    ∃ w, w * posIdem Q 1 i 2 = w ∧ w * inward Q i = v := by
  let S : Submodule k (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)) :=
    { carrier := {z | ∃ w, w * posIdem Q 1 i 2 = w ∧ w * inward Q i = z}
      add_mem' := fun ⟨w, hw, e⟩ ⟨w', hw', e'⟩ => ⟨w + w', by rw [add_mul, hw, hw'],
        by rw [add_mul, e, e']⟩
      zero_mem' := ⟨0, zero_mul _, zero_mul _⟩
      smul_mem' := fun c z ⟨w, hw, e⟩ => ⟨c • w, by rw [smul_mul_assoc, hw],
        by rw [smul_mul_assoc, e]⟩ }
  show v ∈ S
  have hw : ∀ a q, arc Q 1 i a 2 q * posIdem Q 1 i 2 = arc Q 1 i a 2 q :=
    fun a q => arc_mul_posIdem Q 1 i a 2 q
  -- the images of the diagrams starting in the middle
  have hS₁ : arc Q 1 i 0 3 1 ∈ S := by
    refine neg_neg (arc Q 1 i 0 3 1) ▸ S.neg_mem ⟨_, hw 0 1, ?_⟩
    rw [mul_sub,
      arc_mul_arc_eq Q i (p := 2) (q := 1) (r := 1) (c := 1) (by omega) (by omega) (by omega) rfl,
      arc_mul_arc_eq Q i (p := 2) (q := 1) (r := 3) (c := 0) (by omega) (by omega) (by omega) rfl,
      arc_eq_zero Q 1 i (by omega) (by omega) (Or.inl le_rfl), zero_sub]
  have hS₂ : inward Q i ∈ S := by
    refine ⟨_, hw 0 2, ?_⟩
    rw [arc_zero_self, mul_sub, posIdem_mul_arc, posIdem_mul_arc]
  have hS₃ : arc Q 1 i 1 3 2 ∈ S := by
    refine neg_neg (arc Q 1 i 1 3 2) ▸ S.neg_mem ⟨_, hw 1 2, ?_⟩
    rw [mul_sub,
      arc_mul_arc_eq Q i (p := 2) (q := 2) (r := 1) (c := 1) (by omega) (by omega) (by omega) rfl,
      arc_mul_arc_eq Q i (p := 2) (q := 2) (r := 3) (c := 1) (by omega) (by omega) (by omega) rfl,
      arc_eq_zero Q 1 i (a := 1) (p := 1) (by omega) (by omega) (Or.inl le_rfl), zero_sub]
  have hS₄ : arc Q 1 i 0 1 3 - arc Q 1 i 1 3 3 ∈ S := by
    refine ⟨_, hw 0 3, ?_⟩
    rw [mul_sub,
      arc_mul_arc_eq Q i (p := 2) (q := 3) (r := 1) (c := 0) (by omega) (by omega) (by omega) rfl,
      arc_mul_arc_eq Q i (p := 2) (q := 3) (r := 3) (c := 1) (by omega) (by omega) (by omega) rfl]
  have hS₅ : arc Q 1 i 2 3 3 ∈ S := by
    refine neg_neg (arc Q 1 i 2 3 3) ▸ S.neg_mem ⟨_, hw 1 3, ?_⟩
    rw [mul_sub,
      arc_mul_arc_eq Q i (p := 2) (q := 3) (r := 1) (c := 1) (by omega) (by omega) (by omega) rfl,
      arc_mul_arc_eq Q i (p := 2) (q := 3) (r := 3) (c := 2) (by omega) (by omega) (by omega) rfl,
      arc_eq_zero Q 1 i (a := 1) (p := 1) (by omega) (by omega) (Or.inl le_rfl), zero_sub]
  -- one component at a time
  have hcut : ∀ q, posIdem Q 1 i q * v = posIdem Q 1 i q * v * posIdem Q 1 i 1 +
      posIdem Q 1 i q * v * posIdem Q 1 i 3 := fun q => by rw [← mul_add, mul_assoc, hv]
  have hq0 : ∀ q, posIdem Q 1 i q * v * posIdem Q 1 i 1 * arc Q 1 i 0 2 1 +
      posIdem Q 1 i q * v * posIdem Q 1 i 3 * arc Q 1 i 0 2 3 = 0 := fun q => by
    rw [mul_assoc _ _ (arc Q 1 i 0 2 1), mul_assoc _ _ (arc Q 1 i 0 2 3), posIdem_mul_arc,
      posIdem_mul_arc, ← mul_add, mul_assoc, h, mul_zero]
  rw [eq_sum_posIdem_mul Q i v]
  refine S.add_mem (S.add_mem ?_ ?_) ?_
  · obtain ⟨g, hg⟩ := exists_coord Q i v (m := 1) (p := 1) (q := 1) (by omega) (by omega) rfl
    obtain ⟨g', hg'⟩ := exists_coord Q i v (m := 1) (p := 3) (q := 1) (by omega) (by omega) rfl
    have h0 := hq0 1
    rw [hcut 1, ← hg, ← hg']
    rw [← hg, ← hg'] at h0
    simp only [Fin.sum_univ_one, Fin.isValue, Fin.val_zero, smul_mul_assoc] at h0 ⊢
    rw [arc_mul_arc_eq Q i (p := 1) (q := 1) (r := 2) (c := 0) (by omega) (by omega) (by omega) rfl,
      arc_mul_arc_eq Q i (p := 3) (q := 1) (r := 2) (c := 1) (by omega) (by omega) (by omega) rfl,
      arc_eq_zero Q 1 i (a := 1) (q := 1) (by omega) (by omega) (Or.inr le_rfl), smul_zero,
      add_zero] at h0
    have hα := congrFun (eq_zero_of_sum_smul_arc Q 1 i (m := 1) (p := 2) (q := 1) (by omega)
      (by omega) (fun _ => 0) (fun a b _ => Subsingleton.elim a b) (fun _ => by omega)
      (fun _ => by omega) (g := fun _ => g 0) ((Fin.sum_univ_one _).trans h0)) 0
    rw [show g 0 = 0 from hα, zero_smul, zero_add]
    exact S.smul_mem _ hS₁
  · obtain ⟨g, hg⟩ := exists_coord Q i v (m := 1) (p := 1) (q := 2) (by omega) (by omega) rfl
    obtain ⟨g', hg'⟩ := exists_coord Q i v (m := 2) (p := 3) (q := 2) (by omega) (by omega) rfl
    have h0 := hq0 2
    rw [hcut 2, ← hg, ← hg']
    rw [← hg, ← hg'] at h0
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
      Fin.val_one, smul_mul_assoc, add_mul] at h0 ⊢
    rw [arc_mul_arc_eq Q i (p := 1) (q := 2) (r := 2) (c := 1) (by omega) (by omega) (by omega) rfl,
      arc_mul_arc_eq Q i (a := 0) (p := 3) (q := 2) (r := 2) (c := 1) (by omega) (by omega)
        (by omega) rfl,
      arc_mul_arc_eq Q i (a := 1) (p := 3) (q := 2) (r := 2) (c := 2) (by omega) (by omega)
        (by omega) rfl,
      arc_eq_zero Q 1 i (a := 2) (q := 2) (by omega) (by omega) (Or.inr le_rfl), smul_zero,
      add_zero, ← add_smul] at h0
    have hα := congrFun (eq_zero_of_sum_smul_arc Q 1 i (m := 1) (p := 2) (q := 2) (by omega)
      (by omega) (fun _ => 1) (fun a b _ => Subsingleton.elim a b) (fun _ => by omega)
      (fun _ => by omega) (g := fun _ => g 0 + g' 0) ((Fin.sum_univ_one _).trans h0)) 0
    rw [show g' 0 = -g 0 from eq_neg_of_add_eq_zero_right hα, ← add_assoc]
    refine S.add_mem ?_ (S.smul_mem _ hS₃)
    convert S.smul_mem (g 0) hS₂ using 1
    exact @smul_add_neg_smul k (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I))
      _ _ Algebra.toModule (g 0) _ _
  · obtain ⟨g, hg⟩ := exists_coord Q i v (m := 1) (p := 1) (q := 3) (by omega) (by omega) rfl
    obtain ⟨g', hg'⟩ := exists_coord Q i v (m := 3) (p := 3) (q := 3) (by omega) (by omega) rfl
    have h0 := hq0 3
    rw [hcut 3, ← hg, ← hg']
    rw [← hg, ← hg'] at h0
    simp only [Fin.sum_univ_one, Fin.sum_univ_three, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, smul_mul_assoc, add_mul] at h0 ⊢
    rw [arc_mul_arc_eq Q i (p := 1) (q := 3) (r := 2) (c := 1) (by omega) (by omega) (by omega) rfl,
      arc_mul_arc_eq Q i (a := 0) (p := 3) (q := 3) (r := 2) (c := 0) (by omega) (by omega)
        (by omega) rfl,
      arc_mul_arc_eq Q i (a := 1) (p := 3) (q := 3) (r := 2) (c := 1) (by omega) (by omega)
        (by omega) rfl,
      arc_mul_arc_eq Q i (a := 2) (p := 3) (q := 3) (r := 2) (c := 2) (by omega) (by omega)
        (by omega) rfl,
      arc_eq_zero Q 1 i (a := 2) (p := 2) (by omega) (by omega) (Or.inl le_rfl), smul_zero,
      add_zero, add_left_comm, ← add_smul] at h0
    have hα := eq_zero_of_sum_smul_arc Q 1 i (m := 2) (p := 2) (q := 3) (by omega) (by omega)
      Fin.val Fin.val_injective (fun a => by have := a.isLt; omega)
      (fun a => by have := a.isLt; omega) (g := ![g' 0, g 0 + g' 1])
      ((Fin.sum_univ_two _).trans h0)
    have h1 : g' 0 = 0 := congrFun hα 0
    have h2 : g' 1 = -g 0 := eq_neg_of_add_eq_zero_right (congrFun hα 1)
    rw [h1, zero_smul, zero_add, h2, ← add_assoc]
    refine S.add_mem ?_ (S.smul_mem _ hS₅)
    convert S.smul_mem (g 0) hS₄ using 1
    exact @smul_add_neg_smul k (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I))
      _ _ Algebra.toModule (g 0) _ _

/-- **The image of the second map has the middle idempotent for a complement.** -/
theorem exists_smul_add_mul_outward
    {v : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)}
    (hv : v * posIdem Q 1 i 2 = v) :
    ∃ (c : k) (w : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)),
      w * outer Q i = w ∧ c • posIdem Q 1 i 2 + w * outward Q i = v := by
  let S : Submodule k (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)) :=
    { carrier := {z | ∃ (c : k) (w : TensorProductAlgebra Q (allOnes (I := I) 1)
          ({i} : Multiset I)),
        w * outer Q i = w ∧ c • posIdem Q 1 i 2 + w * outward Q i = z}
      add_mem' := fun ⟨c, w, hw, e⟩ ⟨c', w', hw', e'⟩ => ⟨c + c', w + w',
        by rw [add_mul, hw, hw'], by rw [add_smul, add_mul, add_add_add_comm, e, e']⟩
      zero_mem' := ⟨0, 0, zero_mul _, by rw [zero_smul, zero_mul, add_zero]⟩
      smul_mem' := fun r z ⟨c, w, hw, e⟩ => ⟨r * c, r • w, by rw [smul_mul_assoc, hw],
        by rw [smul_mul_assoc, mul_smul, ← smul_add, e]⟩ }
  have hout : ∀ a q, q ≤ 3 →
      arc Q 1 i a 1 q * outer Q i = arc Q 1 i a 1 q ∧
      arc Q 1 i a 3 q * outer Q i = arc Q 1 i a 3 q := fun a q _ => by
    rw [mul_add, mul_add, arc_mul_posIdem, arc_mul_posIdem,
      arc_mul_posIdem_of_ne Q i a (q := q) (by omega) (by omega) (show (1 : ℕ) ≠ 3 by omega),
      arc_mul_posIdem_of_ne Q i a (q := q) (by omega) (by omega) (show (3 : ℕ) ≠ 1 by omega),
      add_zero, zero_add]
    exact ⟨rfl, rfl⟩
  show v ∈ S
  rw [← hv]
  refine mul_posIdem_mem Q 1 i (by omega) S (fun a q hq ha ha' => ?_) v
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      a = 0 ∧ q = 2 ∨ a = 0 ∧ q = 1 ∨ a = 1 ∧ q = 2 ∨ a = 0 ∧ q = 3 ∨ a = 1 ∧ q = 3 := by omega
  · exact ⟨1, 0, zero_mul _, by rw [one_smul, zero_mul, add_zero, arc_zero_self]⟩
  · refine ⟨0, _, (hout 0 1 (by omega)).1, ?_⟩
    rw [zero_smul, zero_add, mul_add,
      arc_mul_arc_of_ne Q i 0 0 (q := 1) (r := 2) (by omega) (by omega) (show (1 : ℕ) ≠ 3 by omega),
      arc_mul_arc_eq Q i (p := 1) (q := 1) (r := 2) (c := 0) (by omega) (by omega) (by omega) rfl,
      add_zero]
  · refine ⟨0, _, (hout 0 2 (by omega)).1, ?_⟩
    rw [zero_smul, zero_add, mul_add,
      arc_mul_arc_of_ne Q i 0 0 (q := 2) (r := 2) (by omega) (by omega) (show (1 : ℕ) ≠ 3 by omega),
      arc_mul_arc_eq Q i (p := 1) (q := 2) (r := 2) (c := 1) (by omega) (by omega) (by omega) rfl,
      add_zero]
  · refine ⟨0, _, (hout 0 3 (by omega)).2, ?_⟩
    rw [zero_smul, zero_add, mul_add,
      arc_mul_arc_of_ne Q i 0 0 (q := 3) (r := 2) (by omega) (by omega) (show (3 : ℕ) ≠ 1 by omega),
      arc_mul_arc_eq Q i (p := 3) (q := 3) (r := 2) (c := 0) (by omega) (by omega) (by omega) rfl,
      zero_add]
  · refine ⟨0, _, (hout 1 3 (by omega)).2, ?_⟩
    rw [zero_smul, zero_add, mul_add,
      arc_mul_arc_of_ne Q i 1 0 (q := 3) (r := 2) (by omega) (by omega) (show (3 : ℕ) ≠ 1 by omega),
      arc_mul_arc_eq Q i (p := 3) (q := 3) (r := 2) (c := 1) (by omega) (by omega) (by omega) rfl,
      zero_add]

end KhovanovStudies.WebsterSMove

end
