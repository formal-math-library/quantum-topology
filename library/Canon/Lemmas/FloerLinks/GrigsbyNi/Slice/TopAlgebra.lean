/-
The top annular degree of a strand code as a quotient of a polynomial ring.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.StrandCode
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The top annular degree as a polynomial quotient

With bounded weights a generator has annular degree `n` exactly when the meetings lie on `n`
circles, all labelled `1`.  Over such a state the generators of degree `n` are the basis of the
polynomials in the segments modulo the differences along a circle, the squares, and the meetings:
a monomial goes to the labelling that has `x` on the circles it touches.  In these terms a merge
is the projection of quotients and a split is multiplication by the sum of the two segments that
it separates.

## Main declarations

* `FloerLinks.GrigsbyNi.Seam.StrandCode.deg_eq_iff`: the generators of degree `n`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.topPoly`: the map from polynomials.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.ker_topPoly`, `range_topPoly`: its kernel and range.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.topPoly_vecMul`: the differential on it.
-/

open KhovanovB KhovanovB.CircleWeight KhovanovB.CubeCommutes Function MvPolynomial

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam.StrandCode

section Local

variable {X A B : Type*} [Fintype X] [DecidableEq X] [DecidableEq A] [DecidableEq B]

/-- A labelling puts `x` exactly on the circles of total exponent one, the others having none. -/
def IsLabelling (f : X → A) (w : X → ℕ) (l : A → Bool) : Prop :=
  ∀ a, circleWeight f (fun x => (w x : ℤ)) a = if l a then 1 else 0

omit [DecidableEq X] in
/-- Natural exponents sum to a natural number on every circle. -/
theorem circleWeight_nat_nonneg (f : X → A) (w : X → ℕ) (a : A) :
    0 ≤ circleWeight f (fun x => (w x : ℤ)) a :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

/-- One more power of a variable adds one on its circle. -/
theorem circleWeight_add_single (f : X → A) (w : X → ℕ) (p : X) (a : A) :
    circleWeight f (fun x => ((w x + (Pi.single p 1 : X → ℕ) x : ℕ) : ℤ)) a =
      circleWeight f (fun x => (w x : ℤ)) a + if f p = a then 1 else 0 := by
  unfold circleWeight
  rw [← Finset.sum_eq_single p (f := fun x => if x = p then if f p = a then (1 : ℤ) else 0 else 0)
    (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_univ p) h) |>.trans (if_pos rfl),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_ne x p with rfl | hx
  · by_cases h : f x = a <;> simp [h]
  · simp [hx]

omit [DecidableEq X] in
/-- A monomial has one labelling at most. -/
theorem IsLabelling.unique {f : X → A} {w : X → ℕ} {l l' : A → Bool} (h : IsLabelling f w l)
    (h' : IsLabelling f w l') : l = l' := funext fun a => by
  have := (h a).symm.trans (h' a)
  revert this
  cases l a <;> cases l' a <;> simp

omit [DecidableEq X] in
/-- The labelling of a monomial with no circle of exponent above one. -/
theorem exists_isLabelling {f : X → A} {w : X → ℕ}
    (h : ∀ a, circleWeight f (fun x => (w x : ℤ)) a ≤ 1) : ∃ l, IsLabelling f w l :=
  ⟨fun a => decide (circleWeight f (fun x => (w x : ℤ)) a = 1), fun a => by
    have := circleWeight_nat_nonneg f w a
    have := h a
    split_ifs with h1 <;> simp at h1 <;> omega⟩

omit [DecidableEq X] in
/-- A merge carries the labelling of a monomial by the product. -/
theorem edgeCoeff_merge {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (hψ : Surjective ψ) (Δ : Bool → Bool → Bool → ℤ) {w : X → ℕ}
    {l : A → Bool} (hl : IsLabelling φ w l) (l' : B → Bool) [Decidable (IsLabelling ψ w l')] :
    edgeCoeff φ ψ p q mulCoeff Δ l l' = if IsLabelling ψ w l' then 1 else 0 := by
  have hiff : IsLabelling ψ w l' ↔
      (∀ z, φ z ≠ φ p → φ z ≠ φ q → l' (ψ z) = l (φ z)) ∧
        ((if l (φ p) then 1 else 0) + (if l (φ q) then 1 else 0) : ℤ) =
          if l' (ψ p) then 1 else 0 := by
    constructor
    · intro hr
      refine ⟨fun z h1 h2 => ?_, ?_⟩
      · have := (hr (ψ z)).symm.trans ((circleWeight_off h _ h1 h2).trans (hl (φ z)))
        revert this
        cases l' (ψ z) <;> cases l (φ z) <;> simp
      · rw [← hl, ← hl, ← circleWeight_merged h]
        exact hr _
    · rintro ⟨hoff, hon⟩ b
      obtain ⟨z, rfl⟩ := hψ b
      by_cases hz : ψ z = ψ p
      · rw [hz, circleWeight_merged h, hl, hl, hon]
      · have h1 : φ z ≠ φ p := fun e => hz ((h.coarse_eq_iff z).2 (Or.inl e))
        have h2 : φ z ≠ φ q := fun e => hz ((h.coarse_eq_iff z).2 (Or.inr e))
        rw [circleWeight_off h _ h1 h2, hl, hoff z h1 h2]
  unfold edgeCoeff
  by_cases hoff : ∀ z, φ z ≠ φ p → φ z ≠ φ q → l' (ψ z) = l (φ z)
  · rw [if_pos hoff, if_neg h.1]
    simp only [hiff, eq_true hoff, true_and]
    cases l (φ p) <;> cases l (φ q) <;> cases l' (ψ p) <;> simp [mulCoeff]
  · rw [if_neg hoff, if_neg fun e => hoff (hiff.1 e).1]

/-- A split carries the labelling of a monomial by the coproduct. -/
theorem edgeCoeff_split {φ : X → A} {ψ : X → B} {p q : X} (h : Refines ψ φ p q)
    (hψ : Surjective ψ) (μ : Bool → Bool → Bool → ℤ) {w : X → ℕ}
    {l : A → Bool} (hl : IsLabelling φ w l) (l' : B → Bool)
    [Decidable (IsLabelling ψ (w + Pi.single p 1) l')]
    [Decidable (IsLabelling ψ (w + Pi.single q 1) l')] :
    edgeCoeff φ ψ p q μ comulCoeff l l' =
      (if IsLabelling ψ (w + Pi.single p 1) l' then 1 else 0) +
        if IsLabelling ψ (w + Pi.single q 1) l' then 1 else 0 := by
  set np := circleWeight ψ (fun x => (w x : ℤ)) (ψ p) with hnp
  set nq := circleWeight ψ (fun x => (w x : ℤ)) (ψ q) with hnq
  have hsum : np + nq = if l (φ p) then 1 else 0 := by
    rw [hnp, hnq, ← circleWeight_merged h, hl]
  have h0p : 0 ≤ np := circleWeight_nat_nonneg ψ w _
  have h0q : 0 ≤ nq := circleWeight_nat_nonneg ψ w _
  have hiff : ∀ e : X, ψ e = ψ p ∨ ψ e = ψ q → (IsLabelling ψ (w + Pi.single e 1) l' ↔
      (∀ z, φ z ≠ φ p → φ z ≠ φ q → l' (ψ z) = l (φ z)) ∧
        (np + (if ψ e = ψ p then 1 else 0) = if l' (ψ p) then 1 else 0) ∧
        (nq + (if ψ e = ψ q then 1 else 0) = if l' (ψ q) then 1 else 0)) := by
    intro e he
    have hw : ∀ b, circleWeight ψ (fun x => ((w + Pi.single e 1 : X → ℕ) x : ℤ)) b =
        circleWeight ψ (fun x => (w x : ℤ)) b + if ψ e = b then 1 else 0 :=
      circleWeight_add_single ψ w e
    have hne : ∀ z, φ z ≠ φ p → ψ z ≠ ψ p ∧ ψ z ≠ ψ q ∧ ψ e ≠ ψ z := fun z hz => by
      have h1 : ψ z ≠ ψ p := fun e' => hz (h.of_fine_eq e')
      have h2 : ψ z ≠ ψ q := fun e' => hz ((h.of_fine_eq e').trans h.2.1.symm)
      exact ⟨h1, h2, fun e' => he.elim (fun h3 => h1 (e'.symm.trans h3))
        fun h3 => h2 (e'.symm.trans h3)⟩
    constructor
    · intro hr
      refine ⟨fun z h1 _ => ?_, ?_, ?_⟩
      · obtain ⟨a1, a2, a3⟩ := hne z h1
        have := hr (ψ z)
        rw [hw, if_neg a3, add_zero, ← circleWeight_off h _ a1 a2, hl] at this
        revert this
        cases l' (ψ z) <;> cases l (φ z) <;> simp
      · rw [hnp, ← hw]; exact hr _
      · rw [hnq, ← hw]; exact hr _
    · rintro ⟨hoff, hp, hq⟩ b
      obtain ⟨z, rfl⟩ := hψ b
      rw [hw]
      by_cases hzp : ψ z = ψ p
      · rw [hzp]; exact hp
      by_cases hzq : ψ z = ψ q
      · rw [hzq]; exact hq
      have hz : φ z ≠ φ p := fun e' => ((h.coarse_eq_iff z).1 e').elim hzp hzq
      rw [if_neg (hne z hz).2.2, add_zero, ← circleWeight_off h _ hzp hzq, hl,
        hoff z hz (by rwa [← h.2.1])]
  simp only [hiff p (Or.inl rfl), hiff q (Or.inr rfl)]
  unfold edgeCoeff
  by_cases hoff : ∀ z, φ z ≠ φ p → φ z ≠ φ q → l' (ψ z) = l (φ z)
  · rw [if_pos hoff, if_pos h.2.1]
    simp only [eq_true hoff, true_and, h.1, Ne.symm h.1, if_true, if_false]
    cases hlp : l (φ p) <;> simp only [hlp, Bool.false_eq_true, if_false, if_true] at hsum ⊢ <;>
      cases l' (ψ p) <;> cases l' (ψ q) <;> simp [comulCoeff] <;> split_ifs <;> omega
  · rw [if_neg hoff, if_neg fun e => hoff e.1, if_neg fun e => hoff e.1, add_zero]

omit [DecidableEq X] in
/-- The monomial of a labelling after a merge has one before it. -/
theorem exists_isLabelling_of_merge {φ : X → A} {ψ : X → B} {p q : X} (h : Refines φ ψ p q)
    (hφ : Surjective φ) {w : X → ℕ} {l' : B → Bool} (hl' : IsLabelling ψ w l') :
    ∃ l, IsLabelling φ w l := by
  refine exists_isLabelling fun a => ?_
  obtain ⟨z, rfl⟩ := hφ a
  have hone : ∀ b, circleWeight ψ (fun x => (w x : ℤ)) b ≤ 1 := fun b => by
    rw [hl' b]; split_ifs <;> norm_num
  have hm := circleWeight_merged h (fun x => (w x : ℤ))
  have := hone (ψ p)
  have := circleWeight_nat_nonneg φ w (φ p)
  have := circleWeight_nat_nonneg φ w (φ q)
  by_cases h1 : φ z = φ p
  · rw [h1]; omega
  by_cases h2 : φ z = φ q
  · rw [h2]; omega
  rw [← circleWeight_off h _ h1 h2]
  exact hone _

/-- The monomial of a labelling after a split and a separated variable has one before it. -/
theorem exists_isLabelling_of_split {φ : X → A} {ψ : X → B} {p q : X} (h : Refines ψ φ p q)
    (hφ : Surjective φ) {w : X → ℕ} {l' : B → Bool} {e : X} (he : ψ e = ψ p ∨ ψ e = ψ q)
    (hl' : IsLabelling ψ (w + Pi.single e 1) l') : ∃ l, IsLabelling φ w l := by
  refine exists_isLabelling fun a => ?_
  obtain ⟨z, rfl⟩ := hφ a
  have hone : ∀ b, circleWeight ψ (fun x => (w x : ℤ)) b + (if ψ e = b then 1 else 0) ≤ 1 :=
    fun b => by
      rw [← circleWeight_add_single]
      exact (hl' b).trans_le (by split_ifs <;> norm_num)
  by_cases h1 : φ z = φ p
  · rw [h1, circleWeight_merged h]
    have hp := hone (ψ p)
    have hq := hone (ψ q)
    rcases he with he | he <;> simp [he] at hp hq <;> split_ifs at hp hq <;> omega
  · have h2 : ψ z ≠ ψ p := fun e' => h1 (h.of_fine_eq e')
    have h3 : ψ z ≠ ψ q := fun e' => h1 ((h.of_fine_eq e').trans h.2.1.symm)
    rw [circleWeight_off h _ h2 h3]
    have := hone (ψ z)
    split_ifs at this <;> omega

end Local

variable {n m : ℕ} (S : StrandCode n m)

/-- **The generators of degree `n`**: the meetings lie on different circles, all labelled `1`. -/
theorem deg_eq_iff (hS : S.IsBounded) (x : S.Gen) :
    S.deg x = n ↔ Injective (fun j : Fin n => S.circ x.1 (Sum.inl j)) ∧
      ∀ j, x.2 (S.circ x.1 (Sum.inl j)) = false := by
  classical
  have key : Injective (fun j : Fin n => S.circ x.1 (Sum.inl j)) →
      S.deg x = ∑ j : Fin n, labelSign (x.2 (S.circ x.1 (Sum.inl j))) := fun hinj => by
    rw [deg, annularDeg, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun j : Fin n => S.circ x.1 (Sum.inl j))) fun C _ hC => ?_,
      Finset.sum_image fun a _ b _ h => hinj h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [circleWeight_eq_sum, Finset.sum_eq_single j (fun i _ hi => if_neg fun h => hi (hinj h))
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
    · rw [circleWeight_eq_sum, Finset.sum_eq_zero fun j _ => if_neg fun h =>
        hC (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩), abs_zero, zero_mul]
  refine ⟨fun h => ?_, fun ⟨hinj, h⟩ => by simp [key hinj, h, labelSign]⟩
  refine ⟨S.injective_of_deg_eq hS h, fun j => ?_⟩
  by_contra hj
  rw [key (S.injective_of_deg_eq hS h)] at h
  refine h.not_lt ((Finset.sum_lt_sum (g := fun _ : Fin n => (1 : ℤ))
    (fun i _ => by unfold labelSign; split_ifs <;> norm_num)
    ⟨j, Finset.mem_univ j, by simp [labelSign, hj]⟩).trans_eq (by simp))

open scoped Classical in
/-- A monomial goes to the generators over the state whose labelling it gives. -/
def topPoly (K : Type*) [CommRing K] (s : Fin m → Bool) :
    MvPolynomial (Node n m) K →ₗ[K] (S.TopGen → K) :=
  (basisMonomials (Node n m) K).constr K fun d x =>
    if x.1.1 = s ∧ IsLabelling (S.circ x.1.1) d x.1.2 then 1 else 0

/-- The relations of the polynomials over a state. -/
def topIdeal (K : Type*) [CommRing K] (s : Fin m → Bool) : Ideal (MvPolynomial (Node n m) K) :=
  Ideal.span ({f | ∃ y y', S.Rel s y y' ∧ f = X y - X y'} ∪
    Set.range (fun y => X y ^ 2) ∪ Set.range fun j : Fin n => X (Sum.inl j))

variable {S} {K : Type*} [CommRing K]

open scoped Classical in
/-- The values of a monomial: its coefficient at the labelling that it gives. -/
theorem topPoly_monomial (s : Fin m → Bool) (d : Node n m →₀ ℕ) (r : K) (x : S.TopGen) :
    S.topPoly K s (monomial d r) x =
      if x.1.1 = s ∧ IsLabelling (S.circ x.1.1) d x.1.2 then r else 0 := by
  have h : monomial d r = r • basisMonomials (Node n m) K d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, topPoly, Module.Basis.constr_basis]
  simp

/-- Over another state a polynomial gives nothing. -/
theorem topPoly_eq_zero_of_ne {s : Fin m → Bool} {x : S.TopGen} (hx : x.1.1 ≠ s)
    (f : MvPolynomial (Node n m) K) : S.topPoly K s f x = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r => rw [topPoly_monomial, if_neg fun h => hx h.1]
  | add f g hf hg => rw [map_add, Pi.add_apply, hf, hg, add_zero]

/-- A polynomial over a state with two meetings on one circle gives nothing. -/
theorem topPoly_eq_zero (hS : S.IsBounded) {s : Fin m → Bool}
    (hs : ¬ Injective fun j : Fin n => S.circ s (Sum.inl j)) (f : MvPolynomial (Node n m) K) :
    S.topPoly K s f = 0 :=
  funext fun x => topPoly_eq_zero_of_ne
    (fun h => hs (by subst h; exact ((S.deg_eq_iff hS x.1).1 x.2).1)) f

/-- The exponent of a monomial times one variable. -/
theorem circleWeight_monomial_add (s : Fin m → Bool) (d : Node n m →₀ ℕ) (y : Node n m)
    (C : S.Circle s) :
    circleWeight (S.circ s) (fun z => ((d + Finsupp.single y 1 : Node n m →₀ ℕ) z : ℤ))
        C =
      circleWeight (S.circ s) (fun z => (d z : ℤ)) C + if S.circ s y = C then 1 else 0 := by
  classical
  rw [← circleWeight_add_single (S.circ s) d y C]
  simp [circleWeight, Finsupp.single_eq_pi_single]

/-- The relations give nothing. -/
theorem topPoly_eq_zero_of_mem (hS : S.IsBounded) {s : Fin m → Bool}
    {f : MvPolynomial (Node n m) K} (hf : f ∈ S.topIdeal K s) : S.topPoly K s f = 0 := by
  classical
  suffices ∀ g : MvPolynomial (Node n m) K, S.topPoly K s (g * f) = 0 by simpa using this 1
  have hmul : ∀ (d : Node n m →₀ ℕ) (r : K) y,
      monomial d r * (X y : MvPolynomial (Node n m) K) = monomial (d + Finsupp.single y 1) r :=
    fun d r y => by rw [X, monomial_mul, mul_one]
  refine Submodule.span_induction (fun f hf g => ?_) (by simp)
    (fun a b _ _ ha hb g => by rw [mul_add, map_add, ha, hb, add_zero])
    (fun a b _ hb g => by rw [smul_eq_mul, ← mul_assoc]; exact hb _) hf
  induction g using MvPolynomial.induction_on' with
  | add u v hu hv => rw [add_mul, map_add, hu, hv, add_zero]
  | monomial d r =>
    funext x
    rcases hf with (⟨y, y', hy, rfl⟩ | ⟨y, rfl⟩) | ⟨j, rfl⟩
    · rw [mul_sub, map_sub, Pi.sub_apply, Pi.zero_apply, hmul, hmul, topPoly_monomial,
        topPoly_monomial, sub_eq_zero]
      refine if_congr (and_congr_right fun h => ?_) rfl rfl
      subst h
      refine forall_congr' fun C => ?_
      rw [circleWeight_monomial_add, circleWeight_monomial_add,
        show S.circ x.1.1 y = S.circ x.1.1 y' from S.circ_eq_iff.2 hy]
    · simp only [pow_two, ← mul_assoc, hmul, topPoly_monomial, Pi.zero_apply]
      refine if_neg fun ⟨_, hl⟩ => ?_
      have := hl (S.circ x.1.1 y)
      rw [circleWeight_monomial_add, circleWeight_monomial_add, if_pos rfl] at this
      have := circleWeight_nat_nonneg (S.circ x.1.1) d (S.circ x.1.1 y)
      split_ifs at * <;> omega
    · simp only [hmul, topPoly_monomial, Pi.zero_apply]
      refine if_neg fun ⟨_, hl⟩ => ?_
      have := hl (S.circ x.1.1 (Sum.inl j))
      rw [circleWeight_monomial_add, if_pos rfl, ((S.deg_eq_iff hS x.1).1 x.2).2 j] at this
      have := circleWeight_nat_nonneg (S.circ x.1.1) d (S.circ x.1.1 (Sum.inl j))
      split_ifs at *
      omega

/-- A monomial in one segment for each circle has the exponents of those segments. -/
theorem circleWeight_of_section {s : Fin m → Bool} {rep : S.Circle s → Node n m}
    (hrep : ∀ C, S.circ s (rep C) = C) {d : Node n m →₀ ℕ}
    (hd : ∀ y ∈ d.support, rep (S.circ s y) = y) (C : S.Circle s) :
    circleWeight (S.circ s) (fun z => (d z : ℤ)) C = d (rep C) := by
  classical
  rw [circleWeight, Finset.sum_eq_single (rep C) (fun y _ hy => ?_)
    (fun h => absurd (Finset.mem_univ _) h), if_pos (hrep C)]
  by_cases h0 : y ∈ d.support
  · exact if_neg fun h => hy (by rw [← hd y h0, h])
  · simp [Finsupp.notMem_support_iff.1 h0]

/-- **The kernel over a state with the meetings on different circles.** -/
theorem ker_topPoly (hS : S.IsBounded) {s : Fin m → Bool}
    (hs : Injective fun j : Fin n => S.circ s (Sum.inl j)) :
    LinearMap.ker (S.topPoly K s) = (S.topIdeal K s).restrictScalars K := by
  classical
  refine le_antisymm (fun f hf => ?_) fun f hf => topPoly_eq_zero_of_mem hS hf
  change f ∈ S.topIdeal K s
  let rep : S.Circle s → Node n m := surjInv (S.circ_surjective s)
  have hrep : ∀ C, S.circ s (rep C) = C := surjInv_eq (S.circ_surjective s)
  let ρ : Node n m → Node n m := fun y => rep (S.circ s y)
  have hsub : f - rename ρ f ∈ S.topIdeal K s := by
    have : (Ideal.Quotient.mkₐ K (S.topIdeal K s)).comp (rename ρ) =
        Ideal.Quotient.mkₐ K (S.topIdeal K s) := by
      refine MvPolynomial.algHom_ext fun y => ?_
      rw [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span (Or.inl (Or.inl ⟨_, _, S.circ_eq_iff.1 (hrep _), rfl⟩))
    have := (AlgHom.congr_fun this f).symm
    rwa [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at this
  have hg0 : S.topPoly K s (rename ρ f) = 0 := by
    have h := topPoly_eq_zero_of_mem hS hsub
    rw [map_sub, LinearMap.mem_ker.1 hf, zero_sub, neg_eq_zero] at h
    exact h
  set g := rename ρ f with hg
  have hsec : ∀ d ∈ g.support, ∀ y ∈ d.support, rep (S.circ s y) = y := fun d hd y hy => by
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero ρ f d (mem_support_iff.1 hd)
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact congrArg rep (hrep _)
  rw [show f = (f - g) + g by ring]
  refine Ideal.add_mem _ hsub ?_
  rw [g.as_sum]
  refine sum_mem fun d hd => ?_
  -- a monomial that is no labelling lies in the ideal
  by_cases hbad : ∃ C, 2 ≤ d (rep C) ∨ (∃ j, S.circ s (Sum.inl j) = C) ∧ d (rep C) ≠ 0
  · obtain ⟨C, h2 | ⟨⟨j, rfl⟩, h1⟩⟩ := hbad
    · have e : monomial d (coeff d g) =
          monomial (d - Finsupp.single (rep C) 2) (coeff d g) * X (rep C) ^ 2 := by
        rw [X_pow_eq_monomial, monomial_mul, mul_one,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h2)]
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨_, rfl⟩)))
    · set C := S.circ s (Sum.inl j)
      have e : monomial d (coeff d g) =
          monomial (d - Finsupp.single (rep C) 1) (coeff d g) *
            ((X (rep C) - X (Sum.inl j)) + X (Sum.inl j)) := by
        rw [sub_add_cancel, X, monomial_mul, mul_one,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h1))]
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.add_mem _
        (Ideal.subset_span (Or.inl (Or.inl ⟨_, _, S.circ_eq_iff.1 (hrep _), rfl⟩)))
        (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
  simp only [not_exists, not_or, not_and, not_le, ne_eq, not_not] at hbad
  -- the labelling of the others reads the coefficient
  let l : S.Circle s → Bool := fun C => decide (d (rep C) = 1)
  have hx : S.deg ⟨s, l⟩ = n := (S.deg_eq_iff hS _).2 ⟨hs, fun j => by
    simp [l, (hbad (S.circ s (Sum.inl j))).2 ⟨j, rfl⟩]⟩
  have hfit : IsLabelling (S.circ s) d l := fun C => by
    rw [circleWeight_of_section hrep (hsec d hd)]
    have := (hbad C).1
    split_ifs with h <;> simp [l] at h <;> omega
  have := congrFun hg0 ⟨⟨s, l⟩, hx⟩
  rw [g.as_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single d (fun d' hd' hne => ?_)
    (fun h => absurd hd h), topPoly_monomial, if_pos ⟨rfl, hfit⟩, Pi.zero_apply] at this
  · rw [this, monomial_zero]
    exact Ideal.zero_mem _
  · rw [topPoly_monomial]
    refine if_neg fun ⟨_, hl⟩ => hne (Finsupp.ext fun y => ?_)
    by_cases hy : rep (S.circ s y) = y
    · have h1 := (hl (S.circ s y)).trans (hfit (S.circ s y)).symm
      rw [circleWeight_of_section hrep (hsec d hd), circleWeight_of_section hrep (hsec d' hd'),
        hy] at h1
      exact_mod_cast h1
    · rw [Finsupp.notMem_support_iff.1 fun h => hy (hsec d hd y h),
        Finsupp.notMem_support_iff.1 fun h => hy (hsec d' hd' y h)]

/-- **The range**: all functions on the generators over the state. -/
theorem range_topPoly (s : Fin m → Bool) :
    (LinearMap.range (S.topPoly K s) : Set (S.TopGen → K)) =
      {v | ∀ x : S.TopGen, x.1.1 ≠ s → v x = 0} := by
  classical
  ext v
  refine ⟨?_, fun hv => ?_⟩
  · rintro ⟨f, rfl⟩ x hx
    exact topPoly_eq_zero_of_ne hx f
  let rep : S.Circle s → Node n m := surjInv (S.circ_surjective s)
  have hrep : ∀ C, S.circ s (rep C) = C := surjInv_eq (S.circ_surjective s)
  let d : (S.Circle s → Bool) → Node n m →₀ ℕ := fun l =>
    Finsupp.equivFunOnFinite.symm fun y =>
      if rep (S.circ s y) = y ∧ l (S.circ s y) then 1 else 0
  have hd : ∀ l, IsLabelling (S.circ s) (d l) l := fun l C => by
    rw [circleWeight_of_section hrep (fun y hy => by
      by_contra h; simp [d, h] at hy)]
    simp [d, hrep]
  refine ⟨∑ l : S.Circle s → Bool, monomial (d l)
    (if h : S.deg ⟨s, l⟩ = n then v ⟨⟨s, l⟩, h⟩ else 0), funext fun x => ?_⟩
  rw [map_sum, Finset.sum_apply]
  obtain ⟨⟨s', l'⟩, hx⟩ := x
  by_cases hss : s' = s
  · subst hss
    rw [Finset.sum_eq_single l' (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h),
      topPoly_monomial, if_pos ⟨rfl, hd l'⟩, dif_pos hx]
    rw [topPoly_monomial]
    exact if_neg fun h => hl ((hd l).unique h.2)
  · rw [Finset.sum_eq_zero fun l _ => topPoly_eq_zero_of_ne (x := ⟨⟨s', l'⟩, hx⟩) hss _,
      hv ⟨⟨s', l'⟩, hx⟩ hss]

variable (S K)

open scoped Classical in
/-- The factor of the edge at a crossing: one for a merge, the sum of the two separated segments
for a split. -/
def edgeFactor (s : Fin m → Bool) (c : Fin m) : MvPolynomial (Node n m) K :=
  if S.Rel s (S.inSeg (Sum.inr (c, false))) (Sum.inr (c, false)) then
    X (S.inSeg (Sum.inr (c, false))) + X (Sum.inr (c, false))
  else 1

/-- The edge at a crossing is a merge or a split of the circles of its two states. -/
def IsMergeOrSplit (s : Fin m → Bool) (c : Fin m) : Prop :=
  MergeOrSplit (S.circ s) (S.circ (update s c true)) (S.inSeg (Sum.inr (c, false)))
    (Sum.inr (c, false))

variable {S K}

open scoped Classical in
/-- The edge at a crossing on a monomial, read at a generator of the next state. -/
theorem sum_edgeCoeff_mul (hS : S.IsBounded) {s : Fin m → Bool} {c : Fin m}
    (hms : S.IsMergeOrSplit s c) {y : S.TopGen} (hy : y.1.1 = update s c true)
    (d : Node n m →₀ ℕ) (r : K) :
    ∑ x : S.TopGen, S.topPoly K s (monomial d r) x *
        ((edgeCoeff (S.circ x.1.1) (S.circ y.1.1) (S.inSeg (Sum.inr (c, false)))
          (Sum.inr (c, false)) mulCoeff comulCoeff x.1.2 y.1.2 : ℤ) : K) =
      S.topPoly K (update s c true) (monomial d r * S.edgeFactor K s c) y := by
  obtain ⟨⟨t, l'⟩, hyd⟩ := y
  simp only at hy ⊢
  subst hy
  set p : Node n m := S.inSeg (Sum.inr (c, false))
  set q : Node n m := Sum.inr (c, false)
  set φ := S.circ s
  set ψ := S.circ (update s c true)
  have hφ := S.circ_surjective s
  have hψ := S.circ_surjective (update s c true)
  have hl' : ∀ j, l' (ψ (Sum.inl j)) = false := ((S.deg_eq_iff hS _).1 hyd).2
  -- the sum over the generators is the value at the labelling of the monomial
  have hL : ∀ {R : K}, (∀ l, IsLabelling φ d l → (∃ h : S.deg ⟨s, l⟩ = n, True) ∨
      edgeCoeff φ ψ p q mulCoeff comulCoeff l l' = 0) →
      ((∀ l, ¬ IsLabelling φ d l) → R = 0) →
      (∀ l, IsLabelling φ d l →
        r * ((edgeCoeff φ ψ p q mulCoeff comulCoeff l l' : ℤ) : K) = R) →
      ∑ x : S.TopGen, S.topPoly K s (monomial d r) x *
          ((edgeCoeff (S.circ x.1.1) ψ p q mulCoeff comulCoeff x.1.2 l' : ℤ) : K) = R := by
    intro R htop hnone hval
    by_cases hl : ∃ l, IsLabelling φ d l
    · obtain ⟨l, hl⟩ := hl
      rcases htop l hl with ⟨hx, -⟩ | h0
      · rw [Finset.sum_eq_single ⟨⟨s, l⟩, hx⟩ (fun x _ hne => ?_)
          (fun h => absurd (Finset.mem_univ _) h), topPoly_monomial, if_pos ⟨rfl, hl⟩]
        · exact hval l hl
        rw [topPoly_monomial, if_neg, zero_mul]
        rintro ⟨h1, h2⟩
        obtain ⟨⟨s₂, l₂⟩, hx₂⟩ := x
        simp only at h1 h2
        subst h1
        exact hne (by simp only [h2.unique hl])
      · rw [← hval l hl, h0, Int.cast_zero, mul_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [topPoly_monomial]
        split_ifs with h
        · obtain ⟨⟨s₂, l₂⟩, hx₂⟩ := x
          obtain ⟨h1, h2⟩ := h
          simp only at h1 h2 ⊢
          subst h1
          obtain rfl := h2.unique hl
          rw [h0, Int.cast_zero, mul_zero]
        · exact zero_mul _
    · rw [hnone fun l h => hl ⟨l, h⟩]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [topPoly_monomial, if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      obtain ⟨⟨s₂, l₂⟩, hx₂⟩ := x
      simp only at h1 h2
      subst h1
      exact hl ⟨_, h2⟩
  refine hL (fun l hl => ?_) (fun hnone => ?_) fun l hl => ?_
  · -- a label x on a meeting stays
    by_cases hinj : Injective (fun j : Fin n => φ (Sum.inl j)) ∧
        ∀ j, l (φ (Sum.inl j)) = false
    · exact Or.inl ⟨(S.deg_eq_iff hS _).2 hinj, trivial⟩
    refine Or.inr ?_
    by_contra hne
    rcases hms with (h : Refines φ ψ p q) | (h : Refines ψ φ p q)
    · have hi : Injective fun j : Fin n => φ (Sum.inl j) := fun a b e =>
        ((S.deg_eq_iff hS _).1 hyd).1 (h.of_fine_eq e)
      obtain ⟨j, hj⟩ : ∃ j, l (φ (Sum.inl j)) = true := by
        by_contra hall
        exact hinj ⟨hi, fun j => Bool.eq_false_iff.2 fun e => hall ⟨j, e⟩⟩
      rw [edgeCoeff_merge h hψ _ hl] at hne
      have hr : IsLabelling ψ d l' := by_contra fun e => hne (if_neg e)
      have h1 := (hr (ψ (Sum.inl j)))
      rw [hl' j] at h1
      have hle : circleWeight φ (fun z => (d z : ℤ)) (φ (Sum.inl j)) ≤
          circleWeight ψ (fun z => (d z : ℤ)) (ψ (Sum.inl j)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases e : φ z = φ (Sum.inl j)
        · rw [if_pos e, if_pos (h.of_fine_eq e)]
        · rw [if_neg e]; split_ifs <;> positivity
      rw [hl, hj, h1] at hle
      simp at hle
    · rw [edgeCoeff_split h hψ _ hl] at hne
      obtain ⟨e, he, hr⟩ : ∃ e, (ψ e = ψ p ∨ ψ e = ψ q) ∧
          IsLabelling ψ (⇑d + Pi.single e 1) l' := by
        by_contra hall
        simp only [not_exists, not_and] at hall
        rw [if_neg (hall p (Or.inl rfl)), if_neg (hall q (Or.inr rfl)), add_zero] at hne
        exact hne rfl
      have h0 : ∀ j, circleWeight ψ (fun z => (d z : ℤ)) (ψ (Sum.inl j)) = 0 ∧
          ψ e ≠ ψ (Sum.inl j) := fun j => by
        have h1 := hr (ψ (Sum.inl j))
        have hw : circleWeight ψ (fun x => ((⇑d + Pi.single e 1 : Node n m → ℕ) x : ℤ))
            (ψ (Sum.inl j)) =
            _ := circleWeight_add_single ψ d e _
        rw [hw, hl' j] at h1
        have := circleWeight_nat_nonneg ψ d (ψ (Sum.inl j))
        by_cases e' : ψ e = ψ (Sum.inl j) <;> simp [e'] at h1 <;> [omega; exact ⟨h1, e'⟩]
      -- the circle of the variable has no meeting, so no two meetings lie on one circle before
      have hpq : ∀ i, φ (Sum.inl i) = φ p → ψ (Sum.inl i) = (if ψ e = ψ p then ψ q else ψ p) := by
        intro i hip
        rcases (h.coarse_eq_iff (Sum.inl i)).1 hip with h1 | h1 <;>
          rcases he with h2 | h2
        · exact absurd (h2.trans h1.symm) (h0 i).2
        · rw [if_neg fun h3 => h.1 (h3.symm.trans h2)]; exact h1
        · rw [if_pos h2]; exact h1
        · exact absurd (h2.trans h1.symm) (h0 i).2
      have hi : Injective fun j : Fin n => φ (Sum.inl j) := fun a b hab => by
        refine ((S.deg_eq_iff hS _).1 hyd).1 ?_
        show ψ (Sum.inl a) = ψ (Sum.inl b)
        rcases (h.2.2 _ _).1 hab with h1 | ⟨h1, h2⟩
        · exact h1
        · have hf : ∀ {i}, (ψ (Sum.inl i) = ψ p ∨ ψ (Sum.inl i) = ψ q) → φ (Sum.inl i) = φ p :=
            fun {i} hh => (h.coarse_eq_iff _).2 hh
          rw [hpq a (hf h1), hpq b (hf h2)]
      refine hinj ⟨hi, fun j => Bool.eq_false_iff.2 fun hj => ?_⟩
      -- exponents on the circle of a meeting
      have hlj := hl (φ (Sum.inl j))
      rw [hj] at hlj
      by_cases hjp : φ (Sum.inl j) = φ p
      · rw [hjp, circleWeight_merged h] at hlj
        have hother : circleWeight ψ (fun z => (d z : ℤ)) (ψ e) = 0 := by
          have h1 := hr (ψ e)
          have hw : circleWeight ψ (fun x => ((⇑d + Pi.single e 1 : Node n m → ℕ) x : ℤ)) (ψ e) =
              _ := circleWeight_add_single ψ d e _
          rw [hw, if_pos rfl] at h1
          have := circleWeight_nat_nonneg ψ d (ψ e)
          split_ifs at h1 <;> omega
        have hj0 := (h0 j).1
        rw [hpq j hjp] at hj0
        rcases he with h2 | h2
        · rw [if_pos h2] at hj0
          rw [h2] at hother
          simp [hj0, hother] at hlj
        · rw [if_neg fun h3 => h.1 (h3.symm.trans h2)] at hj0
          rw [h2] at hother
          simp [hj0, hother] at hlj
      · have h1 : ψ (Sum.inl j) ≠ ψ p := fun e' => hjp (h.of_fine_eq e')
        have h2 : ψ (Sum.inl j) ≠ ψ q := fun e' => hjp ((h.of_fine_eq e').trans h.2.1.symm)
        rw [circleWeight_off h _ h1 h2, (h0 j).1] at hlj
        simp at hlj
  · rcases hms with (h : Refines φ ψ p q) | (h : Refines ψ φ p q)
    · rw [edgeFactor, if_neg fun e => h.1 (S.circ_eq_iff.2 e), mul_one, topPoly_monomial]
      refine if_neg fun e => ?_
      obtain ⟨l, hl⟩ := exists_isLabelling_of_merge h hφ e.2
      exact hnone l hl
    · rw [edgeFactor, if_pos (S.circ_eq_iff.1 h.2.1), mul_add, map_add, X, X, monomial_mul,
        monomial_mul, mul_one, Pi.add_apply, topPoly_monomial, topPoly_monomial]
      have hz : ∀ e : Node n m, (ψ e = ψ p ∨ ψ e = ψ q) →
          ¬ IsLabelling ψ (⇑(d + Finsupp.single e 1 : Node n m →₀ ℕ)) l' := fun e he hr => by
        rw [Finsupp.coe_add, Finsupp.single_eq_pi_single] at hr
        obtain ⟨l, hl⟩ := exists_isLabelling_of_split h hφ he hr
        exact hnone l hl
      rw [if_neg fun e => hz p (Or.inl rfl) e.2, if_neg fun e => hz q (Or.inr rfl) e.2, add_zero]
  · rcases hms with (h : Refines φ ψ p q) | (h : Refines ψ φ p q)
    · rw [edgeFactor, if_neg fun e => h.1 (S.circ_eq_iff.2 e), mul_one, topPoly_monomial,
        edgeCoeff_merge h hψ _ hl]
      by_cases e : IsLabelling ψ d l'
      · rw [if_pos e, if_pos ⟨rfl, e⟩, Int.cast_one, mul_one]
      · rw [if_neg e, if_neg fun e' => e e'.2, Int.cast_zero, mul_zero]
    · rw [edgeFactor, if_pos (S.circ_eq_iff.1 h.2.1), mul_add, map_add, X, X, monomial_mul,
        monomial_mul, mul_one, Pi.add_apply, topPoly_monomial, topPoly_monomial,
        edgeCoeff_split h hψ _ hl, Int.cast_add, mul_add]
      simp only [Finsupp.coe_add, Finsupp.single_eq_pi_single, true_and, Int.cast_ite,
        Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero]
      rfl

/-- **The differential in terms of polynomials.** -/
theorem topPoly_vecMul (hS : S.IsBounded) (s : Fin m → Bool)
    (hms : ∀ c, s c = false → Injective (fun j : Fin n => S.circ (update s c true) (Sum.inl j)) →
      S.IsMergeOrSplit s c) (f : MvPolynomial (Node n m) K) :
    Matrix.vecMul (S.topPoly K s f) (S.topMatrix.map fun z => (z : K)) =
      ∑ c ∈ Finset.univ.filter fun c => s c = false,
        (edgeSign s c : K) • S.topPoly K (update s c true) (f * S.edgeFactor K s c) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add u v hu hv =>
    simp only [map_add, Matrix.add_vecMul, hu, hv, add_mul, smul_add, Finset.sum_add_distrib]
  | monomial d r =>
    funext y
    have hterm : ∀ x : S.TopGen, S.topPoly K s (monomial d r) x * ((S.topMatrix x y : ℤ) : K) =
        ∑ c : Fin m, if s c = false ∧ y.1.1 = update s c true then
          (edgeSign s c : K) * (S.topPoly K s (monomial d r) x *
            ((edgeCoeff (S.circ x.1.1) (S.circ y.1.1) (S.inSeg (Sum.inr (c, false)))
              (Sum.inr (c, false)) mulCoeff comulCoeff x.1.2 y.1.2 : ℤ) : K)) else 0 := fun x => by
      by_cases hx : x.1.1 = s
      · subst hx
        rw [topMatrix, Matrix.of_apply, cubeIncidence, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [edgeCoeff]
        split_ifs with h1 h2 <;> simp_all [mul_left_comm]
      · simp [topPoly_eq_zero_of_ne hx]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hterm]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : s c = false
    · by_cases hy : y.1.1 = update s c true
      · simp only [h0, hy, and_self, if_true, ← Finset.mul_sum]
        have := sum_edgeCoeff_mul (K := K) hS (hms c h0 (hy ▸ ((S.deg_eq_iff hS y.1).1 y.2).1))
          hy d r
        rw [← this]
      · simp only [h0, hy, and_false, if_false, if_true, Finset.sum_const_zero,
          topPoly_eq_zero_of_ne hy, mul_zero]
    · simp [h0]

open scoped Classical in
/-- The differential with only the targets that have the meetings on different circles. -/
theorem topPoly_vecMul_injective (hS : S.IsBounded) (s : Fin m → Bool)
    (hms : ∀ c, s c = false → Injective (fun j : Fin n => S.circ (update s c true) (Sum.inl j)) →
      S.IsMergeOrSplit s c) (f : MvPolynomial (Node n m) K) :
    Matrix.vecMul (S.topPoly K s f) (S.topMatrix.map fun z => (z : K)) =
      ∑ c ∈ Finset.univ.filter fun c => s c = false ∧
          Injective fun j : Fin n => S.circ (update s c true) (Sum.inl j),
        (edgeSign s c : K) • S.topPoly K (update s c true) (f * S.edgeFactor K s c) := by
  rw [topPoly_vecMul hS s hms f]
  refine (Finset.sum_subset (fun c hc => Finset.mem_filter.2
    ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.1⟩) fun c hc hc' => ?_).symm
  rw [topPoly_eq_zero hS fun h => hc'
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2, h⟩), smul_zero]

end FloerLinks.GrigsbyNi.Seam.StrandCode
