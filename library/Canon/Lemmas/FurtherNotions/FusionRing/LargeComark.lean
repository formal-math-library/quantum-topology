/-
The types with a comark that is at least `3`: `E₆`, `E₇`, `E₈` and `F₄`.
-/
import Canon.Lemmas.RootSystem.ADEList
import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.RootSystem.ExceptionE8
import Canon.QuantumInvariant.WeightForm

/-!
# Comarks that are at least `3`

The comarks `a_i^∨` of a simple Cartan datum, the coefficients of the coroot `θ^∨` of the highest
root in the simple coroots, are the levels of the fundamental weights.  They are at most `2` in
the types `A`, `B`, `C`, `D` and `G₂`.

For `G₂` this follows from the theorem on the data all of whose comarks are at least `2`, which
are of type `E₈`.  For the four series the coefficients of every coroot are at most `2`: let
`h_a` be the vectors `ε_a` (in type `A`: the differences `ε_a - ε_b`), written in the simple
coroots.  The coefficients of `h_a` have absolute value at most `1`, the reflections permute the
`h_a` up to sign, and every simple coroot is a sum or a difference of two of them.  To stay with
integers all this is done for `2 h_a`, which is twice the indicator function of the indices from
`a` on, less a vector that does not depend on `a`.

## Main results

* `FurtherNotions.FusionRing.exists_equiv_of_three_le_comark`: a simple datum with a comark that is
  at least `3` is of type `E₆`, `E₇`, `E₈` or `F₄`.
* `FurtherNotions.FusionRing.corootPairing_single_le_two_A` and the same for `B`, `C`, `D`: the
  coefficients of all coroots are at most `2`.
-/

namespace FurtherNotions.FusionRing

open QuantumGroup QuantumGroup.CartanDatum

section Sums

variable {n c : ℕ}

/-- The indicator function of the indices from `a` on. -/
def tail (n a : ℕ) (q : Fin n) : ℤ :=
  if a ≤ q then 1 else 0

/-- The pairing of an indicator function with a vector whose entries are differences. -/
theorem sum_tail_mul {x : Fin n → ℤ} (T : ℕ → ℤ) (hn : T n = 0)
    (hT : ∀ q : Fin n, T q - T (q + 1) = x q) {a : ℕ} (ha : a ≤ n) :
    ∑ q, tail n a q * x q = T a := by
  refine Nat.decreasingInduction' (P := fun a => ∑ q, tail n a q * x q = T a)
    (fun k hk _ ih => ?_) ha ?_
  · have hsplit : ∀ q, tail n k q * x q =
        tail n (k + 1) q * x q + if q = ⟨k, hk⟩ then x q else 0 := by
      intro q
      simp only [tail, Fin.ext_iff]
      split_ifs <;> omega
    simp only [hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hT ⟨k, hk⟩]
    ring
  · rw [hn]
    exact Finset.sum_eq_zero fun q _ => by simp [tail, q.isLt]

/-- The difference of two steps at `l`. -/
def step (l a : ℕ) : ℤ :=
  (if a = l then 1 else 0) - if a = l + 1 then 1 else 0

/-- Taking away the difference of two steps exchanges them. -/
theorem tail_sub_single (a : ℕ) (l : Fin n) :
    tail n a - Pi.single l (step l a) = tail n (Equiv.swap (l : ℕ) (l + 1) a) := by
  funext q
  simp only [Pi.sub_apply, tail, step, Equiv.swap_apply_def, Pi.single_apply, Fin.ext_iff]
  grind

/-- The exchange of `l` and `l + 1` keeps the numbers less than `m`. -/
theorem swap_lt {l a m : ℕ} (hl : l + 1 < m) (ha : a < m) : Equiv.swap l (l + 1) a < m := by
  rw [Equiv.swap_apply_def]
  grind

/-- The columns of the Cartan matrix of type `A`, summed from `c` on. -/
theorem sum_tail_mul_A (l : Fin n) (hc : c ≤ n) :
    ∑ q, tail n c q * CartanMatrix.A n q l = step l c + if (l : ℕ) + 1 = n then 1 else 0 := by
  refine sum_tail_mul (fun c => step l c + if (l : ℕ) + 1 = n then 1 else 0) ?_ (fun q => ?_) hc <;>
    simp only [step, CartanMatrix.A, Matrix.of_apply] <;> grind

/-- The columns of the Cartan matrix of type `B`, summed from `c` on. -/
theorem sum_tail_mul_B (l : Fin n) (hc : c ≤ n) :
    ∑ q, tail n c q * CartanMatrix.B n q l =
      if (l : ℕ) + 1 = n then (if c = l then 2 else 0) else step l c := by
  refine sum_tail_mul (fun c => if (l : ℕ) + 1 = n then (if c = l then 2 else 0) else step l c)
    ?_ (fun q => ?_) hc <;> simp only [step, CartanMatrix.B, Matrix.of_apply] <;> grind

/-- The columns of the Cartan matrix of type `C`, summed from `c` on. -/
theorem sum_tail_mul_C (l : Fin n) (hc : c ≤ n) :
    ∑ q, tail n c q * CartanMatrix.C n q l =
      if (l : ℕ) + 1 = n then (if c = l then 1 else 0) + (if c < n then 1 else 0)
        else step l c - if (l : ℕ) + 2 = n ∧ c < n then 1 else 0 := by
  refine sum_tail_mul (fun c => if (l : ℕ) + 1 = n then (if c = l then 1 else 0) +
    (if c < n then 1 else 0) else step l c - if (l : ℕ) + 2 = n ∧ c < n then 1 else 0)
    ?_ (fun q => ?_) hc <;> simp only [step, CartanMatrix.C, Matrix.of_apply] <;>
    grind (splits := 30)

/-- The columns of the Cartan matrix of type `D`, summed from `c` on. -/
theorem sum_tail_mul_D (hn : 4 ≤ n) (l : Fin n) (hc : c ≤ n) :
    ∑ q, tail n c q * CartanMatrix.D n q l =
      (if (l : ℕ) + 1 = n then (if c + 1 = l then 1 else 0) + (if c = l then 1 else 0)
        else step l c) + if c < n ∧ n ≤ l + 3 then (if (l : ℕ) + 3 = n then -1 else 1) else 0 := by
  refine sum_tail_mul (fun c => (if (l : ℕ) + 1 = n then (if c + 1 = l then 1 else 0) +
    (if c = l then 1 else 0) else step l c) +
      if c < n ∧ n ≤ l + 3 then (if (l : ℕ) + 3 = n then -1 else 1) else 0) ?_ (fun q => ?_)
    hc <;> simp only [step, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff] <;>
    grind (splits := 30)

end Sums

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {n : ℕ}

/-- The marks of the coroot of a reflected root: the reflection in `α_i` changes the mark at `i`
alone, by `⟨α_i, β^∨⟩`. -/
theorem corootPairing_rootReflection_single {β : I → ℤ} (hβ : β ∈ C.roots) (i j : I) :
    C.corootPairing (C.rootReflection i β) (Pi.single j 1) =
      C.corootPairing β (Pi.single j 1) -
        Pi.single (M := fun _ => ℤ) i
          (∑ l, C.corootPairing β (Pi.single l 1) * C.cartan l i) j := by
  rw [corootPairing_rootReflection_left, sum_corootPairing_single_mul_cartan C hβ,
    corootPairing_eq_sum_of_mem_roots C hβ (C.simpleReflection i _),
    corootPairing_eq_sum_of_mem_roots C hβ (C.simpleRoot i)]
  rcases eq_or_ne j i with rfl | hj
  · simp [simpleReflection, sub_mul, Pi.single_apply]
  · simp [simpleReflection, hj, hj.symm, Pi.single_apply]

/-- The marks of all coroots are at most `2` if there is a family of integral vectors `h a` with
entries of absolute value at most `2` which the simple reflections permute up to sign, and twice
every simple coroot is a difference or a sum of two of them.  (They are twice the weights of the
defining representation of the dual group, written in the simple coroots.) -/
theorem corootPairing_single_le_two {X : Matrix (Fin n) (Fin n) ℤ} {κ : Type*} (e : Fin n ≃ I)
    (he : ∀ p q, C.cartan (e p) (e q) = X p q) (h : κ → Fin n → ℤ) (hle : ∀ a p, |h a p| ≤ 2)
    (hs : ∀ a l, ∃ b, h a - Pi.single l (∑ q, h a q * X q l) = h b ∨
      h a - Pi.single l (∑ q, h a q * X q l) = -h b)
    (h1 : ∀ p, ∃ a b, Pi.single p 2 = h a - h b ∨ Pi.single p 2 = h a + h b)
    {β : I → ℤ} (hβ : β ∈ C.roots) (i : I) : C.corootPairing β (Pi.single i 1) ≤ 2 := by
  let G : Set (Fin n → ℤ) := {g | ∃ a, g = h a ∨ g = -h a}
  have hG : ∀ g ∈ G, ∀ l, g - Pi.single l (∑ q, g q * X q l) ∈ G := by
    rintro g ⟨a, rfl | rfl⟩ l
    · exact hs a l
    · obtain ⟨b, hb⟩ := hs a l
      refine ⟨b, ?_⟩
      have : (-h a - Pi.single l (∑ q, (-h a) q * X q l) : Fin n → ℤ) =
          -(h a - Pi.single l (∑ q, h a q * X q l)) := by
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.single_neg]
        abel
      rw [this]
      rcases hb with hb | hb <;> rw [hb]
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
  have key : ∃ g ∈ G, ∃ g' ∈ G, ∀ p, 2 * C.corootPairing β (Pi.single (e p) 1) = g p + g' p := by
    refine C.roots_induction (P := fun β => ∃ g ∈ G, ∃ g' ∈ G, ∀ p,
      2 * C.corootPairing β (Pi.single (e p) 1) = g p + g' p) (fun i => ?_)
      (fun i β hβ h => ?_) hβ
    · obtain ⟨q, rfl⟩ := e.surjective i
      obtain ⟨a, b, hab⟩ := h1 q
      have hp : ∀ p, 2 * C.corootPairing (Pi.single (e q) 1) (Pi.single (e p) 1) =
          (Pi.single q 2 : Fin n → ℤ) p := fun p => by
        rw [C.corootPairing_single_left]
        rcases eq_or_ne p q with rfl | hpq
        · simp
        · simp [hpq, hpq.symm]
      rcases hab with hab | hab
      · exact ⟨h a, ⟨a, Or.inl rfl⟩, -h b, ⟨b, Or.inr rfl⟩, fun p => by
          rw [hp, hab, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg]⟩
      · exact ⟨h a, ⟨a, Or.inl rfl⟩, h b, ⟨b, Or.inl rfl⟩, fun p => by rw [hp, hab, Pi.add_apply]⟩
    · obtain ⟨g, hg, g', hg', hgg⟩ := h
      obtain ⟨l, rfl⟩ := e.surjective i
      refine ⟨_, hG g hg l, _, hG g' hg' l, fun p => ?_⟩
      have hsum : 2 * ∑ i, C.corootPairing β (Pi.single i 1) * C.cartan i (e l) =
          ∑ q, g q * X q l + ∑ q, g' q * X q l := by
        rw [← e.sum_comp, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [← mul_assoc, hgg, he, add_mul]
      rw [corootPairing_rootReflection_single hβ, mul_sub, hgg]
      rcases eq_or_ne p l with rfl | hpl
      · rw [Pi.single_eq_same, hsum]
        simp only [Pi.sub_apply, Pi.single_eq_same]
        ring
      · rw [Pi.single_eq_of_ne (e.injective.ne hpl)]
        simp [hpl]
  obtain ⟨g, ⟨a, hg⟩, g', ⟨b, hg'⟩, hgg⟩ := key
  obtain ⟨p, rfl⟩ := e.surjective i
  have hb : ∀ {f : Fin n → ℤ} {c : κ}, (f = h c ∨ f = -h c) → f p ≤ 2 := by
    rintro f c (rfl | rfl)
    · exact (abs_le.1 (hle c p)).2
    · exact neg_le.1 (abs_le.1 (hle c p)).1
  linarith [hgg p, hb hg, hb hg']

/-- In type `A` the coefficients of every coroot in the simple coroots are at most `2`. -/
theorem corootPairing_single_le_two_A (e : Fin n ≃ I)
    (he : ∀ p q, C.cartan (e p) (e q) = CartanMatrix.A n p q) {β : I → ℤ} (hβ : β ∈ C.roots)
    (i : I) : C.corootPairing β (Pi.single i 1) ≤ 2 := by
  refine corootPairing_single_le_two e he (κ := Fin (n + 1) × Fin (n + 1))
    (fun a q => 2 * tail n a.1 q - 2 * tail n a.2 q) (fun a p => ?_) (fun a l => ?_) (fun p => ?_)
    hβ i
  · simp only [tail]
    grind
  · refine ⟨(⟨_, swap_lt (Nat.succ_lt_succ l.isLt) a.1.isLt⟩,
      ⟨_, swap_lt (Nat.succ_lt_succ l.isLt) a.2.isLt⟩), Or.inl (funext fun q => ?_)⟩
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_tail_mul_A l (Nat.le_of_lt_succ a.1.isLt), sum_tail_mul_A l (Nat.le_of_lt_succ a.2.isLt),
      ← tail_sub_single, Pi.sub_apply, Pi.single_apply]
    grind
  · refine ⟨(⟨p, by omega⟩, ⟨p + 1, by omega⟩), (0, 0), Or.inl (funext fun q => ?_)⟩
    simp only [Pi.sub_apply, tail, Pi.single_apply, Fin.ext_iff]
    grind

/-- In type `B` the coefficients of every coroot in the simple coroots are at most `2`. -/
theorem corootPairing_single_le_two_B (e : Fin n ≃ I)
    (he : ∀ p q, C.cartan (e p) (e q) = CartanMatrix.B n p q) {β : I → ℤ} (hβ : β ∈ C.roots)
    (i : I) : C.corootPairing β (Pi.single i 1) ≤ 2 := by
  refine corootPairing_single_le_two e he (κ := Fin (n + 1)) (fun a q => 2 * tail n a q)
    (fun a p => ?_) (fun a l => ?_) (fun p => ?_) hβ i
  · simp only [tail]
    grind
  · simp only [mul_assoc, ← Finset.mul_sum, sum_tail_mul_B l (Nat.le_of_lt_succ a.isLt)]
    by_cases hl : (l : ℕ) + 1 = n
    · by_cases ha : (a : ℕ) = l
      · refine ⟨a, Or.inr (funext fun q => ?_)⟩
        simp only [Pi.sub_apply, Pi.neg_apply, tail, Pi.single_apply, Fin.ext_iff]
        grind
      · exact ⟨a, Or.inl (by simp [hl, ha])⟩
    · refine ⟨⟨_, swap_lt (Nat.succ_lt_succ l.isLt) a.isLt⟩, Or.inl (funext fun q => ?_)⟩
      simp only [if_neg hl, ← tail_sub_single, Pi.sub_apply, Pi.single_apply]
      grind
  · refine ⟨⟨p, by omega⟩, ⟨p + 1, by omega⟩, Or.inl (funext fun q => ?_)⟩
    simp only [Pi.sub_apply, tail, Pi.single_apply, Fin.ext_iff]
    grind

/-- In type `C` the coefficients of every coroot in the simple coroots are at most `2`. -/
theorem corootPairing_single_le_two_C (e : Fin n ≃ I)
    (he : ∀ p q, C.cartan (e p) (e q) = CartanMatrix.C n p q) {β : I → ℤ} (hβ : β ∈ C.roots)
    (i : I) : C.corootPairing β (Pi.single i 1) ≤ 2 := by
  refine corootPairing_single_le_two e he (κ := Fin n)
    (fun a q => 2 * tail n a q - tail n (n - 1) q)
    (fun a p => ?_) (fun a l => ?_) (fun p => ?_) hβ i
  · simp only [tail]
    grind
  · simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_tail_mul_C l a.isLt.le, sum_tail_mul_C l (Nat.sub_le n 1)]
    clear he hβ
    by_cases hl : (l : ℕ) + 1 = n
    · by_cases ha : (a : ℕ) = l
      · refine ⟨a, Or.inr (funext fun q => ?_)⟩
        simp only [Pi.sub_apply, Pi.neg_apply, tail, Pi.single_apply, Fin.ext_iff]
        grind (splits := 30)
      · refine ⟨a, Or.inl (funext fun q => ?_)⟩
        simp only [Pi.sub_apply, Pi.single_apply]
        grind (splits := 30)
    · refine ⟨⟨_, swap_lt (l := l) (by omega) a.isLt⟩, Or.inl (funext fun q => ?_)⟩
      simp only [if_neg hl, ← tail_sub_single, Pi.sub_apply, Pi.single_apply, step]
      grind (splits := 30)
  · by_cases hp : (p : ℕ) + 1 = n
    · refine ⟨p, p, Or.inr (funext fun q => ?_)⟩
      simp only [Pi.add_apply, tail, Pi.single_apply, Fin.ext_iff]
      grind
    · refine ⟨p, ⟨p + 1, by omega⟩, Or.inl (funext fun q => ?_)⟩
      simp only [Pi.sub_apply, tail, Pi.single_apply, Fin.ext_iff]
      grind

/-- In type `D` the coefficients of every coroot in the simple coroots are at most `2`. -/
theorem corootPairing_single_le_two_D (hn : 4 ≤ n) (e : Fin n ≃ I)
    (he : ∀ p q, C.cartan (e p) (e q) = CartanMatrix.D n p q) {β : I → ℤ} (hβ : β ∈ C.roots)
    (i : I) : C.corootPairing β (Pi.single i 1) ≤ 2 := by
  refine corootPairing_single_le_two e he (κ := Fin n)
    (fun a q => 2 * tail n a q - tail n (n - 2) q)
    (fun a p => ?_) (fun a l => ?_) (fun p => ?_) hβ i
  · simp only [tail]
    grind
  · simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_tail_mul_D hn l a.isLt.le, sum_tail_mul_D hn l (Nat.sub_le n 2)]
    clear he hβ
    by_cases hl : (l : ℕ) + 1 = n
    · by_cases ha : n ≤ a + 2
      · refine ⟨⟨2 * n - 3 - a, by omega⟩, Or.inr (funext fun q => ?_)⟩
        simp only [Pi.sub_apply, Pi.neg_apply, tail, Pi.single_apply, Fin.ext_iff]
        grind (splits := 30)
      · refine ⟨a, Or.inl (funext fun q => ?_)⟩
        simp only [Pi.sub_apply, Pi.single_apply]
        grind (splits := 30)
    · refine ⟨⟨_, swap_lt (l := l) (by omega) a.isLt⟩, Or.inl (funext fun q => ?_)⟩
      simp only [if_neg hl, ← tail_sub_single, Pi.sub_apply, Pi.single_apply, step]
      grind (splits := 30)
  · by_cases hp : (p : ℕ) + 1 = n
    · refine ⟨⟨n - 2, by omega⟩, p, Or.inr (funext fun q => ?_)⟩
      simp only [Pi.add_apply, tail, Pi.single_apply, Fin.ext_iff]
      grind
    · refine ⟨p, ⟨p + 1, by omega⟩, Or.inl (funext fun q => ?_)⟩
      simp only [Pi.sub_apply, tail, Pi.single_apply, Fin.ext_iff]
      grind

/-- The pairing of a simple root with the coroot of the highest root is not negative:
`∑ i, a_i^∨ a i l ≥ 0`. -/
theorem sum_comark_mul_cartan_nonneg (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (l : I) :
    0 ≤ ∑ i, (C.comark i : ℤ) * C.cartan i l := by
  have hθ := (hC.isGreatest_highestRoot hI).1
  simp only [comark_cast]
  rw [sum_corootPairing_single_mul_cartan C hθ]
  refine nonneg_of_mul_nonneg_left ?_ (C.rootNorm_pos_of_mem_roots hθ)
  rw [corootPairing_simpleRoot_mul_rootNorm C hθ]
  exact mul_nonneg (by positivity) (hC.toWeight_highestRoot_nonneg C hI l)

/-- **The types with a comark that is at least `3`.**  A simple Cartan datum with a comark
`a_m^∨ ≥ 3` is of type `E₆`, `E₇`, `E₈` or `F₄`. -/
theorem exists_equiv_of_three_le_comark (hC : C.IsSimple) {m : I} (hm : 3 ≤ C.comark m) :
    (∃ e : I ≃ Fin 6, ∀ i j, C.cartan i j = CartanMatrix.E₆ (e i) (e j)) ∨
    (∃ e : I ≃ Fin 7, ∀ i j, C.cartan i j = CartanMatrix.E₇ (e i) (e j)) ∨
    (∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) ∨
    ∃ e : I ≃ Fin 4, ∀ i j, C.cartan i j = CartanMatrix.F₄ (e i) (e j) := by
  obtain ⟨hfin, hind, -⟩ := hC
  have : Nonempty I := hind.1
  obtain ⟨n, X, hX, f, hf, hfX⟩ := hfin.cartanMatrix.isStandard hind.cartanMatrix
  let e : Fin n ≃ I := Equiv.ofBijective f hf
  have he : ∀ p q, C.cartan (e p) (e q) = X p q := fun p q => congrFun (congrFun hfX p) q
  have he' : ∀ i j, C.cartan i j = X (e.symm i) (e.symm j) := fun i j => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  have hθ := (hfin.isGreatest_highestRoot hind).1
  have hle : ¬ C.corootPairing C.highestRoot (Pi.single m 1) ≤ 2 := by
    rw [← comark_cast]
    omega
  cases hX with
  | A n hn => exact absurd (corootPairing_single_le_two_A e he hθ m) hle
  | B n hn => exact absurd (corootPairing_single_le_two_B e he hθ m) hle
  | C n hn => exact absurd (corootPairing_single_le_two_C e he hθ m) hle
  | D n hn => exact absurd (corootPairing_single_le_two_D hn e he hθ m) hle
  | E₆ => exact Or.inl ⟨e.symm, he'⟩
  | E₇ => exact Or.inr (Or.inl ⟨e.symm, he'⟩)
  | E₈ => exact Or.inr (Or.inr (Or.inl ⟨e.symm, he'⟩))
  | F₄ => exact Or.inr (Or.inr (Or.inr ⟨e.symm, he'⟩))
  | G₂ =>
    have h0 := sum_comark_mul_cartan_nonneg hfin hind (e 0)
    have h1 := sum_comark_mul_cartan_nonneg hfin hind (e 1)
    rw [← e.sum_comp, Fin.sum_univ_two, he, he] at h0 h1
    simp only [CartanMatrix.G₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    obtain ⟨e', -⟩ := exists_equiv_cartan_eq_E₈_of_forall_two_le_comark C hfin hind fun i => by
      obtain ⟨p, rfl⟩ := e.surjective i
      obtain ⟨q, rfl⟩ := e.surjective m
      fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one] at hm ⊢ <;> omega
    exact absurd (Fin.equiv_iff_eq.1 ⟨e.trans e'⟩) (by decide)

end FurtherNotions.FusionRing
