/-
The series of the gaps of a bracketed word at a crossing.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Kontsevich.Bracketed.GapContext
import Canon.Lemmas.Kontsevich.Bracketed.StarMarks

/-!
# The series of the gaps at a crossing

Let two neighbouring letters `x` and `y` of a word, which form an innermost pair of brackets, be
exchanged, and let `c` be an element that commutes with the other letters and such that
`c + x + y` commutes with `x` and `y`, as the chord of the two strands of a crossing does.  Then the
conjugation with `exp(T c / 2)` carries the series of the gaps outside the pair to each other.  It
carries the series of the gap inside the pair to the product of the series of the three gaps at the
pair, the middle one inverted, as it is for the labels of the regions around a crossing.

## Main results

* `Kontsevich.Bracketed.gap_pair_mul_halfExp`: the gaps outside the crossing.
* `Kontsevich.Bracketed.gap_pair_mid_mul_halfExp`: the gap inside the crossing.
-/

open Associator PowerSeries
open NonAssocWord (substAt length_substAt length_mul length_coe)
open Kontsevich.Level.Shape (pair)

noncomputable section

namespace Kontsevich.Bracketed

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A]
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
  (hφ : IsDrinfeldAssociator (1 : k) φ)

/-- The series `exp(T c / 2)` commutes with the series with coefficients that commute with `c`. -/
theorem commute_halfExp {c : A} {f : PowerSeries A}
    (h : ∀ d, coeff d f ∈ Subalgebra.centralizer k {c}) : Commute (halfExp k c) f :=
  PowerSeries.commute_of_forall_coeff fun d e => by
    rw [coeff_halfExp]
    exact (Commute.pow_left ((Subalgebra.mem_centralizer_iff k).1 (h e) c rfl) d).smul_left _

/-- The series of the gap between two letters. -/
def midUnit (x y : A) : (PowerSeries A)ˣ :=
  evalUnit hφ x (-x - y) * halfUnit k x * halfUnit k x * evalUnit hφ (-x - y) x

theorem halfUnit_mul_midUnit_inv_mul (x y : A) :
    halfUnit k (x + y) * (midUnit hφ x y)⁻¹ * halfUnit k (x + y) = midUnit hφ y x := by
  have h1 := halfUnit_add hφ x y
  have h2 := halfUnit_add hφ y x
  rw [add_comm y x] at h2
  nth_rw 1 [h2]
  rw [h1, midUnit, midUnit, show -y - x = -x - y by abel, ← evalUnit_inv hφ x (-x - y),
    ← evalUnit_inv hφ x y]
  group

/-- The series of the gap inside an innermost pair. -/
theorem gap_pair_one (a : ℕ → A) : gap φ a pair 1 = midUnit hφ (a 0) (a 1) := by
  have e0 : letterSum a 0 1 = a 0 := Finset.sum_range_one _
  have e1 : letterSum a (0 + 1) 1 = a 1 := Finset.sum_range_one _
  change eval φ (letterSum a 0 1) (-letterSum a 0 1 - letterSum a (0 + 1) 1) *
    expSeries (1 : k) (a 0) *
      eval φ (-letterSum a 0 1 - letterSum a (0 + 1) 1) (letterSum a 0 1) = _
  rw [e0, e1, expSeries_one_eq, ← mul_assoc]
  rfl

variable {t : FreeMagma Unit} {i : ℕ} {a a' : ℕ → A} {c : A}

omit [Algebra ℚ k] [Algebra k A] in
/-- The letters with two of them put together, when the two are exchanged. -/
theorem collect_eq_of_swap (h0 : a' i = a (i + 1)) (h1 : a' (i + 1) = a i)
    (h2 : ∀ p, p ≠ i → p ≠ i + 1 → a' p = a p) : collect a' i 2 = collect a i 2 := by
  funext p
  rcases lt_trichotomy p i with h | rfl | h
  · rw [collect_of_lt _ _ h, collect_of_lt _ _ h, h2 p h.ne (by omega)]
  · rw [collect_self, collect_self, letterSum, letterSum, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one, add_zero, h0, h1, add_comm]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [collect_add_one _ _ (by omega), collect_add_one _ _ (by omega),
      h2 _ (by omega) (by omega)]

omit [Algebra ℚ k] in
theorem collect_mem_centralizer (hc : ∀ p, p ≠ i → p ≠ i + 1 → Commute c (a p))
    (hs : Commute c (a i + a (i + 1))) (p : ℕ) :
    collect a i 2 p ∈ Subalgebra.centralizer k {c} := by
  refine (Subalgebra.mem_centralizer_iff k).2 ?_
  rintro _ rfl
  rcases lt_trichotomy p i with h | rfl | h
  · rw [collect_of_lt _ _ h]
    exact hc p h.ne (by omega)
  · rw [collect_self, letterSum, Finset.sum_range_succ, Finset.sum_range_one, add_zero]
    exact hs
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [collect_add_one _ _ (by omega)]
    exact hc _ (by omega) (by omega)

include hφ in
/-- At a crossing the series of the gaps outside the crossing do not change, if the element `c` of
the crossing commutes with the letters outside it and with the sum of its two letters. -/
theorem gap_pair_mul_halfExp (hi : i < t.length) (h0 : a' i = a (i + 1)) (h1 : a' (i + 1) = a i)
    (h2 : ∀ p, p ≠ i → p ≠ i + 1 → a' p = a p) (hc : ∀ p, p ≠ i → p ≠ i + 1 → Commute c (a p))
    (hs : Commute c (a i + a (i + 1))) {q : ℕ} (hq : q ≠ i + 1) :
    gap φ a (substAt pair t i) q * halfExp k c = halfExp k c * gap φ a' (substAt pair t i) q := by
  have hl : (pair : NonAssocWord Unit).length = 2 := rfl
  have hm := collect_mem_centralizer (k := k) hc hs
  rcases Nat.lt_or_ge i q with h | h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ q by omega)
    rw [show i + 2 + r = i + r + (pair : NonAssocWord Unit).length by rw [hl]; omega,
      gap_substAt_of_ge hφ _ _ hi (by omega), gap_substAt_of_ge hφ _ _ hi (by omega), hl,
      collect_eq_of_swap h0 h1 h2,
      (commute_halfExp fun d => coeff_gap_mem hφ (fun p _ => hm p) _ d).eq]
  · rw [gap_substAt_of_le hφ _ _ hi h, gap_substAt_of_le hφ _ _ hi h, hl,
      collect_eq_of_swap h0 h1 h2,
      (commute_halfExp fun d => coeff_gap_mem hφ (fun p _ => hm p) _ d).eq]

/-- The exchange of two letters in the gap between them, by the half twist of their chord `c`. -/
theorem midUnit_inv_mul_halfUnit {x y : A} (hx : Commute (c + (x + y)) x)
    (hy : Commute (c + (x + y)) y) :
    (midUnit hφ x y)⁻¹ * (halfUnit k (x + y) * halfUnit k (x + y)) * halfUnit k c =
        halfUnit k c * midUnit hφ y x ∧
      halfUnit k (x + y) * halfUnit k (x + y) * (midUnit hφ x y)⁻¹ * halfUnit k (-c) =
        halfUnit k (-c) * midUnit hφ y x := by
  obtain ⟨e, he⟩ : ∃ e, e = c + (x + y) := ⟨_, rfl⟩
  rw [← he] at hx hy
  have hxy : Commute e (x + y) := hx.add_right hy
  have hS : ∀ u ∈ ({x, y} : Set A), u ∈ Subalgebra.centralizer k {e} := by
    rintro _ (rfl | rfl)
    exacts [(Subalgebra.mem_centralizer_iff k).2 (by rintro _ rfl; exact hx),
      (Subalgebra.mem_centralizer_iff k).2 (by rintro _ rfl; exact hy)]
  have hX := hS x (Or.inl rfl)
  have hY := hS y (Or.inr rfl)
  have hZ := Subalgebra.sub_mem _ (Subalgebra.neg_mem _ hX) hY
  have hm : Commute (halfUnit k e) (midUnit hφ x y) := Units.ext (commute_halfExp
    (coeff_mul_mem (coeff_mul_mem (coeff_mul_mem (coeff_evalUnit_mem hφ hX hZ)
      (coeff_halfExp_mem hX)) (coeff_halfExp_mem hX)) (coeff_evalUnit_mem hφ hZ hX)))
  have hh : Commute (halfUnit k e) (halfUnit k (x + y)) := Units.ext (commute_halfExp
    (coeff_halfExp_mem (Subalgebra.add_mem _ hX hY)))
  have hc : halfUnit k c = halfUnit k e * (halfUnit k (x + y))⁻¹ := by
    refine Units.ext ((congrArg (halfExp k) ?_).trans (halfExp_add k hxy.neg_right))
    rw [he]
    abel
  have hc' : halfUnit k (-c) = (halfUnit k c)⁻¹ := Units.ext rfl
  rw [hc', hc, ← halfUnit_mul_midUnit_inv_mul hφ x y]
  generalize halfUnit k e = E at *
  generalize halfUnit k (x + y) = H at *
  generalize midUnit hφ x y = M at *
  constructor
  · calc M⁻¹ * (H * H) * (E * H⁻¹) = M⁻¹ * (H * H * E) * H⁻¹ := by group
      _ = M⁻¹ * E * H := by rw [← (hh.mul_right hh).eq]; group
      _ = E * H⁻¹ * (H * M⁻¹ * H) := by rw [← hm.inv_right.eq]; group
  · calc H * H * M⁻¹ * (E * H⁻¹)⁻¹ = H * (H * M⁻¹ * H * E⁻¹) := by group
      _ = H * (E⁻¹ * (H * M⁻¹ * H)) := by
        rw [(((hh.mul_right hm.inv_right).mul_right hh).inv_left).eq]
      _ = (E * H⁻¹)⁻¹ * (H * M⁻¹ * H) := by group

include hφ in
/-- At a crossing the series of the gap inside it changes like the label of a region. -/
theorem gap_pair_mid_mul_halfExp (hi : i < t.length) (h0 : a' i = a (i + 1))
    (h1 : a' (i + 1) = a i) (h2 : ∀ p, p ≠ i → p ≠ i + 1 → a' p = a p)
    (hc : ∀ p, p ≠ i → p ≠ i + 1 → Commute c (a p))
    (hx : Commute (c + (a i + a (i + 1))) (a i)) (hy : Commute (c + (a i + a (i + 1))) (a (i + 1)))
    {u : (PowerSeries A)ˣ} (hu : u.val = gap φ a (substAt pair t i) (i + 1)) :
    gap φ a (substAt pair t i) i * ↑u⁻¹ * gap φ a (substAt pair t i) (i + 2) * halfExp k c =
        halfExp k c * gap φ a' (substAt pair t i) (i + 1) ∧
      gap φ a (substAt pair t i) (i + 2) * ↑u⁻¹ * gap φ a (substAt pair t i) i * halfExp k (-c) =
        halfExp k (-c) * gap φ a' (substAt pair t i) (i + 1) := by
  have hl : (pair : NonAssocWord Unit).length = 2 := rfl
  have hs : Commute c (a i + a (i + 1)) := by
    have := (hx.add_right hy).sub_left (Commute.refl (a i + a (i + 1)))
    rwa [add_sub_cancel_right] at this
  obtain ⟨L, R, hS, hw⟩ := exists_gap_substAt hφ hi (collect a i 2)
  obtain ⟨hL, hR⟩ := hS _ (collect_mem_centralizer (k := k) hc hs)
  have hL' : Commute (halfUnit k c) L := Units.ext (commute_halfExp hL)
  have hR' : Commute (halfUnit k c) R := Units.ext (commute_halfExp hR)
  have w0 := hw pair a rfl 0 (Nat.zero_le _)
  have w1 := hw pair a rfl 1 (by rw [hl]; omega)
  have w2 := hw pair a rfl 2 (by rw [hl])
  have w1' := hw pair a' (collect_eq_of_swap h0 h1 h2) 1 (by rw [hl]; omega)
  have e2 : letterSum (fun p => a (i + p)) 0 2 = a i + a (i + 1) := by
    rw [letterSum, Finset.sum_range_succ, Finset.sum_range_one]
    rfl
  rw [gap_zero hφ, mul_one, add_zero] at w0
  rw [gap_pair_one hφ] at w1 w1'
  rw [gap_of_length_le hφ (fun p => a (i + p)) pair hl.le, hl, e2] at w2
  obtain rfl : u = L * midUnit hφ (a i) (a (i + 1)) * R := Units.ext (hu.trans w1)
  obtain ⟨k1, k2⟩ := midUnit_inv_mul_halfUnit hφ hx hy
  rw [w0, w2, w1', add_zero, h0, h1]
  have hc' : halfUnit k (-c) = (halfUnit k c)⁻¹ := Units.ext rfl
  rw [hc'] at k2
  constructor
  · refine congrArg Units.val (a₁ := L * R * (L * midUnit hφ (a i) (a (i + 1)) * R)⁻¹ *
      (L * (halfUnit k (a i + a (i + 1)) * halfUnit k (a i + a (i + 1))) * R) * halfUnit k c)
      (a₂ := halfUnit k c * (L * midUnit hφ (a (i + 1)) (a i) * R)) ?_
    generalize halfUnit k c = C at *
    generalize halfUnit k (a i + a (i + 1)) * halfUnit k (a i + a (i + 1)) = H at *
    generalize midUnit hφ (a i) (a (i + 1)) = M at *
    generalize midUnit hφ (a (i + 1)) (a i) = M' at *
    calc L * R * (L * M * R)⁻¹ * (L * H * R) * C = L * (M⁻¹ * H) * (R * C) := by group
      _ = L * (M⁻¹ * H * C) * R := by rw [← hR'.eq]; group
      _ = L * C * M' * R := by rw [k1]; group
      _ = C * (L * M' * R) := by rw [← hL'.eq]; group
  · refine congrArg Units.val (a₁ := L * (halfUnit k (a i + a (i + 1)) *
      halfUnit k (a i + a (i + 1))) * R * (L * midUnit hφ (a i) (a (i + 1)) * R)⁻¹ * (L * R) *
      halfUnit k (-c)) (a₂ := halfUnit k (-c) * (L * midUnit hφ (a (i + 1)) (a i) * R)) ?_
    rw [hc']
    generalize halfUnit k c = C at *
    generalize halfUnit k (a i + a (i + 1)) * halfUnit k (a i + a (i + 1)) = H at *
    generalize midUnit hφ (a i) (a (i + 1)) = M at *
    generalize midUnit hφ (a (i + 1)) (a i) = M' at *
    calc L * H * R * (L * M * R)⁻¹ * (L * R) * C⁻¹ = L * (H * M⁻¹) * (R * C⁻¹) := by group
      _ = L * (H * M⁻¹ * C⁻¹) * R := by rw [← hR'.inv_left.eq]; group
      _ = L * C⁻¹ * M' * R := by rw [k2]; group
      _ = C⁻¹ * (L * M' * R) := by rw [← hL'.inv_left.eq]; group

end Kontsevich.Bracketed
