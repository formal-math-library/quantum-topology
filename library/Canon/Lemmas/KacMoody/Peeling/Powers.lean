/-
The endomorphisms of a divided power in degrees up to zero.
-/
import Canon.Lemmas.KacMoody.DividedPowerTruncation
import Canon.Lemmas.KacMoody.Lowest.Canonical

/-!
# The endomorphisms of a divided power

The 2-endomorphisms of the power `E_i^r` have lowest degree `-d_i r (r - 1)`, and the idempotent of
the divided power `E_i^(r)` passes through that degree. So the divided power has no 2-endomorphisms
of negative degree, and only scalars in degree zero.

* `Supplements.divIdem_corner`: the statement.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KacMoody.U

namespace Supplements

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hQsymm ht in
/-- The 2-endomorphisms of a power of a letter have the lowest degree `-d_i r (r - 1)`. -/
theorem isLowest_replicate (s : ℤˣ) (i : I) (r : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, r)] = mu) :
    U.IsLowest C hα hQ0 hQ (U.word k α h Q c [(s, i, r)] lam mu hw)
      (U.word k α h Q c [(s, i, r)] lam mu hw) (2 * divShift C [(s, i, r)]) := by
  have hword : (U.word k α h Q c [(s, i, r)] lam mu hw).1 = List.replicate r (s, i) := by
    simp [U.word, divHom, plainWord]
  rcases le_total (((s : ℤˣ) : ℤ) * h i lam) (-(r : ℤ)) with hs | hs
  · have H := U.isLowest_sorted c C hα hQ0 hQ hQsymm ht s i (a := r) (b := 0) (c' := r) (d := 0)
      (add_comm _ _) (U.word k α h Q c [(s, i, r)] lam mu hw)
      (U.word k α h Q c [(s, i, r)] lam mu hw) (by simpa using hword) (by simpa using hword)
      (by rw [Nat.cast_zero, zero_sub]; exact hs)
    have e : 2 * divShift C [(s, i, r)] = (C.d i : ℤ) * (((r : ℤ) - r) ^ 2 +
        (((0 : ℕ) : ℤ) - r - ((s : ℤˣ) : ℤ) * h i lam) * |(r : ℤ) - r| -
          (r.choose 2 + (0 : ℕ).choose 2 + r.choose 2 + (0 : ℕ).choose 2)) := by
      simp [divShift]
      ring
    rw [e]
    exact H
  · have hs' : ((-s : ℤˣ) : ℤ) * h i lam ≤ (r : ℤ) - (0 : ℕ) := by
      rw [Units.val_neg, neg_mul, Nat.cast_zero, sub_zero]
      exact neg_le.1 hs
    have H := U.isLowest_sorted c C hα hQ0 hQ hQsymm ht (-s) i (a := 0) (b := r) (c' := 0) (d := r)
      (add_comm _ _) (U.word k α h Q c [(s, i, r)] lam mu hw)
      (U.word k α h Q c [(s, i, r)] lam mu hw) (by simpa using hword) (by simpa using hword)
      hs'
    have e : 2 * divShift C [(s, i, r)] = (C.d i : ℤ) * ((((0 : ℕ) : ℤ) - (0 : ℕ)) ^ 2 +
        ((r : ℤ) - (0 : ℕ) - ((-s : ℤˣ) : ℤ) * h i lam) * |((0 : ℕ) : ℤ) - (0 : ℕ)| -
          ((0 : ℕ).choose 2 + r.choose 2 + (0 : ℕ).choose 2 + r.choose 2)) := by
      simp [divShift]
      ring
    rw [e]
    exact H

include hQsymm ht in
/-- The corner of the idempotent of a divided power vanishes in negative degrees and consists of
scalars in degree zero. -/
theorem divIdem_corner (s : ℤˣ) (i : I) (r : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, r)] = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    let e := divIdem k α h Q c [(s, i, r)] lam mu hw
    let p := U.word k α h Q c [(s, i, r)] lam mu hw
    (∀ d < 0, ∀ x ∈ Grading.deg p p d, e ≫ x ≫ e = 0) ∧
      ∀ x ∈ Grading.deg p p 0, ∃ z : k, e ≫ x ≫ e = z • e := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro e p
  have hL := isLowest_replicate c C hα hQ0 hQ hQsymm ht s i r lam mu hw
  obtain ⟨D, y, hDy, hDyD, hD, hy⟩ :=
    exists_divIdem_eq_comp k α h Q c C hα hQ0 hQ [(s, i, r)] lam mu hw
  have he : e ≫ e = e := divIdem_comp_self k α h Q c hQ0 _ lam mu hw
  have he0 : e ∈ Grading.deg _ _ 0 := divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam mu hw
  have hDy' : e = D ≫ y := hDy
  have hcorner : ∀ {d : ℤ} {x : p ⟶ p},
      x ∈ Grading.deg _ _ d → e ≫ x ≫ e ∈ Grading.deg _ _ d := fun hx =>
    Grading.mem_of_eq (by ring) (Grading.comp_mem he0 (Grading.comp_mem hx he0))
  constructor
  · intro d hd x hx
    refine Grading.eq_zero_of_comp_eq_of_vanishBelow (N' := -(2 * divShift C [(s, i, r)]))
      (Grading.mem_of_eq (neg_neg _).symm hD) (hL.1.mono (by omega)) (hcorner hx) (y' := y) ?_
    rw [← hDy']
    simp only [Category.assoc, he]
  · intro x hx
    by_cases h0 : e = 0
    · exact ⟨0, by rw [h0]; simp⟩
    · have := Grading.exists_smul_of_isLowest (k := k) (N := -(2 * divShift C [(s, i, r)]))
        (Grading.mem_of_eq (neg_neg _).symm hD) hy hDyD (by rw [neg_neg]; exact hL)
        (fun z hz => by
          rw [← hDy'] at hz
          exact (smul_eq_zero.1 hz).resolve_right h0) (hcorner hx) (by
          rw [← hDy']
          simp only [Category.assoc, he])
      rwa [← hDy'] at this

end Supplements
