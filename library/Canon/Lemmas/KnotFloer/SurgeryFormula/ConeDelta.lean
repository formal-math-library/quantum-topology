/-
The criterion on kernels of powers of the variable for the surgery cones.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeLabels
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConePlus

/-!
# Identifying a complex with a surgery cone by `HF^δ`

A complex with homology of the type of `HF⁺` has the relatively graded homology of a surgery cone
as soon as, for arbitrarily large `n`, the kernel of `U ^ n` in it has that of the same kernel in
some finite window of the cone.  For decreasing labels the windows are those of the cone with
reversed labels and step `-1`.

## Main results

* `SurgeryFormula.hasRelativelyGradedEquiv_coneHomologyDegree_of_delta`: increasing labels.
* `SurgeryFormula.hasRelativelyGradedEquiv_coneHomologyDegree_of_delta_neg`: decreasing labels.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis.ConeTails
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {G : Type*} (C : KnotComplex G) (hC : HasFlipEquivalence C) (s : ℤ → ℤ)

/-- Outside `[M, N)` the labels are large above and small below. -/
def IsWindow (step M N : ℤ) : Prop :=
  M + step ≤ N ∧ M ≤ N ∧ (∀ n, N ≤ n → (∀ x, C.alexander x ≤ s n) ∧ 1 ≤ s n) ∧
    ∀ n, n < M → (∀ x, s n ≤ C.alexander x) ∧ s n ≤ -1

/-- Labels that grow without bound above and fall without bound below have a window, beyond any
given one. -/
theorem exists_isWindow (step : ℤ) (htop : ∀ r, ∃ N, ∀ n ≥ N, r ≤ s n)
    (hbot : ∀ r, ∃ M, ∀ n ≤ M, s n ≤ r) (M₀ N₀ : ℤ) :
    ∃ M N, M ≤ M₀ ∧ N₀ ≤ N ∧ IsWindow C s step M N := by
  have : Finite G := C.finite_generator
  obtain ⟨a, ha⟩ := (Set.finite_range C.alexander).bddAbove
  obtain ⟨b, hb⟩ := (Set.finite_range C.alexander).bddBelow
  obtain ⟨N, hN⟩ := htop (max a 1)
  obtain ⟨M, hM⟩ := hbot (min b (-1))
  refine ⟨min M M₀, max (max N N₀) (max (min M M₀) (min M M₀ + step)), min_le_right _ _,
    by omega, by omega, by omega, fun n hn => ?_, fun n hn => ?_⟩
  · have h := hN n (by omega)
    exact ⟨fun x => le_trans (ha ⟨x, rfl⟩) (le_trans (le_max_left _ _) h),
      le_trans (le_max_right _ _) h⟩
  · have h := hM n (by omega)
    exact ⟨fun x => le_trans h (le_trans (min_le_left _ _) (hb ⟨x, rfl⟩)),
      le_trans h (min_le_right _ _)⟩

/-- The labels `⌊(i + p k) / q⌋` grow without bound above and fall without bound below for
`p, q > 0`. -/
theorem tendsto_rationalLabel (i : ℤ) {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    (∀ r, ∃ N, ∀ k ≥ N, r ≤ (i + p * k) / q) ∧ ∀ r, ∃ M, ∀ k ≤ M, (i + p * k) / q ≤ r := by
  refine ⟨fun r => ⟨|r * q - i|, fun k hk => ?_⟩, fun r => ⟨-|r * q - i|, fun k hk => ?_⟩⟩
  · rw [Int.le_ediv_iff_mul_le hq]
    have h1 := le_abs_self (r * q - i)
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ p by omega)
      (le_trans (abs_nonneg (r * q - i)) hk)]
  · refine Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hq).2 ?_)
    have h1 := neg_abs_le (r * q - i)
    have h2 : k ≤ 0 := le_trans hk (neg_nonpos.2 (abs_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ p by omega) (neg_nonneg.2 h2)]

variable {C s} {B : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

/-- **The criterion for a cone with any step and compatible grading.** -/
theorem hasRelativelyGradedEquiv_cone_of_delta {step : ℤ} {sh : ℤ → ℤ}
    (hsh : ∀ n, sh (n + step) = sh n + 2 * s n) (P : IsPlusComplex U δ gr)
    (hP : IsPlusType (homologyPiece U δ gr))
    (h : ∀ N₁ : ℕ, ∃ n ≥ N₁, ∃ M N, IsWindow C s step M N ∧
      ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N))
        (windowEnd (coneDifferential C hC s step) (window C s step M N))
        (fun x : window C s step M N => shiftGrading C s sh x),
        HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
          (deltaPiece PW.commute (fun x : window C s step M N => shiftGrading C s sh x) n)) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (coneU C s) (coneDifferential C hC s step) (shiftGrading C s sh))
      (homologyPiece U δ gr) := by
  obtain ⟨-, -, M, N, ⟨h₁, hMN, hup, hdown⟩, -⟩ := h 0
  refine hasRelativelyGradedEquiv_of_delta (isPlusComplex_cone hC hsh) P
    (isPlusType_cone hC hsh h₁ hMN hup hdown) hP fun N₁ => ?_
  obtain ⟨n, hn, M', N', ⟨h₁', hMN', hup', hdown'⟩, PW, he⟩ := h N₁
  exact ⟨n, hn, hasRelativelyGradedEquiv_trans
    ((hasPlusWindow_cone hC hsh h₁' hMN' hup' hdown').equiv_delta n)
    (hasRelativelyGradedEquiv_symm he)⟩

/-- **The criterion for increasing consecutive labels.** -/
theorem hasRelativelyGradedEquiv_coneHomologyDegree_of_delta (P : IsPlusComplex U δ gr)
    (hP : IsPlusType (homologyPiece U δ gr))
    (h : ∀ N₁ : ℕ, ∃ n ≥ N₁, ∃ M N, IsWindow C s 1 M N ∧
      ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s 1 M N))
        (windowEnd (coneDifferential C hC s 1) (window C s 1 M N))
        (fun x : window C s 1 M N => shiftGrading C s (coneShift s 1) x),
        HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
          (deltaPiece PW.commute
            (fun x : window C s 1 M N => shiftGrading C s (coneShift s 1) x) n)) :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC s 1) (homologyPiece U δ gr) := by
  have := hasRelativelyGradedEquiv_cone_of_delta hC (fun n => coneShift_succ s n) P hP h
  rw [shiftGrading_coneShift C s 1 zero_le_one] at this
  exact this

/-- The constants of the cone with reversed labels. -/
def reverseShift (s : ℤ → ℤ) (n : ℤ) : ℤ :=
  coneShift s 1 (-n)

/-- They grow by `2 s` against the step `-1`. -/
theorem reverseShift_add (n : ℤ) : reverseShift s (n + -1) = reverseShift s n + 2 * s (-n) := by
  rw [reverseShift, show -(n + -1) = -n + 1 by ring, coneShift_succ]
  rfl

/-- Reversing the labels keeps the homology degree by degree. -/
theorem exists_gradedEquiv_reverse :
    ∃ Φ : polynomialHomology (coneU C fun k => s (-k))
        (coneDifferential C hC (fun k => s (-k)) (-1)) ≃ₗ[(ZMod 2)[X]] coneHomology C hC s 1,
      ∀ k x, x ∈ homologyPiece (coneU C fun k => s (-k)) (coneDifferential C hC (fun k => s (-k)) (-1))
        (shiftGrading C (fun k => s (-k)) (reverseShift s)) k ↔
          Φ x ∈ coneHomologyDegree C hC s 1 (k + 0) :=
  exists_gradedEquiv_of_basisEquiv (commute_coneU_coneDifferential C hC _ (-1))
    (commute_coneU_coneDifferential C hC s 1)
    (Equiv.ofBijective _ ⟨relabel_injective C s (Equiv.neg ℤ).injective,
      relabel_surjective C s (Equiv.neg ℤ).surjective⟩)
    (mapDomain_relabel_coneU C s _)
    (mapDomain_relabel_coneDifferential C hC s fun k => show -(k + -1) = -k + 1 by ring)
    (c := 0) (by
      rintro (⟨k, p⟩ | ⟨k, p⟩)
      · exact (coneGrading_one_inl C s _).trans (add_zero _).symm
      · exact (coneGrading_one_inr C s _).trans (add_zero _).symm)

/-- **The criterion for decreasing consecutive labels**, read on the reversed ones. -/
theorem hasRelativelyGradedEquiv_coneHomologyDegree_of_delta_neg (P : IsPlusComplex U δ gr)
    (hP : IsPlusType (homologyPiece U δ gr))
    (h : ∀ N₁ : ℕ, ∃ n ≥ N₁, ∃ M N, IsWindow C (fun k => s (-k)) (-1) M N ∧
      ∃ PW : IsPlusComplex (windowEnd (coneU C fun k => s (-k)) (window C (fun k => s (-k)) (-1) M N))
        (windowEnd (coneDifferential C hC (fun k => s (-k)) (-1))
          (window C (fun k => s (-k)) (-1) M N))
        (fun x : window C (fun k => s (-k)) (-1) M N =>
          shiftGrading C (fun k => s (-k)) (reverseShift s) x),
        HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
          (deltaPiece PW.commute (fun x : window C (fun k => s (-k)) (-1) M N =>
            shiftGrading C (fun k => s (-k)) (reverseShift s) x) n)) :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC s 1) (homologyPiece U δ gr) :=
  let ⟨Φ, hΦ⟩ := exists_gradedEquiv_reverse hC
  hasRelativelyGradedEquiv_trans (hasRelativelyGradedEquiv_symm ⟨Φ, 0, hΦ⟩)
    (hasRelativelyGradedEquiv_cone_of_delta hC (fun n => reverseShift_add n) P hP h)

end KnotFloer.SurgeryFormula
