/-
Lemmas only: a complex with two filtered equivalent forms has a symmetric Euler sum.
-/
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.TopDegree

/-!
# Symmetric ranks

The generators of a complex carry a degree `M` and a level `A`, and there are two differentials, one
graded by `M` and filtered by `A`, the other graded by `M - 2 A` and filtered by `- A`, with the
same associated graded complex.  Both are filtered equivalent to one reference complex, and the
homologies of both have greatest degree zero.  Then the Euler sum of the generators is that of the
reference complex up to sign and a power of the variable, and it does not change under inversion of
the variable.

## Main results

* `FurtherNotions.LinkKnotFloer.levelRank_neg_of_areFilteredHomotopyEquivalent`: the ranks.
* `FurtherNotions.LinkKnotFloer.eulerSum_of_areFilteredHomotopyEquivalent`: the Euler sum.
-/

open Finsupp FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- A function on pairs of integers with finite support that is symmetric up to a shift is
symmetric. -/
theorem symmetric_of_shifted {r : ℤ × ℤ → ℕ} (hf : (Function.support r).Finite) {j : ℤ}
    (h : ∀ m a, r (m - 2 * a, -a) = r (m, a + j)) (m a : ℤ) : r (m - 2 * a, -a) = r (m, a) := by
  obtain rfl | hj := eq_or_ne j 0
  · simpa using h m a
  have hp : ∀ m a, r (m + 2 * j, a) = r (m, a) := fun m a => by
    have h₁ := h m (a - j)
    have h₂ := h (m - 2 * (a - j)) (-a)
    rw [show m - 2 * (a - j) - 2 * -a = m + 2 * j by ring, neg_neg,
      show -a + j = -(a - j) by ring, h₁, sub_add_cancel] at h₂
    exact h₂
  have h₀ : ∀ m a, r (m, a) = 0 := fun m a => by
    by_contra hr
    have hn : ∀ n : ℕ, r (m + 2 * j * n, a) ≠ 0 := fun n => by
      induction n with
      | zero => simpa using hr
      | succ n ih =>
        rwa [Nat.cast_succ, show m + 2 * j * ((n : ℤ) + 1) = m + 2 * j * n + 2 * j by ring, hp]
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (m + 2 * j * n, a))
      (fun n n' hnn => ?_) hn hf
    have h₁ := congrArg Prod.fst hnn
    simpa [hj] using h₁
  rw [h₀, h₀]

variable {G G₀ : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {B M A : G → ℤ}

/-- A relatively graded complex is graded by every function that gives its relative degrees. -/
theorem isGradedDifferential_of_isRelativelyGradedComplex
    (h : IsRelativelyGradedComplex d deg B) (hM : ∀ x y m, deg x y m → M x - M y = m)
    (hA : ∀ x y m, deg x y m → A x - A y = B x - B y) : IsGradedDifferential d M A where
  sq := h.d_comp_d
  degree x y hy := by
    have := hM _ _ _ (h.deg_of_mem_support x y hy)
    omega
  level x y hy := by
    have := hA _ _ _ (h.deg_of_mem_support x y hy)
    have := h.level_le_of_mem_support x y hy
    omega

/-- The Euler sum of shifted degrees. -/
theorem eulerSum_sub_left (M A : G → ℤ) (c : ℤ) :
    IsKnotFilteredComplex.eulerSum (fun x => M x - c) A =
      (c.negOnePow : ℤ) • IsKnotFilteredComplex.eulerSum M A := by
  refine Eq.trans (finsum_congr fun x => ?_) (smul_finsum _ _).symm
  rw [Int.negOnePow_sub, Units.val_mul, mul_comm, mul_smul]

/-- The degrees of the homology for shifted degrees. -/
theorem isGreatest_classDegrees_sub {c : ℤ} (h : IsGreatest (classDegrees d M) c) :
    IsGreatest (classDegrees d fun x => M x - c) 0 := by
  have hm : ∀ e, e ∈ classDegrees d (fun x => M x - c) ↔ e + c ∈ classDegrees d M := fun e => by
    simp only [classDegrees, Set.mem_ofPred_eq, sub_eq_iff_eq_add]
  refine ⟨(hm 0).2 ((zero_add c).symm ▸ h.1), fun e he => ?_⟩
  have := h.2 ((hm e).1 he)
  omega

variable {d₀ : (G₀ →₀ ZMod 2) →ₗ[ZMod 2] (G₀ →₀ ZMod 2)} {deg₀ : G₀ → G₀ → ℤ → Prop}
  {M₀ A₀ : G₀ → ℤ} {d' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {deg' : G → G → ℤ → Prop} {B' : G → ℤ}

section TwoForms

variable [Finite G] (e : AreFilteredHomotopyEquivalent d₀ deg₀ A₀ d deg B)
  (e' : AreFilteredHomotopyEquivalent d₀ deg₀ A₀ d' deg' B') (hjoin : ∀ x y, ∃ m, deg₀ x y m)
  (hM₀ : ∀ x y m, deg₀ x y m → M₀ x - M₀ y = m) (hM : ∀ x y m, deg x y m → M x - M y = m)
  (hA : ∀ x y m, deg x y m → A x - A y = B x - B y)
  (hM' : ∀ x y m, deg' x y m → M x - 2 * A x - (M y - 2 * A y) = m)
  (hA' : ∀ x y m, deg' x y m → -A x - -A y = B' x - B' y)
  (hpart : levelPart (fun x => -A x) (fun x => -A x) d' = levelPart A A d) {c : ℤ}
  (h₀ : IsGreatest (classDegrees d₀ M₀) c) (h : IsGreatest (classDegrees d M) 0)
  (h' : IsGreatest (classDegrees d' fun x => M x - 2 * A x) 0)

include e e' hjoin hM₀ hM hA hM' hA' hpart h₀ h h'

/-- **The ranks of a complex with two equivalent forms** that have the same associated graded
complex are symmetric. -/
theorem levelRank_neg_of_areFilteredHomotopyEquivalent (m a : ℤ) :
    levelRank d M A (m - 2 * a, -a) = levelRank d M A (m, a) := by
  have hM₀' : ∀ x y m, deg₀ x y m → M₀ x - c - (M₀ y - c) = m := fun x y m hm => by
    rw [sub_sub_sub_cancel_right, hM₀ x y m hm]
  have hc := isGreatest_classDegrees_sub h₀
  have hB : ∀ x y m, deg₀ x y m → A₀ x - A₀ y = A₀ x - A₀ y := fun _ _ _ _ => rfl
  obtain ⟨k, hk⟩ := exists_levelRank_eq e hjoin hM₀' hM hB hA hc h
  obtain ⟨k', hk'⟩ := exists_levelRank_eq e' hjoin hM₀' hM' hB hA' hc h'
  refine symmetric_of_shifted finite_support_levelRank (j := k - k') (fun m a => ?_) m a
  have hr : levelRank d' (fun x => M x - 2 * A x) (fun x => -A x) (m, a) =
      levelRank d M A (m - 2 * a, -a) := by
    rw [levelRank, levelRank, hpart]
    have e : ∀ m, {x | (M x - 2 * A x, -A x) = (m, a)} = {x | (M x, A x) = (m - 2 * a, -a)} :=
      fun m => Set.ext fun x => by
        simp only [Set.mem_ofPred_eq, Prod.ext_iff]
        omega
    have e₁ := e (m + 1)
    have e₂ : ∀ m a : ℤ, (m, a) + (1, 0) = (m + 1, a) := fun m a => by
      rw [Prod.mk_add_mk, add_zero]
    rw [show m + 1 - 2 * a = m - 2 * a + 1 by ring] at e₁
    rw [e₂, e₂, e, e₁]
  have h₁ := hk' (m, a - k')
  have h₂ := hk (m, a - k')
  rw [Prod.mk_add_mk, add_zero, sub_add_cancel] at h₁
  rw [Prod.mk_add_mk, add_zero, show a - k' + k = a + (k - k') by ring] at h₂
  rw [← hr, h₁, h₂]

/-- **Two equivalent forms** of a complex with the same associated graded complex. -/
theorem eulerSum_of_areFilteredHomotopyEquivalent [Finite G₀] :
    (∃ k, IsKnotFilteredComplex.eulerSum M A = (c.negOnePow : ℤ) •
      (LaurentPolynomial.T k * IsKnotFilteredComplex.eulerSum M₀ A₀)) ∧
    LaurentPolynomial.invert (IsKnotFilteredComplex.eulerSum M A) =
      IsKnotFilteredComplex.eulerSum M A := by
  have hM₀' : ∀ x y m, deg₀ x y m → M₀ x - c - (M₀ y - c) = m := fun x y m hm => by
    rw [sub_sub_sub_cancel_right, hM₀ x y m hm]
  have hB : ∀ x y m, deg₀ x y m → A₀ x - A₀ y = A₀ x - A₀ y := fun _ _ _ _ => rfl
  obtain ⟨k, hk⟩ := exists_levelRank_eq e hjoin hM₀' hM hB hA (isGreatest_classDegrees_sub h₀) h
  have hd := isGradedDifferential_of_isRelativelyGradedComplex e.2.1 hM hA
  have hd₀ := isGradedDifferential_of_isRelativelyGradedComplex e.1 hM₀' hB
  refine ⟨⟨k, ?_⟩, invert_eulerSum_of_symmetric hd
    (levelRank_neg_of_areFilteredHomotopyEquivalent e e' hjoin hM₀ hM hA hM' hA' hpart h₀ h h')⟩
  rw [eulerSum_eq_T_mul hd₀ hd hk, eulerSum_sub_left, mul_smul_comm]

end TwoForms

end FurtherNotions.LinkKnotFloer

end
