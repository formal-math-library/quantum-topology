/-
Three colours with the third roots of unity as weights.
-/
import Canon.Lemmas.Lasagna.WeightedColouring.Functional
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Three colours with the third roots of unity as weights

The third roots of unity are weights of three colours for every `N`: the unit of the grading is a
root of unity of order `3 (N - 1)`.  In the lasagna algebra of these colours the unknot has classes
of `N - 1` dots, and classes of fewer dots have the value `0` on a sphere.  Quantum degrees that
differ by multiples of `3 (N - 1)` have the same classes.

## Main results

* `Lasagna.ColourWeights.exists_isDot`: there are dots.
* `Lasagna.ColourWeights.exists_evaluate_eq`: labels of other degrees.
* `Lasagna.ColourWeights.thirdRoots N`: the weights.
* `Lasagna.ColourWeights.sphereValue_thirdRoots`: fewer dots have the value `0`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set StatementNotions
open FloerLinks.ColouringTheory

noncomputable section

namespace Lasagna.ColourWeights

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section General

variable {C R : Type} [Fintype C] [CommRing R] {N : ℕ} (w : ColourWeights C R N)

/-- If the number of colours is invertible, then there are dots. -/
theorem exists_isDot (h : IsUnit (Fintype.card C : R)) : ∃ x, w.theory.IsDot x := by
  obtain ⟨p, hp⟩ := isPreconnected_roundUnknot.2
  obtain ⟨r, hr⟩ := h.exists_left_inv
  refine ⟨⟨fun κ => r * ((w.weight (κ ⟨p, hp⟩))⁻¹ : Rˣ), fun h0 => absurd rfl h0, fun κ => ?_⟩,
    w.isDot_iff.2 ?_⟩
  · change r * ((w.weight (w.turn (κ ⟨p, hp⟩)))⁻¹ : Rˣ) =
      (w.root ^ ((N : ℤ) - 1) : Rˣ) * (r * ((w.weight (κ ⟨p, hp⟩))⁻¹ : Rˣ))
    rw [w.weight_turn, mul_inv, ← zpow_neg, neg_sub, Units.val_mul]
    ring
  · change ∑ y, (w.weight y : R) * (r * ((w.weight y)⁻¹ : Rˣ)) = 1
    simp_rw [mul_left_comm _ r, Units.mul_inv, mul_one]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.card_univ, hr]

omit [Fintype C] in
/-- **Periods.**  Quantum degrees with one power of the unit of the grading have the same
classes. -/
theorem part_eq_of_zpow_eq (K : SphereLink) {a b e : ℤ} (h : w.root ^ a = w.root ^ b) :
    w.part K (e, a) = w.part K (e, b) := by
  ext u
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [h]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {α : Fin m → ℤ} {c : Multiplicity α} {i : Fin m}

/-- **Other degrees.**  If the unit of the grading has one power at `a` and `b`, then the image of a
class under an annulus with a label of degree `a` is that of another with a label of degree `b`. -/
theorem exists_evaluate_eq (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
      cable T c.1) (cable T (addPair c.1 i))) {a b : ℤ} (h : w.root ^ a = w.root ^ b) {d : ℤ}
    (y : w.theory.space roundUnknot (0, a)) (v : w.theory.space (cable T c.1) (0, d)) :
    letI := optionOrder Unit
    ∃ (y' : w.theory.space roundUnknot (0, b)) (v' : w.theory.space (cable T c.1) (0, d + a - b)),
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => w.theory.space (cable T q.1.1) q.2)
          (c.addPair i, E.surface.degree N fun o : Option Unit =>
            o.elim (0, b) fun _ => (0, d + a - b))
          (w.theory.evaluate E (fun o : Option Unit => o.elim (0, b) fun _ => (0, d + a - b))
            fun o => match o with
            | none => y'
            | some () => v') =
        DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => w.theory.space (cable T q.1.1) q.2)
          (c.addPair i, E.surface.degree N fun o : Option Unit => o.elim (0, a) fun _ => (0, d))
          (w.theory.evaluate E (fun o : Option Unit => o.elim (0, a) fun _ => (0, d))
            fun o => match o with
            | none => y
            | some () => v) := by
  let := optionOrder Unit
  have key : ∀ {p q : ℤ × ℤ} (x : w.part (cable T (addPair c.1 i)) p)
      (x' : w.part (cable T (addPair c.1 i)) q), p = q → x.1 = x'.1 →
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => w.theory.space (cable T q.1.1) q.2)
        (c.addPair i, p) x = DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
          w.theory.space (cable T q.1.1) q.2) (c.addPair i, q) x' := by
    rintro p _ x x' rfl hx
    exact congrArg _ (Subtype.ext hx)
  have h' : w.root ^ d = w.root ^ (d + a - b) := by
    rw [zpow_sub, zpow_add, h, mul_inv_cancel_right]
  refine ⟨⟨y.1, (w.part_eq_of_zpow_eq _ h).le y.2⟩, ⟨v.1, (w.part_eq_of_zpow_eq _ h').le v.2⟩,
    key _ _ ?_ ?_⟩
  · simp only [Surface.degree, Fintype.sum_option, Finset.univ_unique, Finset.sum_singleton,
      Option.elim]
    congr 1
    ext <;> simp [add_comm]
  · refine (w.coe_evaluation E _ _).trans (Eq.trans ?_ (w.coe_evaluation E _ _).symm)
    congr 1
    funext o
    rcases o with _ | _ <;> rfl

end General

/-- A root of unity of order `3 (N - 1)`. -/
def gradingRoot (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (3 * (N - 1) : ℕ))) (Complex.exp_ne_zero _)

/-- Its order. -/
theorem isPrimitiveRoot_gradingRoot {N : ℕ} (hN : 1 < N) :
    IsPrimitiveRoot (gradingRoot N) (3 * (N - 1)) :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp _ (by omega))

/-- **Three colours** whose discs have the third roots of unity as weights. -/
def thirdRoots (N : ℕ) : ColourWeights (Fin 3) ℂ N where
  weight c := (gradingRoot N ^ (1 - (N : ℤ))) ^ (c : ℕ)
  turn := finRotate 3
  root := gradingRoot N
  weight_turn c := by
    have h : (gradingRoot N ^ (1 - (N : ℤ))) ^ 3 = 1 := by
      rcases lt_or_ge 1 N with hN | hN
      · rw [← zpow_natCast, ← zpow_mul, (isPrimitiveRoot_gradingRoot hN).zpow_eq_one_iff_dvd]
        exact ⟨-1, by push_cast [hN.le]; ring⟩
      · have h1 : gradingRoot N = 1 := Units.ext (by simp [gradingRoot, Nat.sub_eq_zero_of_le hN])
        rw [h1, one_zpow, one_pow]
    fin_cases c
    · simp
    · simp [pow_succ]
    · simpa [← pow_succ'] using h.symm

/-- **Fewer than `N - 1` dots** have the value `0` on a sphere. -/
theorem sphereValue_thirdRoots {N n : ℕ} (hn : n + 1 < N)
    (y : (thirdRoots N).theory.space roundUnknot (0, 2 * n + 1 - N)) :
    (thirdRoots N).sphereValue (y : (thirdRoots N).part roundUnknot (0, 2 * n + 1 - N)).1 = 0 := by
  refine (thirdRoots N).sphereValue_eq_zero (fun h => ?_) y
  obtain ⟨e, he⟩ := ((isPrimitiveRoot_gradingRoot (by omega)).zpow_eq_one_iff_dvd _).1 h
  push_cast [show 1 ≤ N by omega] at he
  have h1 : -1 < e := by nlinarith
  have h2 : e < 0 := by nlinarith
  omega

end Lasagna.ColourWeights

end
