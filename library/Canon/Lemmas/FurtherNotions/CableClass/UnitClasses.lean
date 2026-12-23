/-
The units of the cables in the colimit of the rank-one theory.
-/
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.DottedAnnulus
import Canon.FurtherNotions.CableColimit

/-!
# Units of cables in the colimit of the rank-one theory

In the rank-one theory, at `N = 1`, an annulus with `N - 1 = 0` dots takes the unit of a cable to the
unit of the cable with a further pair of opposite parallels.  So both have one class in the colimit.

## Main results

* `FurtherNotions.cableColimit.exists_pair_constantTheory`: the great circle without parallels and with
  one pair of them.
-/

noncomputable section

open scoped Manifold
open Metric Lasagna

namespace FurtherNotions.cableColimit

/-- In the rank-one theory the units of the great circle without parallels and with one pair of
opposite parallels have one class in the colimit. -/
theorem exists_pair_constantTheory : ∃ k k' : Index ∅ (0 : Fin 1 → ℤ),
    k.1 = DottedAnnulus.noCopy ∧ k'.1 = DottedAnnulus.onePair ∧
      (Submodule.Quotient.mk (of (ConstantTheory.constantTheory ℚ) DottedAnnulus.T k 0
        (ConstantTheory.scalar ℚ 0 1)) : _ ⧸ Submodule.span ℚ (relators _ DottedAnnulus.T ∅ 0)) =
        Submodule.Quotient.mk (of (ConstantTheory.constantTheory ℚ) DottedAnnulus.T k' 0
          (ConstantTheory.scalar ℚ 0 1)) := by
  let A := ConstantTheory.constantTheory ℚ
  let k : Index ∅ (0 : Fin 1 → ℤ) := ⟨DottedAnnulus.noCopy, by simp, by simp⟩
  have hi : (0 : Fin 1) ∉ (∅ : Finset (Fin 1)) := Finset.notMem_empty 0
  obtain ⟨E, hE, -⟩ := DottedAnnulus.exists_isDottedAnnulus
  let x : A.space roundUnknot (0, ((1 : ℕ) : ℤ) - 1) := ConstantTheory.scalar ℚ _ 1
  have hc : ConstantTheory.coefficient ℚ _ x = 1 := ConstantTheory.coefficient_scalar ℚ 1
  have hx : A.IsDot x := fun C _ Z _ => by
    refine (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one C.surface _)
      fun _ : Unit => x).trans (Eq.trans ?_
        (ConstantTheory.of_scalar_prod (ConstantTheory.degree_one Z.surface _)
          fun e : Empty => e.elim).symm)
    rw [Fintype.prod_unique, Finset.univ_eq_empty, Finset.prod_empty, hc]
  have hr := (Submodule.Quotient.eq (Submodule.span ℚ (relators A DottedAnnulus.T ∅ 0))).2
    (Submodule.subset_span (Or.inr ⟨k, 0, hi, E, 0, ConstantTheory.scalar ℚ 0 1, hE,
      Or.inl ⟨x, hx, rfl⟩⟩))
  refine ⟨k, k.addPair hi, rfl, rfl, hr.trans (congrArg Submodule.Quotient.mk ?_)⟩
  have key : ∀ (q : ℤ × ℤ) (r : ℚ), q = 0 → r = 1 →
      of A DottedAnnulus.T (k.addPair hi) q (ConstantTheory.scalar ℚ q r) =
        of A DottedAnnulus.T (k.addPair hi) 0 (ConstantTheory.scalar ℚ 0 1) := by
    rintro q r rfl rfl
    rfl
  let w : ∀ b : Option Unit, ConstantTheory.Line ℚ (b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => 0) :=
    fun b => match b with
      | none => x
      | some () => ConstantTheory.scalar ℚ 0 1
  refine key _ (∏ b, ConstantTheory.coefficient ℚ _ (w b))
    ((ConstantTheory.degree_one E.surface _).trans (by simp [Fintype.sum_option])) ?_
  rw [Fintype.prod_option, Fintype.prod_unique]
  exact (congrArg₂ (· * ·) hc (ConstantTheory.coefficient_scalar ℚ 1)).trans (one_mul _)

end FurtherNotions.cableColimit

end
