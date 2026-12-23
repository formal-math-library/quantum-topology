/-
The labels of a crossing that passes the height of a box.
-/
import Canon.Lemmas.FurtherNotions.WebsterBox.Family

/-!
# The labels of a crossing at a box

What lies above a box acts by `σ` and what lies below it by `ρ`, and the two actions commute.  A
crossing above the box that stands among strands with the labels `i` has the labels `i` below it and
`i`, with two labels exchanged, above it.  The same crossing below the box has these labels if the
box stands among strands with the exchanged labels.  So these labels stand on the right of
`IsBoxFamily.tau`.  With the labels `i` on both sides the equation would say that the crossings of
strands with different labels vanish.

## Main results

* `FurtherNotions.Webster.IsBoxFamily.labels_above`: both sides have the same labels above.
* `FurtherNotions.Webster.IsBoxFamily.labels_below`: both sides have the same labels below.
* `FurtherNotions.Webster.IsBoxFamily.eq_zero_of_tau_eq`: what the labels `i` on both sides would say.
-/

namespace FurtherNotions.Webster.IsBoxFamily

open KLRAlgebra

variable {I k N : Type*} [Field k] [AddCommGroup N] [Module k N]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν g : Multiset I}
  {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N} {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N} {q : ℕ}
  {φ : Seq ν → KLRAlgebra Q g →ₗ[k] N}

/-- What lies below a box does not change the labels above it. -/
theorem idem_apply_below (hφ : IsBoxFamily ρ σ q φ) (hρσ : ∀ x y, Commute (ρ x) (σ y)) (i : Seq ν)
    (x : KLRAlgebra Q (ν + g)) (d : KLRAlgebra Q g) :
    σ (KLRAlgebra.idem Q i) (ρ x (φ i d)) = ρ x (φ i d) := by
  rw [← Module.End.mul_apply, ← (hρσ _ _).eq, Module.End.mul_apply, hφ.idem]

/-- Both sides of the equation for a crossing have the labels `i` above, with two exchanged. -/
theorem labels_above (hφ : IsBoxFamily ρ σ q φ) (hρσ : ∀ x y, Commute (ρ x) (σ y)) (i : Seq ν)
    {b : ℕ} (hb : b < Multiset.card ν - 1) (x : KLRAlgebra Q (ν + g)) (d : KLRAlgebra Q g) :
    σ (KLRAlgebra.idem Q (i.swap ⟨b, hb⟩)) (σ (KLRAlgebra.tau Q ν b) (φ i d)) =
        σ (KLRAlgebra.tau Q ν b) (φ i d) ∧
      σ (KLRAlgebra.idem Q (i.swap ⟨b, hb⟩)) (ρ x (φ (i.swap ⟨b, hb⟩) d)) =
        ρ x (φ (i.swap ⟨b, hb⟩) d) := by
  refine ⟨?_, hφ.idem_apply_below hρσ _ x d⟩
  rw [← Module.End.mul_apply, ← map_mul, tau_of_lt Q hb, ← crossSum_mul_idem_comm, map_mul,
    Module.End.mul_apply, hφ.idem]

/-- Both sides of the equation for a crossing have the labels `i` below, with those of the box. -/
theorem labels_below (hφ : IsBoxFamily ρ σ q φ) (hρσ : ∀ x y, Commute (ρ x) (σ y)) (i : Seq ν)
    {b : ℕ} (hb : b < Multiset.card ν - 1) (hbq : b + 1 ≠ q) (s : Seq g) (d : KLRAlgebra Q g) :
    ρ (KLRAlgebra.idem Q (insertSeq i q s))
        (σ (KLRAlgebra.tau Q ν b) (φ i (KLRAlgebra.idem Q s * d))) =
      σ (KLRAlgebra.tau Q ν b) (φ i (KLRAlgebra.idem Q s * d)) ∧
    ρ (KLRAlgebra.idem Q (insertSeq i q s))
        (ρ (KLRAlgebra.tau Q (ν + g) (if b < q then b else b + Multiset.card g))
          (φ (i.swap ⟨b, hb⟩) (KLRAlgebra.idem Q s * d))) =
      ρ (KLRAlgebra.tau Q (ν + g) (if b < q then b else b + Multiset.card g))
        (φ (i.swap ⟨b, hb⟩) (KLRAlgebra.idem Q s * d)) := by
  rw [← hφ.tau i b hb hbq, and_self, ← Module.End.mul_apply, (hρσ _ _).eq, Module.End.mul_apply,
    (hφ.map i).idem, ← mul_assoc, idem_mul_idem]

/-- With the labels `i` on both sides, the equation for a crossing of strands with different labels
would say that it vanishes. -/
theorem eq_zero_of_tau_eq (hφ : IsBoxFamily ρ σ q φ) (hρσ : ∀ x y, Commute (ρ x) (σ y))
    {i : Seq ν} {b : ℕ} (hb : b < Multiset.card ν - 1) (hi : i.swap ⟨b, hb⟩ ≠ i)
    {x : KLRAlgebra Q (ν + g)} {d : KLRAlgebra Q g}
    (h : σ (KLRAlgebra.tau Q ν b) (φ i d) = ρ x (φ i d)) :
    σ (KLRAlgebra.tau Q ν b) (φ i d) = 0 := by
  rw [← (hφ.labels_above hρσ i hb x d).1, h, ← hφ.idem_apply_below hρσ i x d,
    ← Module.End.mul_apply, ← map_mul, idem_mul_idem_of_ne Q hi, map_zero, LinearMap.zero_apply]

end FurtherNotions.Webster.IsBoxFamily
