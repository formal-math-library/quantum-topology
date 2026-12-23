/-
Multiplicative functions on stated tangles with the corner values of the quantum trace, in the
proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.QuantumTrace.TriangleValues
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassMonoid
import Canon.Lemmas.Links2.QuantumTrace.GoodPosition
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.FanValue

/-!
# The trace of tangles in good position

Over a triangle the quantum trace of a tangle in good position is the product of the traces of arcs
around the corners, from the lowest arc to the highest.  The proofs work with a function on all
stated tangles: an isotopy invariant with these values on the arcs, which sends the empty tangle to
one and reverses products.

## Main results

* `Published2.Links.QuantumTrace.isCornerAssignment_iff`: such a function is a homomorphism on the
  opposite monoid of the isotopy classes of official tangles, with the official corner values.
* `Published2.Links.QuantumTrace.isCornerAssignment_iff_of_isIdealTriangle`: over a triangle these
  are the homomorphisms that give every tangle in good position its official trace.
-/

noncomputable section

open Canon Canon.Skein MulOpposite
open Published2.Links.StatedTangle Published2.Links.IdealTriangulation
open scoped Manifold

namespace Published2.Links.QuantumTrace

variable {S : Canon.MarkedSurface} {T : Canon.IdealTriangulation S} {K : Type*} [Field K] {w : Kˣ}
  {v : Canon.Skein.StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra w}

/-- **The multiplicative functions with the corner values agree** on every marked surface with an
ideal triangulation: a function `v` on the framed curves of the proofs is one exactly when a
homomorphism on the opposite monoid of the official tangles has the corner values and takes the same
values on the tangles that represent each other. -/
theorem isCornerAssignment_iff : T.IsCornerAssignment w v ↔
    ∃ f : (Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) ℤˣ)ᵐᵒᵖ →*
        Skein.ChekhovFock K w (toOfficial T).side,
      (∀ α L, Represents α L → f (op (Quot.mk _ L)) = torusEquiv T w (v α)) ∧
        ∀ φ, Published2.QuantumTrace.HasCornerValues w (toOfficial T) φ
          fun L => f (op (Quot.mk _ L)) := by
  have o := S.puncturedOrientation
  constructor
  · intro h
    let V : TangleClass S.punctured → T.gluing.ChekhovFockAlgebra w :=
      Quotient.lift v fun _ _ => h.eq_of_isIsotopic
    have hV (x y) : V (x * y) = V y * V x := by
      obtain ⟨α⟩ := x
      obtain ⟨β⟩ := y
      exact h.map_stack β α
    let f : (Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) ℤˣ)ᵐᵒᵖ →*
        Skein.ChekhovFock K w (toOfficial T).side :=
      { toFun c := torusEquiv T w (V ((classMulEquiv o).symm c.unop))
        map_one' := by
          rw [unop_one, map_one, ← map_one (torusEquiv T w)]
          exact congrArg _ h.map_empty
        map_mul' a b := by rw [unop_mul, map_mul, hV, map_mul] }
    have ht (α L) (hα : Represents α L) : f (op (Quot.mk _ L)) = torusEquiv T w (v α) := by
      change torusEquiv T w (V ((classMulEquiv o).symm (Quot.mk _ L))) = _
      rw [← (classMulEquiv_mk_eq_iff o).2 hα, MulEquiv.symm_apply_apply]
      rfl
    exact ⟨f, ht, (hasCornerValues_iff ht).1 h.cornerValues⟩
  · rintro ⟨f, ht, h⟩
    have hrep (α : Canon.Skein.StatedTangle S.punctured) : ∃ L, Represents α L :=
      (exists_isBandsOf o α).imp fun _ h => h.represents
    refine ⟨fun {α β} i => ?_, ?_, fun α β => ?_, (hasCornerValues_iff ht).2 h⟩
    · obtain ⟨L, hL⟩ := hrep α
      refine (torusEquiv T w).injective ?_
      rw [← ht α L hL, ← ht β L (hL.of_isotopic (i.symm _ _) (.refl _))]
    · refine (torusEquiv T w).injective ?_
      rw [← ht _ _ ((isEmptyTangle_iff_represents_empty _).1 ⟨rfl, rfl⟩), map_one]
      exact map_one f
    · obtain ⟨L, hL⟩ := hrep α
      obtain ⟨M, hM⟩ := hrep β
      refine (torusEquiv T w).injective ?_
      rw [map_mul, ← ht _ _ hL, ← ht _ _ hM, ← ht _ _ (represents_stack hM hL), ← map_mul]
      rfl

/-- **The traces of tangles in good position agree**: over a triangle the functions of the proofs
are those that give every tangle in good position its official trace. -/
theorem isCornerAssignment_iff_of_isIdealTriangle
    {o : Manifold.Orientation (𝓡∂ 2) S.punctured} (hT : Surface.IsIdealTriangle o (toOfficial T)) :
    T.IsCornerAssignment w v ↔
      ∃ f : (Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) ℤˣ)ᵐᵒᵖ →*
          Skein.ChekhovFock K w (toOfficial T).side,
        (∀ α L, Represents α L → f (op (Quot.mk _ L)) = torusEquiv T w (v α)) ∧
          ∀ φ L a, Published2.QuantumTrace.IsCornerTrace w hT φ L a → f (op (Quot.mk _ L)) = a := by
  rw [isCornerAssignment_iff]
  refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun φ =>
    ⟨fun h L a => Published2.QuantumTraceExamples.apply_eq_of_isCornerTrace h,
      fun h L p₁ p₂ ε₁ ε₂ k hL h₁ h₂ => h L _ ?_⟩
  rw [← one_mul (Skein.IsQuantumTrace.cornerValue w (toOfficial T).side φ k ε₁ ε₂)]
  exact .union .empty hL h₁ h₂ (fun _ hx => hx.elim)
    (Prod.ext (Set.empty_union _).symm (funext fun _ => (Set.empty_union _).symm))

end Published2.Links.QuantumTrace
