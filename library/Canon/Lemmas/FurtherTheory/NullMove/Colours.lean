/-
Surgery on a null Y-clasper keeps the metabelian colourings of knots.
-/
import Canon.Lemmas.StatementNotions.NullType.Colouring
import Canon.Lemmas.StatementNotions.NullType.TwistedNull

/-!
# Null moves and the colourings of knots

A knot of the 3-sphere can be coloured by a group when its own group has a homomorphism to it with
non-commutative image.  Surgery on a null Y-clasper does not change this for a group with a
commutative normal subgroup and a commutative quotient, for example the permutations of three
letters.

## Main results

* `FurtherTheory.NullMove.isColourable_complement_iff`: the statement.
-/

open scoped Manifold ContDiff
open Metric Clasper StatementNotions.NullType

namespace FurtherTheory.NullMove

open scoped EuclideanSpace in
/-- **Surgery on a null Y-clasper keeps metabelian colourability**, and so does surgery on none. -/
theorem isColourable_complement_iff {F : Type*} [Group F] {B : Subgroup F} [B.Normal]
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hF : ∀ a b : F ⧸ B, a * b = b * a)
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Fin 1 → GraphClasper (Manifold.sphereOrientation 3) K.carrier} {I : Finset (Fin 1)}
    (hG : ∀ i ∈ I, (G i).IsYGraph ∧ (G i).IsNullClasper K)
    (h : IsNullSurgeryResult K G I (Manifold.sphereOrientation 3) K') :
    IsColourable F K'.complement ↔ IsColourable F K.complement := by
  rcases Finset.eq_empty_or_nonempty I with rfl | ⟨i, hi⟩
  · obtain ⟨φ, K₁, hφ, h₁⟩ := exists_homeomorph_of_isNullSurgeryResult_empty h
    obtain ⟨ψ, hψ⟩ := h₁.exists_homeomorph_sphere
    exact ((isColourable_complement_iff_of_homeomorph φ hφ).trans
      (isColourable_complement_iff_of_homeomorph ψ fun t => (hψ 0 t).symm)).symm
  · obtain rfl : I = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by
      rwa [Subsingleton.elim j i]
    obtain ⟨C, rfl⟩ : ∃ C, G = fun _ => C := ⟨G i, funext fun j => by rw [Subsingleton.elim j i]⟩
    exact isColourable_complement_iff_of_isNullClasper (hG i hi).1 (hG i hi).2
      (isNullSurgeryResult_empty _) h hB hF

end FurtherTheory.NullMove
