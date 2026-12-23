/-
Closed braids as combinations of closed idempotents, over rings with an admissible parameter.
-/
import Canon.Lemmas.Hecke.Seminormal.RevTrace
import Canon.Lemmas.Homfly.TorusPlethysm.Basis
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.SkeinStructure.Meridian.FullTwistIdempotent

/-!
# Closed braids and closed idempotents

Let `s ^ 2` be admissible in a commutative ring.  A closed idempotent of Aiston and Morton is the
closure of each diagonal matrix unit of its shape, so the closure of a braid is the combination of
the closed idempotents with the diagonal entries of its seminormal matrix as coefficients.

## Main results

* `Homfly.Annulus.IsIdempotentClosure.eq_closure_matUnit`: closed idempotents and matrix units.
* `Homfly.Annulus.braidClosure_eq_sum`: the closure of a braid.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

noncomputable section

namespace Homfly.Annulus

variable {R : Type*} [CommRing R] {x v s : Rˣ} (ht : Admissible (s * s))

/-- The closure of the element of Aiston and Morton is a unit multiple of that of a diagonal matrix
unit, and the element squares to the same multiple of itself. -/
theorem exists_closure_aistonMortonAt_eq (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    ∃ (P : Std n) (c : Rˣ), P.shape = μ ∧
      closure x v ((s : R) - ↑s⁻¹) n (braidSkeinClass _ _ n (aistonMortonAt x s μ h)) =
        (c : R) • closure x v _ n (heckeToSkeinHom x s rfl n (matUnit ht P P)) ∧
      braidSkeinClass ((x⁻¹ : Rˣ) : R) ((s : R) - ↑s⁻¹) n (aistonMortonAt x s μ h) *
          braidSkeinClass _ _ n (aistonMortonAt x s μ h) =
        (c : R) • braidSkeinClass _ _ n (aistonMortonAt x s μ h) := by
  cases n with
  | zero =>
    obtain ⟨P, hP, -⟩ := exists_std_readingCell μ h
    have h1 := sum_matUnit_self ht 0
    rw [Fintype.sum_eq_single P fun V _ => absurd (Std.ext fun j => j.elim0) ‹V ≠ P›] at h1
    refine ⟨P, 1, hP, ?_, ?_⟩ <;>
      rw [aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h, Units.val_one, one_smul]
    · rw [h1, map_one (heckeToSkeinHom x s rfl 0)]
    · rw [one_mul]
  | succ m =>
    obtain ⟨P, Q, β, Y, hP, hPQ, hPr, hQr, hβ, hY, he⟩ := exists_youngElt x s rfl μ h
    refine ⟨P, (isUnit_youngScalar ht hPr hQr hPQ hβ hY).unit, hP, ?_, ?_⟩ <;>
      rw [IsUnit.unit_spec, aistonMortonAt, ← he]
    · let φ := ((closure x v ((s : R) - ↑s⁻¹) (m + 1)).comp
        (heckeToSkeinHom x s rfl (m + 1)).toLinearMap).comp
          (rev (((s * s : Rˣ) : R) - 1) ((s * s : Rˣ) : R))
      refine (map_youngElt ht hPr hQr hPQ β Y φ fun a b => ?_).trans (congrArg _ ?_)
      · simp only [φ, LinearMap.comp_apply, rev_mul, AlgHom.toLinearMap_apply, map_mul]
        exact closure_mul_comm _ _ _ _ _
      · simp only [φ, LinearMap.comp_apply, rev_matUnit_self, AlgHom.toLinearMap_apply]
    · rw [← map_mul, ← rev_mul, youngElt_mul_self ht hPr hQr hPQ β Y, map_smul, map_smul]

/-- **The closed idempotent of a diagram** is the closure of each diagonal matrix unit of its
shape. -/
theorem IsIdempotentClosure.eq_closure_matUnit {μ : YoungDiagram}
    {W : ClosedSkein region x v ((s : R) - ((s⁻¹ : Rˣ) : R))} (hW : IsIdempotentClosure x v s μ W)
    {n : ℕ} {U : Std n} (hU : U.shape = μ) :
    W = closure x v _ n (heckeToSkeinHom x s rfl n (matUnit ht U U)) := by
  obtain ⟨α, hα, hW⟩ := hW
  rw [aistonMortonElement, mkAlgHom_eq_skeinClass, ← aistonMortonAt_self] at hα hW
  obtain rfl : μ.cells.card = n := by rw [← hU]; exact U.card_shape
  obtain ⟨P, c, hP, h1, h2⟩ := exists_closure_aistonMortonAt_eq (x := x) (v := v) ht μ rfl
  set e := braidSkeinClass ((x⁻¹ : Rˣ) : R) ((s : R) - ↑s⁻¹) μ.cells.card (aistonMortonAt x s μ rfl)
  have hα' : e * e = (α : R) • e := hα
  have hW' : (α : R) • W = closure x v _ _ e := hW
  have h3 := congrArg (closure x v _ _) (hα'.symm.trans h2)
  rw [map_smul, map_smul, h1, smul_comm] at h3
  rw [h1, ← c.isUnit.smul_left_cancel.1 h3] at hW'
  rw [α.isUnit.smul_left_cancel.1 hW']
  let φ := (closure x v ((s : R) - ↑s⁻¹) μ.cells.card).comp
    (heckeToSkeinHom x s rfl μ.cells.card).toLinearMap
  refine TorusPlethysm.map_matUnit_self_congr ht φ (fun a b => ?_) (hP.trans hU.symm)
  simp only [φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact closure_mul_comm _ _ _ _ _

variable {W : YoungDiagram → ClosedSkein region x v ((s : R) - ((s⁻¹ : Rˣ) : R))}
  (hW : ∀ μ, IsIdempotentClosure x v s μ (W μ))

include hW in
/-- The closure of an element of the Hecke algebra is the combination of the closed idempotents with
the diagonal entries of its seminormal matrix as coefficients. -/
theorem closure_heckeToSkeinHom_eq_sum {n : ℕ}
    (y : HeckeAlgebraB R (((s * s : Rˣ) : R) - 1) ((s * s : Rˣ) : R) n) :
    closure x v _ n (heckeToSkeinHom x s rfl n y) =
      ∑ U : Std n, seminormalRep ht n y U U • W U.shape := by
  classical
  conv_lhs => rw [eq_sum_matUnit ht y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Fintype.sum_eq_single U fun V hV => ?_, ← (hW U.shape).eq_closure_matUnit ht rfl]
  by_cases h : U.shape = V.shape
  · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := V) rfl h
    have e2 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := U) (W := U) h rfl
    rw [if_pos rfl] at e1
    rw [if_neg hV] at e2
    rw [← e1, map_mul (heckeToSkeinHom x s rfl n), closure_mul_comm,
      ← map_mul (heckeToSkeinHom x s rfl n), e2, map_zero, map_zero, smul_zero]
  · rw [matUnit_of_shape_ne ht h, map_zero, map_zero, smul_zero]

include hW in
/-- **The closure of a braid** is the combination of the closed idempotents with the diagonal
entries of its seminormal matrix as coefficients. -/
theorem braidClosure_eq_sum {n : ℕ} (β : Braid.BraidGroup n) :
    braidClosure x v _ β = ∑ U : Std n,
      (((((x⁻¹ * s) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β))⁻¹ : Rˣ) : R) *
        seminormalRep ht n (braidHom _ _ n β) U U) • W U.shape := by
  have h := closure_heckeToSkeinHom_eq_sum ht hW (braidHom _ _ n β)
  rw [SkeinStructure.heckeToSkeinHom_braidHom, map_smul, closure_ofBraid] at h
  simp only [mul_smul]
  rw [← Finset.smul_sum, ← h, smul_smul, Units.inv_mul, one_smul]

end Homfly.Annulus
