/-
Two solid tori glued together, and small Seifert manifolds with an integral slope.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Drop
import Canon.Lemmas.FurtherProofs.GraphManifold.KnotExterior
import Canon.Lemmas.FurtherProofs.GraphManifold.Longitude
import Canon.Lemmas.FurtherProofs.GraphManifold.Moves
import Canon.Lemmas.FurtherProofs.GraphManifold.NoLSpace
import Canon.Lemmas.FurtherProofs.GraphManifold.SlopeMoves
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# Lens spaces among closed trees

Two solid tori glued along their boundaries make a surgery on the unknot.  This is a lens space,
hence an L-space, unless the meridians of the two solid tori agree; then the first homology is
infinite.  A small Seifert manifold with an integral slope is made of two solid tori.

## Main results

* `GraphManifold.noLSpace_solid_iff`: two solid tori.
* `GraphManifold.not_noSmallLSpace_of_den_eq_one`: small Seifert manifolds with an integral slope.
-/

open HeegaardFloer Manifold3
open scoped OnePoint

namespace FurtherProofs.GraphManifold

/-- Two solid tori whose meridians do not agree make a lens space. -/
theorem exists_realises_lensSpace {A : Gluing} (hA : A.1 1 0 ≠ 0) :
    ∃ (p : ℕ) (q : ℤ), 0 < p ∧ IsCoprime (p : ℤ) q ∧
      (⟨.solid, A, .solid⟩ : ClosedCode).Realises (LensSpace p q) := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = -1 := by rw [← Matrix.det_fin_two, A.2]
  have hs : ((A.1 1 0).natAbs : ℤ) = A.1 1 0 ∧ (A.1 1 0).sign = 1 ∨
      ((A.1 1 0).natAbs : ℤ) = -A.1 1 0 ∧ (A.1 1 0).sign = -1 := by
    rcases lt_or_gt_of_ne hA with h | h
    · exact .inr ⟨by omega, Int.sign_eq_neg_one_of_neg h⟩
    · exact .inl ⟨by omega, Int.sign_eq_one_of_pos h⟩
  have hco : IsCoprime ((A.1 1 0).natAbs : ℤ) ((A.1 1 0).sign * A.1 0 0) := by
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · exact ⟨A.1 0 1, -A.1 1 1, by linarith⟩
    · exact ⟨-A.1 0 1, A.1 1 1, by linarith⟩
  refine ⟨_, _, Int.natAbs_pos.2 hA, hco, ?_⟩
  have hd := ((Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_iff _ (Int.natAbs_pos.2 hA) _ hco).2
    ⟨Homeomorph.refl _⟩).of_neg (p' := fun _ => A.1 1 0) (q' := fun _ => A.1 0 0) fun _ => by
      rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp
  refine (isKnotExterior_solid (K := Knot.SphereTube.greatCircle) ?_).realises
    ((Knot.SphereTube.isZeroFramed_iff_sphereLinkingNumber_eq_zero _).2
      (Knot.SphereTube.sphereLinkingNumber_corePair_tube 0))
    (Knot.SphereTube.preservesOrientation_tube 0) hd ?_
  · exact Knot.SphereTube.greatCircle_eq_unknot_toSphere ▸ .refl _
  · ext i
    fin_cases i <;> simp

/-- **Two solid tori** make an L-space unless their meridians agree. -/
theorem noLSpace_solid_iff (A : Gluing) :
    (⟨.solid, A, .solid⟩ : ClosedCode).NoLSpace ↔ A.1 1 0 = 0 := by
  refine ⟨fun h => ?_, fun h Y _ _ hY hL => ?_⟩
  · by_contra hA
    obtain ⟨p, q, hp, hq, hY⟩ := exists_realises_lensSpace hA
    have : NeZero p := ⟨hp.ne'⟩
    have := LensTorus.t2Space_lensSpace (p := p) (q := q)
    exact h _ hY (Knot.isLSpace_lensSpace_of_homeomorph hp hq (Homeomorph.refl _))
  · refine hL.1.ne' (firstHomologyOrder_eq_zero_of_longitude (c := .solid) ?_ hY)
    have h11 : A.1 1 1 ≠ 0 := fun h' => by
      have := A.2
      rw [Matrix.det_fin_two, h, h'] at this
      simp at this
    rw [Code.longitude, OnePoint.smul_some_eq_ite]
    simp [Gluing.toGL, h, h11]

/-- The meridian of a solid torus with a slope is not a fibre. -/
theorem Gluing.HasSlope.ne_zero {B : Gluing} {r : ℚ} (h : B.HasSlope r) : B.1 0 0 ≠ 0 := by
  intro h0
  have h1 : B.1 1 0 = 0 := by
    rw [Gluing.HasSlope, h0] at h
    exact_mod_cast show (B.1 1 0 : ℚ) = 0 by simpa [eq_comm] using h
  have := B.2
  rw [Matrix.det_fin_two, h0, h1] at this
  simp at this

/-- If one of the slopes is an integer, the small Seifert manifold is a lens space. -/
theorem not_noSmallLSpace_of_den_eq_one {t : Fin 3 → ℚ} (h : ∑ j, t j ≠ 0) (h0 : (t 0).den = 1) :
    ¬ NoSmallLSpace t := by
  intro hN
  obtain ⟨C, hC⟩ := Gluing.exists_hasSlope (t 0)
  obtain ⟨A, hA⟩ := Gluing.exists_hasSlope (t 1)
  obtain ⟨B, hB⟩ := Gluing.exists_hasSlope (t 2)
  obtain ⟨Y, _, hY⟩ := ClosedCode.exists_realises ⟨.node A .solid B .solid, C, .solid⟩
  have := hY.t2Space_and_compactSpace.1
  refine hN Y ⟨C, A, B, hC, hA, hB, hY⟩ ?_
  have hk : C.1 0 0 * (t 0).num = -C.1 1 0 := by
    rw [Gluing.HasSlope, ← Rat.coe_int_num_of_den_eq_one h0] at hC
    exact_mod_cast hC
  have hC1 : |C.1 0 0| = 1 := by
    have := C.2
    rw [Matrix.det_fin_two] at this
    exact Int.isUnit_iff_abs_eq.1 (.of_mul_eq_one (-C.1 1 1 - C.1 0 1 * (t 0).num) (by
      linear_combination -this - C.1 0 1 * hk))
  let D : Gluing := ⟨B.symm.1 * (!![-1, 0; C.1 1 0 * C.1 0 0, 1] * A.1), by
    rw [Matrix.det_mul, Matrix.det_mul, A.2, B.symm.2]
    simp⟩
  have hD : (⟨.solid, D, .solid⟩ : ClosedCode).Realises Y := hY.rotate.drop hC1 (by
    rw [← Matrix.mul_assoc, Gluing.symm, Matrix.mul_neg, Matrix.mul_adjugate, B.2]
    simp)
  have hD0 : D.1 1 0 ≠ 0 := by
    have hC2 : C.1 0 0 * C.1 0 0 = 1 := by rw [← abs_mul_abs_self, hC1, one_mul]
    have hD1 : D.1 1 0 = -(B.1 1 0 * A.1 0 0 + B.1 0 0 * A.1 1 0 +
        C.1 1 0 * C.1 0 0 * A.1 0 0 * B.1 0 0) := by
      simp [D, Gluing.symm, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct]
      ring
    intro h1
    rw [h1, zero_eq_neg] at hD1
    have h2 : (B.1 1 0 * A.1 0 0 + B.1 0 0 * A.1 1 0 + C.1 1 0 * C.1 0 0 * A.1 0 0 * B.1 0 0 : ℚ) =
        0 := by exact_mod_cast hD1
    have h3 : (C.1 0 0 * C.1 0 0 : ℚ) = 1 := by exact_mod_cast hC2
    have h4 : (A.1 0 0 * B.1 0 0 : ℚ) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hA.ne_zero) (Int.cast_ne_zero.2 hB.ne_zero)
    refine h ((mul_eq_zero.1 ?_).resolve_left h4)
    rw [Gluing.HasSlope] at hA hB hC
    rw [Fin.sum_univ_three]
    linear_combination -h2 + B.1 0 0 * hA + A.1 0 0 * hB + A.1 0 0 * B.1 0 0 * C.1 0 0 * hC -
      A.1 0 0 * B.1 0 0 * t 0 * h3
  obtain ⟨p, q, hp, hq, hL⟩ := exists_realises_lensSpace hD0
  obtain ⟨e⟩ := hL.nonempty_homeomorph hD
  exact Knot.isLSpace_lensSpace_of_homeomorph hp hq e

end FurtherProofs.GraphManifold
