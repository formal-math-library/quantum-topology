/-
Odd tori in the necks of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.StretchedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineColumn

/-!
# Odd tori in necks

If the slices of the neck of a half contain a column of tori, then the half contains the product of
an odd torus and the plane, and this is in front of the neck if the neck starts later.

## Main results

* `FurtherProofs.PropertyP.TorusColumn.exists_isPart_later`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [MulAction (Fin 2 → ℤˣ) N] [Nonempty N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- **Odd tori in front of the neck**, if the neck starts later. -/
theorem TorusColumn.exists_isPart_later (C : TorusColumn J N (Fin 2 → ℤˣ))
    (M : TwistedHalf f A fun _ => unitI) :
    ∃ (n : Fin 2 → ℤ) (φ : (torusHalf (.whole 1) n).toPiece → (M.later 1).toPiece),
      Piece.IsPart φ ∧ Piece.CarriesField φ (fun _ => unitI) (M.later 1).complexField ∧
      ∀ x, (M.later 1).neckTime (φ x) = -1 := by
  have h0 (t : ℝ) : deriv (fun t => Real.exp (t - 1)) t = Real.exp (t - 1) := by simp
  have h1 : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ
      fun p : ℝ × N => M.neck (Real.exp (p.1 - 1), p.2) :=
    (M.isProductEnd.isProductPart.isCylinderMap.comp_time isOpen_Ioi
      (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))
      (fun t => (h0 t).trans_ne (Real.exp_pos _).ne')
      (Real.exp_injective.comp sub_left_injective)).mono fun t _ => Real.exp_pos _
  obtain ⟨n, φ, hφ, hφc, hφn, -⟩ := C.exists_isPart_torusHalf (Y := M.toPiece) (v := M.complexField)
    ⟨M.contMDiff_complexField, M.complexField_mul_self, M.complexField_smul⟩
    (fun p => h1.isLocalDiffeomorphAt isOpen_univ p (mem_univ _))
    (fun p q h => h1.injOn (mem_univ _) (mem_univ _) h)
    (fun a t y => (h1.smul a t y trivial).symm) (c := fun _ => unitI)
    (fun p => M.complexField_neck _ _ (Real.exp_pos _)) (i := 1) one_ne_zero (fun _ _ => rfl)
    one_pos
  refine ⟨n, φ, hφ, hφc, fun x => lateTime_of_nonpos ?_⟩
  obtain ⟨t, y, ht, -, hx⟩ := hφn x
  rw [hx, M.isProductEnd.height _ (Real.exp_pos _), NNReal.coe_one, sub_nonpos, Real.exp_le_one_iff,
    sub_nonpos]
  exact (le_abs_self t).trans ht

end FurtherProofs.PropertyP
