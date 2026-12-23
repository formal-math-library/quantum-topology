/-
The parts in the middle of doubles of products of pants and surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineColumn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MiddlePart
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Reflection
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.SheetColumn

/-!
# The middle of the double

The double of the product of pants and a surface has a tube between the two copies of each end.  One
odd torus is removed from the tube, and one of the two ends of the rest is reflected.  So both ends
have the frame of the copies.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledLine c R τ k φ L j ψ`: the half `L` is the product
  of the line with a three-manifold, without an odd torus.
* `FurtherProofs.PropertyP.circleNormal α l n`: the complex structure on the slices.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsLine.exists_isHoledLine`: an odd torus is removed.
* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_middlePart`: the parts in the middle.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

namespace TwistedHalf

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [Nonempty N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- The half `L` is the product `R` of the line with `N`, without an odd torus near time zero. -/
structure IsHoledLine (c : N → ℍ[ℝ]) (R : TwistedHalf (fun i y => -sheetsFrame id f i y)
    (fun y => -lineEndTurn A y) fun y => c (Sheets.proj y)) (τ : R.toPiece → ℝ)
    (k : OpenPartialHomeomorph (ℝ × N) R.toPiece) {m : Fin 2 → ℤ}
    (φ : (torusHalf (.whole 1) m).toPiece → R.toPiece)
    (L : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
      fun y => c (Sheets.proj y)) (j : L.toPiece → R.toPiece)
    (ψ : (torusHalf .punctured m).toPiece → L.toPiece) : Prop where
  isLine : R.IsLine c τ k
  isPart : Piece.IsPart φ
  carriesField : Piece.CarriesField φ (fun _ => unitI) R.complexField
  abs_time_le (x : (torusHalf (.whole 1) m).toPiece) : |τ (φ x)| ≤ 1
  isHoled : IsHoled (R.later 0) (torusFill .punctured m) φ L j ψ

variable {c : N → ℍ[ℝ]} {R : TwistedHalf (fun i y => -sheetsFrame id f i y)
  (fun y => -lineEndTurn A y) fun y => c (Sheets.proj y)} {τ : R.toPiece → ℝ}
  {k : OpenPartialHomeomorph (ℝ × N) R.toPiece}

/-- **An odd torus is removed from the product** of the line with a three-manifold.  The torus is
that of a column, and the complex structure does not depend on one of the coordinates of the torus.
-/
theorem IsLine.exists_isHoledLine (h : R.IsLine c τ k)
    (C : TorusColumn J N (Fin 2 → ℤˣ)) {i : Fin 3} (hi : i ≠ 0)
    (hc : ∀ x r, c (C.coord (x + Pi.single i r)) = c (C.coord x)) :
    ∃ (m : Fin 2 → ℤ) (φ : (torusHalf (.whole 1) m).toPiece → R.toPiece) (L : _) (j : _) (ψ : _),
      IsHoledLine c R τ k φ L j ψ := by
  obtain ⟨m, φ, hφ, hφc, h1⟩ := h.exists_isPart_torusHalf C hi hc one_pos
  have h2 (x) : |τ (φ x)| ≤ 1 := by
    obtain ⟨t, y, ht, -, hx⟩ := h1 x
    rwa [hx, h.isProductPart.height (t, C.coord y) (mem_univ _)]
  obtain ⟨L, j, ψ, hL⟩ := exists_isHoled (R := R.later 0) h.card_eq .punctured hφ hφc fun x => by
    refine lateTime_of_nonpos ?_
    rw [NNReal.coe_zero, sub_zero, h.neckTime_eq]
    exact not_lt.1 fun h3 => by linarith [lineEndTime_pos_iff.1 h3, h2 x]
  exact ⟨m, φ, L, j, ψ, h, hφ, hφc, h2, hL⟩

namespace IsHoledLine

variable {m : Fin 2 → ℤ} {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece}
  {L : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
    fun y => c (Sheets.proj y)} {j : L.toPiece → R.toPiece}
  {ψ : (torusHalf .punctured m).toPiece → L.toPiece}

/-- The half has one torus end. -/
theorem card_eq (h : IsHoledLine c R τ k φ L j ψ) : L.card = 1 := h.isHoled.card_eq

/-- The half is connected. -/
theorem preconnectedSpace [PreconnectedSpace N] (h : IsHoledLine c R τ k φ L j ψ) :
    PreconnectedSpace L.toPiece := by
  have := h.isLine.preconnectedSpace
  have : PreconnectedSpace (R.later 0).toPiece := this
  have := preconnectedSpace_torusHalf .punctured m
  exact h.isHoled.preconnectedSpace h.isPart

end IsHoledLine

end TwistedHalf

/-! ### The slices of the ends -/

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}
  {up low : ℂ → R}

variable (α) in
/-- The complex structure on the slices of the end `l`. -/
def circleNormal (l : Fin 3) (n : Fin 3 → R → ℝ) (y : (circleProductRoots α l).Cover) : ℍ[ℝ] :=
  normalField n ((circleProductRoots α l).proj y).2

/-- The slices contain a column of tori, and the complex structure does not depend on the circle. -/
theorem IsFramedDoubleTorus.exists_torusColumn (h : IsFramedDoubleTorus up low α n u) (l : Fin 3) :
    ∃ C : TorusColumn (𝓡 3) (circleProductRoots α l).Cover (Fin 2 → ℤˣ),
      ∀ x r, circleNormal α l n (C.coord (x + Pi.single 1 r)) = circleNormal α l n (C.coord x) := by
  obtain ⟨d, d', p, q, hN, -, -, hq⟩ := h.exists_isFramedNeck l
  obtain ⟨C, -, -, hC⟩ := hN.isSheet_low.exists_torusColumn hN.anticommute
  refine ⟨C, fun x r => ?_⟩
  have h1 (x) : ((circleProductRoots α l).proj (C.coord x)).2 =
      ((circleProductRoots α l).proj (q (0, (columnCoord x).2))).2 := by
    rw [hC]
    exact hq _ (quiet_subset (.inl (columnCoord_mem x))).1 (columnCoord x).1
  have h2 : (columnCoord (x + Pi.single 1 r)).2 = (columnCoord x).2 := by simp [columnCoord]
  rw [circleNormal, circleNormal, h1, h1, h2]

variable [T2Space R] [CompactSpace R] [Nonempty R]

/-- **The middle part of the double** between the slices of the ends `l`: the product of the line
with the slices, without an odd torus, and with a reflection on one of the ends.  Both ends have the
frame of the slices, multiplied with the sign `s`. -/
theorem IsFramedDoubleTorus.exists_middlePart (h : IsFramedDoubleTorus up low α n u) (l : Fin 3) :
    ∃ (W : TwistedHalf (fun i y => -sheetsFrame id ((circleProductRoots α l).liftFrame
        (circleProductFrame n u)) i y) (fun y => -lineEndTurn (circleRotation α l n) y)
        fun y => circleNormal α l n (Sheets.proj y)) (τ : W.toPiece → ℝ)
      (k : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) W.toPiece) (m : Fin 2 → ℤ)
      (φ : (torusHalf (.whole 1) m).toPiece → W.toPiece) (L : _) (j : _) (ψ : _),
      TwistedHalf.IsHoledLine (circleNormal α l n) W τ k φ L j ψ ∧
      ∀ (s : ℤˣ) (b : ℝ≥0), 0 < b → ∃ (M : TwistedHalf (sheetsFrame (fun _ => s)
          ((circleProductRoots α l).liftFrame (circleProductFrame n u)))
          (fun y => ((s : ℤ) : ℝ) • circleRotation α l n (Sheets.proj y))
          fun y : Sheets ℤˣ (circleProductRoots α l).Cover => circleNormal α l n (Sheets.proj y))
        (ι : M.toPiece → L.toPiece),
        L.IsTurned M (copyDiffeomorph (coverReflection α l) s) b ι := by
  have hn := h.isStableFrame
  have hp : ContMDiff (𝓡 3) (𝓡 3) ∞ (circleProductRoots α l).proj := RootData.contMDiff_proj
  have hA (i k : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => circleRotation α l n y i k :=
    (contMDiff_endRotation hn i k).comp
      ((EndSlices.isLocalDiffeomorph_copy l).contMDiff.comp hp)
  have hA' (y) : circleRotation α l n y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    endRotation_mem hn _
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (circleNormal α l n) :=
    hn.contMDiff_normalField.comp (contMDiff_snd.comp ((CircleProduct.toProd R).contMDiff.comp hp))
  obtain ⟨W, τ, k, hW⟩ := TwistedHalf.exists_isLine (J := 𝓡 3) (by simp)
    (RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_circleProductFrame hn))
    ((circleProductRoots α l).isTwist _) hA hA' (fun _ _ => rfl) hc
    (fun y => hn.normalField_mul_self _) fun _ _ => rfl
  obtain ⟨C, hC⟩ := h.exists_torusColumn l
  obtain ⟨m, φ, L, j, ψ, hL⟩ := hW.exists_isHoledLine C one_ne_zero hC
  obtain ⟨d, d', p, q, hN, -⟩ := h.exists_isFramedNeck l
  have := hN.preconnectedSpace
  have := hL.preconnectedSpace
  exact ⟨W, τ, k, m, φ, L, j, ψ, hL, fun s b hb => TwistedHalf.exists_isTurned_copy
    (zero_lt_one.trans_eq hL.card_eq.symm) (isNeckTurn_coverReflection α l hn) hA hA' s hb⟩

end FurtherProofs.PropertyP
