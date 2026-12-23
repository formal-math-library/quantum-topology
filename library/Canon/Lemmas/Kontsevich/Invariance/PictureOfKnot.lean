/-
A Morse knot is presented by a picture.
-/
import Canon.Lemmas.Kontsevich.Invariance.FamilyBasic
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots

/-!
# The picture of a Morse knot

A Morse knot is presented by a picture with the properties `Picture.IsMorseLike`, whose number
of edges is the number of critical points of the height
(`Kontsevich.Invariance.exists_picture_presents`).  The picture is the member at one time of the
family of pictures that presents the constant family of the knot.  The critical parameters with
which it presents the knot can be prescribed
(`Kontsevich.Invariance.exists_picture_presentsBy`).
-/

open scoped Manifold ContDiff
open MeasureTheory ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The constant family of a knot is a smooth family. -/
theorem isSmoothFamily_const (K : Knot3) : IsSmoothFamily fun _ : ℝ => K :=
  ((contMDiff_iff_contDiff.1 (K.contMDiff 0)).comp contDiff_snd :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => K 0 p.2)

/-- A Morse knot is presented, with any given list `s` of the critical parameters of its height
in increasing order over one period, by a picture with the properties of the pictures of Morse
knots. -/
theorem exists_picture_presentsBy {K : Knot3} (hK : K.IsMorse) {c : ℕ} {s : Fin (c + 1) → ℝ}
    (hs : StrictMono s) (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv (K.height 0) x = 0 ↔
      ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi)) :
    ∃ (up : Fin c → Bool) (lo hi : Fin c → ℝ) (pos : Fin c → ℝ → ℂ),
      (Picture.mk c up lo hi pos).IsMorseLike ∧ (Picture.mk c up lo hi pos).PresentsBy K s := by
  obtain ⟨σ, up, ξ, ε, hε, hσ0, hD, hM⟩ :=
    exists_isArcData_of_critical (isSmoothFamily_const K) (u₀ := 0) hK hs hlast hcrit
  have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hσ : (fun j => σ j 0) = s := funext hσ0
  refine ⟨up, fun e => (arcFamily (fun _ => K) σ up ξ).lo e 0,
    fun e => (arcFamily (fun _ => K) σ up ξ).hi e 0,
    fun e => (arcFamily (fun _ => K) σ up ξ).pos e 0, hM.pic isOpen_Ioo h0, ?_⟩
  rw [← hσ]
  exact hD.presentsBy h0

/-- A Morse knot is presented by a picture of a Morse knot whose number of edges is the number
of critical points of the height on the knot. -/
theorem exists_picture_presents {K : Knot3} (hK : K.IsMorse) :
    ∃ M : Picture, M.Presents K ∧ M.IsMorseLike ∧ M.c = numCritical K 0 := by
  obtain ⟨F, ε, hε, hF, hP, hc⟩ :=
    exists_pictureFamily_presentsOn (isSmoothFamily_const K) (u₀ := 0) hK
  have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  exact ⟨F.pic 0, hP 0 h0, hF.pic isOpen_Ioo h0, (hc 0 h0).2.symm⟩

end Invariance

end Kontsevich

end
