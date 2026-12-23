/-
Framed strips with one operator at the parameter one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ScaledPaths

/-!
# One sign from one operator

Two framed strips with one family of structures and one operator at the parameter one have one
sign: the path that scales the first reaches the operator of the second.

## Main results

* `FloerTheory.RectangleSigns.rectangleFramedSign_eq_of_map_eq`: **one sign**.
-/

open Set SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h}

/-- **One sign** for framed strips with one operator at the parameter one. -/
theorem rectangleFramedSign_eq_of_map_eq {φ : Fin 4 → Fin d → ℝ}
    {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
    (hK' : IsFramedStrip ({0, h} : Finset ℝ) K B' (φ 3) (φ 0) (cornerEnds h φ))
    (hφ : IsGenericEnds φ) (hs : IsRectangleModelSign hh φ sgn)
    (he : rectangleFramedMap hh K B 1 = rectangleFramedMap hh K B' 1) {f : RectangleBorder d hh}
    (hf : IsRectangleFraming f (rectangleFramedMap hh K B 1)) :
    rectangleFramedSign hh sgn K B' f = rectangleFramedSign hh sgn K B f := by
  obtain ⟨g, σ, hg, hσ, e⟩ := exists_rectangleFramedSign_eq hφ hK sgn f
  rw [e]
  refine rectangleFramedSign_eq_of_path hK' (fun τ hτ => isFramedStrip_scaled hK (isSpaced_pair hh) hτ)
    hφ hs he (continuousOn_rectangleFramedMap hK hh) ?_ (he ▸ hf) hσ
  rw [← rectangleFramedMap_zero hK]
  exact hg

end FloerTheory.RectangleSigns

end
