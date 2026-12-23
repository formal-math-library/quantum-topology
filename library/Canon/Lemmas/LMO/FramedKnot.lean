/-
Invariance of the elements `Ω_n` of framed knots.
-/
import Canon.LMO.Invariant
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.FurtherNotions.ModifiedIntegral

/-!
# The elements `Ω_n` of isotopic framed Morse knots

For a framed knot the modified framed Kontsevich integral and the elements `Ω_n` of Le, Murakami
and Ohtsuki depend on the knot only through its final framed Kontsevich integral and its framing.
The invariance of the final integral of Morse knots therefore shows that two isotopic Morse knots
with the same framing have the same modified integral and the same `Ω_n`, for every `n`.

## Main results

* `LMO.linkingMatrix_fin_one`: the linking matrix of a framed knot is its framing.
* `LMO.modifiedIntegral_knot_eq_of_isotopic`, `LMO.omega_knot_eq_of_isotopic`: invariance for
  isotopic framed Morse knots.
-/

open scoped Manifold

noncomputable section

namespace LMO

open Kontsevich

/-- The linking matrix of a framed knot has the framing as its only entry. -/
theorem linkingMatrix_fin_one (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    L.toSphere.toLink.linkingMatrix L.framing = Matrix.of fun _ _ => L.framing 0 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  simp [Knot.Link.linkingMatrix]

/-- Isotopic framed Morse knots with the same framing have the same modified framed Kontsevich
integral `Ž`. -/
theorem modifiedIntegral_knot_eq_of_isotopic
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.toLink.IsMorse) (hL' : L'.toLink.IsMorse) (h : L.toLink.IsotopicB L'.toLink)
    (hf : L'.framing = L.framing) : modifiedIntegral L = modifiedIntegral L' := by
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL', hf,
    finalFramedIntegral_eq_of_isotopic hL hL' h]

/-- Isotopic framed Morse knots with the same framing have the same element `Ω_n`, for every
`n`. -/
theorem omega_knot_eq_of_isotopic (n : ℕ)
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.toLink.IsMorse) (hL' : L'.toLink.IsMorse) (h : L.toLink.IsotopicB L'.toLink)
    (hf : L'.framing = L.framing) : omega n L = omega n L' := by
  unfold omega
  rw [linkingMatrix_fin_one L, linkingMatrix_fin_one L', hf,
    modifiedIntegral_knot_eq_of_isotopic hL hL' h hf]

end LMO

end
