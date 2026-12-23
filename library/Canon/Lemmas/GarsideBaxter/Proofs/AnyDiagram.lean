/-
Theta functions on principal coefficients, on any scattering diagram and at any general point.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Seeds

/-!
# Theta functions on any scattering diagram

The theta function of an exponent is read off one cluster scattering diagram with principal
coefficients at one general point of the positive chamber.  All of them give the same.

## Main results

* `GarsideBaxter.isThetaFunction_iff_of_isClusterDiagram`
-/

open Cluster Cluster.ScatteringDiagram GarsideBaxter.DonaldsonThomas

namespace GarsideBaxter

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {ε : Matrix J J ℤ}
  {𝔇 𝔇' : ScatteringDiagram (prinMatrix ε ex) ℚ} {Q Q' : J ⊕ J → ℝ}

/-- Theta functions do not depend on the scattering diagram, nor on the general point of the
positive chamber. -/
theorem multiplierTheta_eq_of_isClusterDiagram (hε : ∀ i ∈ ex, ∀ j, ε i j = -ε j i)
    (h : 𝔇.IsClusterDiagram fun _ => 1) (h' : 𝔇'.IsClusterDiagram fun _ => 1)
    (hQ : Q ∈ interior (positiveChamber (exIndices ex))) (hli : LinearIndependent ℚ Q)
    (hQ' : Q' ∈ interior (positiveChamber (exIndices ex))) (hli' : LinearIndependent ℚ Q')
    (p a : J ⊕ J → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a = 𝔇'.multiplierTheta (fun _ => 1) Q' p a := by
  have key {𝔇 : ScatteringDiagram (prinMatrix ε ex) ℚ} {Q : J ⊕ J → ℝ}
      (h : 𝔇.IsClusterDiagram fun _ => 1) (hQ : Q ∈ interior (positiveChamber (exIndices ex)))
      (hli : LinearIndependent ℚ Q) (ν : exIndices ex →₀ ℕ) :
      𝔇.multiplierTheta (fun _ => 1) Q p (p + wallExponent (prinMatrix ε ex) ν) =
        thetaCoeff ε ex p ν := by
    rw [multiplierTheta_add_wallExponent h (wallExponent_principal_injective _ _)
      (isGenericOn_zero_of_linearIndependent hli) (isMultiplierExponent_one p)]
    exact lineSum_eq_thetaCoeff hε (fun i j => prinMatrix_inl ε _ _) h
      (isGenericOn_zero_of_linearIndependent hli) (pos_of_mem_interior_positiveChamber hQ hli)
      (fun _ _ => rfl) ν
  by_cases ha : ∃ ν, a = p + wallExponent (prinMatrix ε ex) ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [key h hQ hli, key h' hQ' hli']
  · have h0 {𝔇 : ScatteringDiagram (prinMatrix ε ex) ℚ} {Q : J ⊕ J → ℝ}
        (h : 𝔇.IsClusterDiagram fun _ => 1) : 𝔇.multiplierTheta (fun _ => 1) Q p a = 0 :=
      by_contra fun hne =>
        ha ((h.exists_nat_multiplierTheta h.skew Q (isMultiplierExponent_one p) a).2 hne)
    rw [h0 h, h0 h']

/-- **`GarsideBaxter.IsThetaFunction` on one scattering diagram.**  For a skew-symmetric seed, let
`𝔇` be any cluster scattering diagram with principal coefficients and `Q` a general point of the
positive chamber.  Then `θ` is the theta function of `p` if and only if it is the sum over the
broken lines for `p` with end point `Q`. -/
theorem isThetaFunction_iff_of_isClusterDiagram (hε : ∀ i ∈ ex, ∀ j, ε i j = -ε j i)
    (h : 𝔇.IsClusterDiagram fun _ => 1) (hQ : Q ∈ interior (positiveChamber (exIndices ex)))
    (hli : LinearIndependent ℚ Q) {p : J ⊕ J → ℤ} {θ : (J ⊕ J → ℤ) →₀ ℚ} :
    IsThetaFunction ε ex p θ ↔ ∀ a, 𝔇.multiplierTheta (fun _ => 1) Q p a = θ a :=
  ⟨fun hθ => hθ.2.2 𝔇 h Q hQ hli, fun hθ => ⟨hε, ⟨𝔇, h⟩, fun _ h' _ hQ' hli' a =>
    (multiplierTheta_eq_of_isClusterDiagram hε h' h hQ' hli' hQ hli p a).trans (hθ a)⟩⟩

end GarsideBaxter
