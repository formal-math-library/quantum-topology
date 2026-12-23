/-
Theta functions with principal coefficients in the two parts of the library.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Finite
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TwoExchangeable.Diagram

/-!
# Theta functions with principal coefficients

The proofs on Donaldson–Thomas transformations list the coefficients of a theta function of a seed
with principal coefficients by their degrees, as `GarsideBaxter.DonaldsonThomas.thetaCoeff`.  The
official theta function of a scattering diagram is `Cluster.ScatteringDiagram.theta`, which lists
them by exponents.  The two agree for every cluster diagram of the seed and every end point in the
positive chamber on no rational hyperplane.

## Main statements

* `Published2.Links.ClusterTheta.theta_add_wallExponent`: the coefficients agree.
* `Published2.Links.ClusterTheta.theta_eq_finsum`: the whole theta function.
-/

noncomputable section

open Cluster Matrix GarsideBaxter.DonaldsonThomas

namespace Published2.Links.ClusterTheta

/-- Without multipliers a rescaled diagram is the diagram. -/
theorem rescale_one {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
    (𝔇 : ScatteringDiagram B ℚ) : 𝔇.rescale (fun _ => 1) = 𝔇 := by
  have hw : (𝔇.rescale fun _ => 1).walls = 𝔇.walls := by
    change Wall.rescale (fun _ => 1) '' 𝔇.walls = _
    simp [GarsideBaxter.TwoExchangeable.rescale_const_one]
  revert hw
  generalize 𝔇.rescale (fun _ => 1) = 𝔈
  cases 𝔈
  cases 𝔇
  rintro rfl
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}

/-- The exponents of different degrees differ. -/
theorem injective_wallExponent : Function.Injective (wallExponent (prinMatrix η ex)) :=
  fun _ _ h => Finsupp.ext fun j => Nat.cast_injective (R := ℤ)
    (congrFun (principalCoefficientMatrix_mulVec_injective _ _ h) j)

/-- Only the rows of exchangeable indices enter the matrix with principal coefficients, so the
others can be chosen to make it skew-symmetric. -/
theorem exists_skew_of_isClusterDiagram {𝔇 : ScatteringDiagram (prinMatrix η ex) ℚ}
    (h : 𝔇.IsClusterDiagram fun _ => 1) :
    ∃ η' : Matrix J J ℤ, (∀ i ∈ ex, ∀ j, η' i j = -η' j i) ∧
      prinMatrix η' ex = prinMatrix η ex := by
  refine ⟨of fun i j => if i ∈ ex then η i j else -η j i, fun i hi j => ?_, ?_⟩
  · by_cases hj : j ∈ ex
    · simp only [of_apply, if_pos hi, if_pos hj]
      exact h.skew (exIndex ⟨j, hj⟩) (exIndex ⟨i, hi⟩)
    · simp [hi, hj]
  · unfold prinMatrix
    congr 1
    ext i j
    simp

/-- The coefficients of the proofs depend on the matrix with principal coefficients alone. -/
theorem thetaCoeff_eq_of_prinMatrix_eq {η' : Matrix J J ℤ}
    (h : prinMatrix η' ex = prinMatrix η ex) : thetaCoeff η' ex = thetaCoeff η ex := by
  unfold thetaCoeff
  rw [h]

variable {𝔇 : ScatteringDiagram (prinMatrix η ex) ℚ}

/-- A theta function at an exponent that no degree gives is zero. -/
theorem theta_eq_zero (Q : J ⊕ J → ℝ) {m a : J ⊕ J → ℤ}
    (ha : ∀ ν : exIndices ex →₀ ℕ, m + wallExponent (prinMatrix η ex) ν ≠ a) :
    𝔇.theta Q m a = 0 := by
  by_cases hm : m = 0
  · subst hm
    have := ha 0
    rw [wallExponent_zero, add_zero] at this
    rw [ScatteringDiagram.theta, if_pos rfl, if_neg this.symm]
  · exact ScatteringDiagram.quantumTheta_eq_zero hm fun ν => (ha ν).symm

/-- **The coefficients of the theta functions agree**: that of degree `ν` of the proofs is the
official coefficient of `z ^ (m + p*(ν))`, for every cluster diagram of the seed with principal
coefficients and every end point in the positive chamber on no rational hyperplane. -/
theorem theta_add_wallExponent (h : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ}
    (hQ : IsGenericOn 0 Q) (hpos : ∀ i ∈ exIndices ex, 0 < Q i) (m : J ⊕ J → ℤ)
    (ν : exIndices ex →₀ ℕ) :
    𝔇.theta Q m (m + wallExponent (prinMatrix η ex) ν) = thetaCoeff η ex m ν := by
  obtain ⟨η', hη', heq⟩ := exists_skew_of_isClusterDiagram h
  rw [← thetaCoeff_eq_of_prinMatrix_eq heq]
  by_cases hm : m = 0
  · subst hm
    rw [thetaCoeff_of_nonneg hη' (fun _ _ => le_rfl), ScatteringDiagram.theta, if_pos rfl, zero_add]
    refine if_congr ?_ rfl rfl
    rw [← wallExponent_zero (B := prinMatrix η ex), injective_wallExponent.eq_iff]
  · rw [← lineSum_eq_thetaCoeff hη' (fun i j => ?_) h hQ hpos (fun _ _ => rfl), rescale_one]
    · exact ScatteringDiagram.quantumTheta_eq_lineSum injective_wallExponent hQ hm ν
    · rw [← heq, prinMatrix_inl]

/-- The official theta function is the sum of the terms that the proofs list by degrees. -/
theorem theta_eq_finsum (h : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ}
    (hQ : IsGenericOn 0 Q) (hpos : ∀ i ∈ exIndices ex, 0 < Q i) (m a : J ⊕ J → ℤ) :
    𝔇.theta Q m a = ∑ᶠ ν : exIndices ex →₀ ℕ,
      if m + wallExponent (prinMatrix η ex) ν = a then thetaCoeff η ex m ν else 0 := by
  by_cases ha : ∃ ν : exIndices ex →₀ ℕ, m + wallExponent (prinMatrix η ex) ν = a
  · obtain ⟨ν, rfl⟩ := ha
    rw [finsum_eq_single _ ν fun μ hμ => if_neg fun e =>
      hμ (injective_wallExponent (add_left_cancel e)), if_pos rfl,
      theta_add_wallExponent h hQ hpos]
  · push Not at ha
    rw [theta_eq_zero Q ha]
    exact (finsum_eq_zero_of_forall_eq_zero fun ν => if_neg (ha ν)).symm

end Published2.Links.ClusterTheta

end
