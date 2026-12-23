/-
Finite theta functions and their values in the two parts of the library.
-/
import Canon.Cluster.Scattering.MiddleAlgebra
import Canon.Lemmas.Links2.Proofs.Cluster.ThetaCoefficients
import Canon.Bridge.Proofs.Cluster.ThetaBases.Step
import Canon.Lemmas.Cluster.Scattering.StructureConstants
import Canon.Lemmas.Cluster.Scattering.PrincipalWall

/-!
# Finite theta functions with principal coefficients

The proofs on Donaldson–Thomas transformations say by
`GarsideBaxter.DonaldsonThomas.HasFiniteThetas` that all theta functions of a seed have finitely
many non-zero coefficients, and evaluate a theta function at the coordinates of the seed as
`GarsideBaxter.DonaldsonThomas.thetaElement`. Officially the exponents with finite theta functions
form the set `Θ`, `Cluster.ScatteringDiagram.thetaIndexSet`, and the coefficients of a theta
function are `Cluster.ScatteringDiagram.multiplierTheta`.

## Main statements

* `Published2.Links.ClusterTheta.mem_thetaIndexSet_iff`: a theta function is finite exactly when its
  exponent is in `Θ`.
* `Published2.Links.ClusterTheta.hasFiniteThetas_iff`: all theta functions are finite exactly when
  `Θ` is everything.
* `Published2.Links.ClusterTheta.thetaElement_eq_finsum`: the value of a theta function is the sum
  of its official terms.
-/

noncomputable section

open Cluster Matrix GarsideBaxter.DonaldsonThomas

namespace Published2.Links.ClusterTheta

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}
  {𝔇 : ScatteringDiagram (prinMatrix η ex) ℚ}

/-- The coefficients of the proofs are the sums over the broken lines of every cluster diagram of
the seed that end at a point of the positive chamber on no rational hyperplane. -/
theorem lineSum_eq_coeff (h : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ}
    (hQ : IsGenericOn 0 Q) (hpos : ∀ i ∈ exIndices ex, 0 < Q i) (m : J ⊕ J → ℤ) :
    (𝔇.rescale fun _ => 1).lineSum 1 m Q = thetaCoeff η ex m := by
  obtain ⟨η', hη', heq⟩ := exists_skew_of_isClusterDiagram h
  rw [← thetaCoeff_eq_of_prinMatrix_eq heq]
  exact funext fun ν => lineSum_eq_thetaCoeff hη' (fun i j => by rw [← heq, prinMatrix_inl]) h hQ
    hpos (fun _ _ => rfl) ν

omit [Fintype J] [DecidableEq J] in
/-- Two constant families of multipliers `1` are one. -/
theorem sumElim_one : Sum.elim (fun _ : J => (1 : ℕ+)) (fun _ : J => 1) = fun _ => 1 := by
  funext i
  cases i <;> rfl

/-- **The set `Θ`**: an exponent is in the official set `Θ` of a cluster diagram of the seed exactly
when the proofs' theta function of this exponent has finitely many non-zero coefficients. -/
theorem mem_thetaIndexSet_iff (h : 𝔇.IsClusterDiagram (Sum.elim (fun _ => 1) fun _ => 1))
    (m : J ⊕ J → ℤ) :
    m ∈ 𝔇.thetaIndexSet h ↔ (Function.support (thetaCoeff η ex m)).Finite := by
  have h1 : 𝔇.IsClusterDiagram fun _ => 1 := sumElim_one (J := J) ▸ h
  have key : ∀ Q ∈ interior (positiveChamber (exIndices ex)), LinearIndependent ℚ Q →
      (Finite (MultiplierBrokenLine 𝔇 (Sum.elim (fun _ => 1) fun _ => 1) m Q) ↔
        (Function.support (thetaCoeff η ex m)).Finite) := fun Q hQ hli => by
    rw [sumElim_one, h1.finite_iff_finite_support_lineSum injective_wallExponent
      (.of_linearIndependent hli) (isMultiplierExponent_one m),
      lineSum_eq_coeff h1 (.of_linearIndependent hli) fun i hi =>
        pos_of_mem_interior_positiveChamber hQ hli hi]
  constructor
  · rintro ⟨-, hm⟩
    obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber (exIndices ex)
    exact (key Q hQ hli).1 (hm Q hQ hli)
  · exact fun hm => ⟨sumElim_one (J := J) ▸ isMultiplierExponent_one m,
      fun Q hQ hli => (key Q hQ hli).2 hm⟩

/-- **All theta functions are finite** in the sense of the proofs exactly when the official set `Θ`
consists of all exponents, for every cluster diagram of the seed with principal coefficients. -/
theorem hasFiniteThetas_iff (h : 𝔇.IsClusterDiagram (Sum.elim (fun _ => 1) fun _ => 1)) :
    HasFiniteThetas η ex ↔ 𝔇.thetaIndexSet h = Set.univ := by
  simp only [HasFiniteThetas, Set.eq_univ_iff_forall, mem_thetaIndexSet_iff]

/-- **The value of a theta function** at the coordinates `z` of the seed is in the proofs the sum
over all exponents `a` of the official coefficient of `z ^ a` times the monomial `z ^ a`, for every
cluster diagram of the seed and every end point in the positive chamber on no rational
hyperplane. -/
theorem thetaElement_eq_finsum {F : Type*} [Field F] [Algebra ℚ F]
    (h : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ} (hQ : IsGenericOn 0 Q)
    (hpos : ∀ i ∈ exIndices ex, 0 < Q i) (z : J ⊕ J → F) (g : J ⊕ J → ℤ) :
    thetaElement η ex z g = ∑ᶠ a : J ⊕ J → ℤ,
      algebraMap ℚ F (𝔇.multiplierTheta (fun _ => 1) Q g a) * ∏ s, z s ^ a s := by
  have hinj : Function.Injective fun ν => g + wallExponent (prinMatrix η ex) ν :=
    fun _ _ e => injective_wallExponent (add_left_cancel e)
  set f : (J ⊕ J → ℤ) → F := fun a =>
    algebraMap ℚ F (𝔇.multiplierTheta (fun _ => 1) Q g a) * ∏ s, z s ^ a s
  have hsupp : Function.support f ⊆
      Set.range fun ν => g + wallExponent (prinMatrix η ex) ν := fun a ha => by
    obtain ⟨ν, hν⟩ := (h.exists_nat_multiplierTheta h.skew Q (isMultiplierExponent_one g) a).2
      fun h0 => ha (by simp [f, h0])
    exact ⟨ν, hν.symm⟩
  rw [← Set.indicator_eq_self.2 hsupp, ← finsum_mem_def, finsum_mem_range hinj]
  refine finsum_congr fun ν => ?_
  simp only [f]
  rw [multiplierTheta_add_wallExponent h injective_wallExponent hQ (isMultiplierExponent_one g),
    lineSum_eq_coeff h hQ hpos]

end Published2.Links.ClusterTheta

end
