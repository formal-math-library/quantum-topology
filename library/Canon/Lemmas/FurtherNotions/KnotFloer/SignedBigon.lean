/-
The signed count of the bigon in the plane.
-/
import Canon.Lemmas.HeegaardFloer.BigonDifferential

/-!
# The signed count of the bigon

In the complex plane the real axis and the punctured unit circle meet at `-1` and `1`, and the only
holomorphic disk between them is the bigon from `-1` to `1`.  Sums over the classes and the orbits
of disks in them, for any signs, therefore have at most one term.

## Main results

* `FurtherNotions.KnotFloer.finsum_bigon`: the sum from `-1` to `1`.
* `FurtherNotions.KnotFloer.finsum_eq_zero`: the other sums.
* `FurtherNotions.KnotFloer.linearCombination_genMinus`,
  `FurtherNotions.KnotFloer.linearCombination_genPlus`: the linear map with these coefficients.
-/

noncomputable section

namespace FurtherNotions.KnotFloer

open HeegaardFloer HeegaardFloer.PlaneModel
open scoped Manifold

/-- The orbit of the bigon. -/
abbrev bigonOrbit : Set C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ) :=
  {V | IsTranslate (planeDisk bigonDisk) V}

variable {P : ∀ x y : ↥(realAxisTorus ∩ puncturedCircleTorus),
    WhitneyClass realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) y → Prop}
  (ε : ∀ x y : ↥(realAxisTorus ∩ puncturedCircleTorus),
    WhitneyClass realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) y →
      Set C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ) → ℤ)

/-- From `-1` to `1` the bigon alone counts, when its class satisfies `P`. -/
theorem finsum_bigon :
    (∑ᶠ (φ) (_ : P genMinus genPlus φ), ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ)
      standardStructure realAxisTorus puncturedCircleTorus (genMinus : Fin 1 → ℂ) genPlus φ,
        ε genMinus genPlus φ O) =
      ∑ᶠ _ : P genMinus genPlus bigonClass, ε genMinus genPlus bigonClass bigonOrbit := by
  refine (finsum_eq_single _ bigonClass fun φ hφ => ?_).trans ?_
  · rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ, finsum_mem_empty, finsum_zero]
  · rw [unparametrizedModuli_bigonClass, finsum_mem_singleton]

/-- Between other crossings nothing of index one counts. -/
theorem finsum_eq_zero
    (hP : ∀ x y φ, P x y φ → HasClassMaslovIndex (fun p : Fin 1 → ℂ => p)
      (fun _ => {w : ℂ | w.im = 0}) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) φ 1)
    {x y : ↥(realAxisTorus ∩ puncturedCircleTorus)} (h : ¬ (x = genMinus ∧ y = genPlus)) :
    (∑ᶠ (φ) (_ : P x y φ), ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure
      realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) y φ, ε x y φ O) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · exact (finsum_congr fun h => absurd ((hasClassMaslovIndex_same_iff _ φ 1).1 (hP _ _ φ h))
      one_ne_zero).trans finsum_zero
  · exact absurd ⟨rfl, rfl⟩ h
  · rw [unparametrizedModuli_reversed_eq_empty φ, finsum_mem_empty, finsum_zero]
  · exact (finsum_congr fun h => absurd ((hasClassMaslovIndex_same_iff _ φ 1).1 (hP _ _ φ h))
      one_ne_zero).trans finsum_zero

variable (R : Type*) [CommRing R]

/-- The linear map with these coefficients takes `-1` to the sign of the bigon times `1`. -/
theorem linearCombination_genMinus
    (hP : ∀ x y φ, P x y φ → HasClassMaslovIndex (fun p : Fin 1 → ℂ => p)
      (fun _ => {w : ℂ | w.im = 0}) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) φ 1)
    (hB : P genMinus genPlus bigonClass) :
    Finsupp.linearCombination R (fun x => ∑ᶠ y, Finsupp.single y ((∑ᶠ (φ) (_ : P x y φ),
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus
        puncturedCircleTorus (x : Fin 1 → ℂ) y φ, ε x y φ O : ℤ) : R)) (Finsupp.single genMinus 1) =
      Finsupp.single genPlus ((ε genMinus genPlus bigonClass bigonOrbit : ℤ) : R) := by
  classical
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ genPlus fun y hy => ?_,
    finsum_bigon, finsum_eq_if, if_pos hB]
  rw [finsum_eq_zero ε hP fun h => hy h.2, Int.cast_zero, Finsupp.single_zero]

/-- The linear map with these coefficients kills `1`. -/
theorem linearCombination_genPlus
    (hP : ∀ x y φ, P x y φ → HasClassMaslovIndex (fun p : Fin 1 → ℂ => p)
      (fun _ => {w : ℂ | w.im = 0}) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) φ 1) :
    Finsupp.linearCombination R (fun x => ∑ᶠ y, Finsupp.single y ((∑ᶠ (φ) (_ : P x y φ),
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus
        puncturedCircleTorus (x : Fin 1 → ℂ) y φ, ε x y φ O : ℤ) : R)) (Finsupp.single genPlus 1) =
      0 := by
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_zero_of_forall_eq_zero fun y => ?_]
  rw [finsum_eq_zero ε hP fun h => genMinus_ne_genPlus h.1.symm, Int.cast_zero, Finsupp.single_zero]

end FurtherNotions.KnotFloer

end
