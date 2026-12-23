import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon
import Canon.Lemmas.HeegaardFloer.StandardDisk

/-!
# Discs in the symmetric square of a square

The proofs describe a holomorphic disc in the symmetric square of the plane, with boundary on the
two pairs of opposite sides of a square in the closed disc, by the sum and the product of its two
points.  In these coordinates the symmetric square is the complex plane of dimension two, and the
discs are the elements of the official moduli spaces.

## Main definitions

* `Published2.Links.PairMap.sides`: the pairs with a point on each of two opposite sides.

## Main results

* `Published2.Links.PairMap.isPairMap_iff`
-/

noncomputable section

open Metric Set Filter Topology HeegaardFloer FloerAnalysis.NICE
open HeegaardFloer.ModelDisk
open scoped Manifold ContDiff

namespace Published2.Links.PairMap

variable (K : Corners)

/-- The pairs of a point of the first and a point of the third side of a square, in the coordinates
sum and product. -/
def sides : Set (ℂ × ℂ) :=
  {q | ∃ ζ ∈ arc K.θ₀ K.θ₁, ∃ η ∈ arc K.θ₂ K.θ₃, q.1 = ζ + η ∧ q.2 = ζ * η}

/-- **Discs of a square**: two functions on the closed unit disc are the sum and the product of the
points of a disc of the square exactly when together they are an element of the official moduli
space of a class of discs. -/
theorem isPairMap_iff (s p : ℂ → ℂ) : K.IsPairMap s p ↔
    ∃ u : C(closedBall (0 : ℂ) 1, ℂ × ℂ), (∀ z, u z = (s z, p z)) ∧
      ∃ φ, u ∈ moduliSpace 𝓘(ℝ, ℂ × ℂ) StandardDisk.smulI (sides K) (sides K.rotate)
        (K.sumEven, circlePoint (K.θ₀ + K.θ₂)) (K.sumOdd, circlePoint (K.θ₁ + K.θ₃)) φ := by
  have hext : ∀ u : C(closedBall (0 : ℂ) 1, ℂ × ℂ), (∀ z, u z = (s z, p z)) →
      ∀ z ∈ ball (0 : ℂ) 1, diskExtension u =ᶠ[𝓝 z] fun z => (s z, p z) := fun u hu z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [diskExtension, dif_pos (ball_subset_closedBall hw), hu]
  constructor
  · intro h
    let u : C(closedBall (0 : ℂ) 1, ℂ × ℂ) := ⟨fun z => (s z, p z),
      (continuousOn_iff_continuous_domRestrict.1 h.continuousOn_sum).prodMk
        (continuousOn_iff_continuous_domRestrict.1 h.continuousOn_prod)⟩
    have hu : IsWhitneyDisk (sides K) (sides K.rotate) (K.sumEven, circlePoint (K.θ₀ + K.θ₂))
        (K.sumOdd, circlePoint (K.θ₁ + K.θ₃)) u := by
      refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz h' => ?_, fun z hz h' => ?_⟩
      · exact Prod.ext ((congrArg s hz).trans h.sum_neg_I) ((congrArg p hz).trans h.prod_neg_I)
      · exact Prod.ext ((congrArg s hz).trans h.sum_I) ((congrArg p hz).trans h.prod_I)
      · exact h.right z hz h'
      · exact h.left z hz h'
    refine ⟨u, fun _ => rfl, _, ComplexStructurePath.isAlmostComplexPath_smul_I, hu, rfl,
      StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz => ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ((h.differentiableOn_sum.differentiableAt (isOpen_ball.mem_nhds hw)).prodMk
      (h.differentiableOn_prod.differentiableAt (isOpen_ball.mem_nhds hw))).congr_of_eventuallyEq
        (hext u (fun _ => rfl) w hw)
  · rintro ⟨u, hu, φ, -, ⟨h₁, h₂, h₃, h₄⟩, -, hh⟩
    have hd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (fun z => (s z, p z)) z := fun z hz => by
      exact DifferentiableAt.congr_of_eventuallyEq
        (StandardDisk.differentiableAt_chartAt_comp hh hz (c := 0) trivial) (hext u hu z hz).symm
    have hc : Continuous fun z : closedBall (0 : ℂ) 1 => (s z, p z) := u.continuous.congr hu
    have hm : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz => by simp [hz]
    have hn := (hu _).symm.trans (h₁ ⟨-Complex.I, hm _ (by simp)⟩ rfl)
    have hi := (hu _).symm.trans (h₂ ⟨Complex.I, hm _ (by simp)⟩ rfl)
    exact
      { continuousOn_sum := continuousOn_iff_continuous_domRestrict.2 hc.fst
        differentiableOn_sum := fun z hz => (hd z hz).fst.differentiableWithinAt
        continuousOn_prod := continuousOn_iff_continuous_domRestrict.2 hc.snd
        differentiableOn_prod := fun z hz => (hd z hz).snd.differentiableWithinAt
        right := fun z hz hre => (hu ⟨z, hm z hz⟩ ▸ h₃ ⟨z, hm z hz⟩ hz hre :)
        left := fun z hz hre => (hu ⟨z, hm z hz⟩ ▸ h₄ ⟨z, hm z hz⟩ hz hre :)
        sum_neg_I := congrArg Prod.fst hn
        prod_neg_I := congrArg Prod.snd hn
        sum_I := congrArg Prod.fst hi
        prod_I := congrArg Prod.snd hi }

end Published2.Links.PairMap
