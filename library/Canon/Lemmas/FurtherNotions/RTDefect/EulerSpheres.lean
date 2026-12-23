/-
The values of spherical walls in the Euler theory.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.EulerTheory
import Canon.Lemmas.StatementNotions.DefectTQFT.SlabBetweenRegions

/-!
# Spheres in the Euler theory

## Main results

* `FurtherNotions.RTDefect.eulerValue_oneSphere`: a sphere in the 3-sphere is worth the square of its
  weight.
* `FurtherNotions.RTDefect.eulerValue_twoSpheres`: two parallel spheres are worth the product of the
  squares.
-/

noncomputable section

open Finset

universe v u

namespace FurtherNotions.RTDefect

open DefectTQFT DefectTQFT.RTDefect StratifiedComplex

variable {k : Type v} [Field k] {D : DefectData.{u} 3} {wt : (Σ i, D.Label i) → kˣ}
  {x y z : D.Label 2} {r q r' : D.Label 3}
  (hwt : ∀ q : D.Label 3, wt ⟨3, q⟩ = 1) (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r q))
  (hy : D.adjacency 2 y 1 = Class.mk (twoPointSphere q r'))
  (hz : D.adjacency 2 z 1 = Class.mk (twoPointSphere r r')) (n : ℤ)

include hwt

/-- The value of the spheres is the product over their simplices. -/
theorem eulerValue_slabBetween {double : Bool} {F : Finset (Finset ℕ)}
    (hF : ∀ s ∈ F, ((slabBetween hx hy hz double).complex.label s).isSome)
    (hn : ∀ s ∈ (range 8).powerset, s ∉ F →
      ((threeShade double s).all fun t => t.1 = 3) = true) :
    eulerValue wt (slabBetweenCobordism hx hy hz double n) =
      ∏ s ∈ F, faceWeight wt ((slabBetween hx hy hz double).complex.label s) s.card := by
  have h0 : weight wt (emptyDefectSurface D).shape.complex = 1 := by
    simp [weight, emptyDefectSurface, emptyDefectObj, StratifiedComplex.empty]
  change weight wt (slabBetween hx hy hz double).complex / _ = _
  rw [h0, div_one]
  refine (prod_subset (fun s hs => (Set.Finite.mem_toFinset _).2 (hF s hs)) fun s hs hn' => ?_).symm
  have hs' := isSome_of_mem_slabBetween hx hy hz ((Set.Finite.mem_toFinset _).1 hs)
  obtain ⟨⟨i, t⟩, ht⟩ := Option.isSome_iff_exists.1 hs'
  have h3 := hn s (mem_powerset.2
    (subset_of_slabShade ((isSome_threeShade double s).symm.trans hs'))) hn'
  rw [ht] at h3
  obtain rfl : i = 3 := by simpa using h3
  rw [label_slabBetween hx hy hz ht]
  change wt ⟨3, _⟩ ^ _ = 1
  rw [hwt, one_zpow]

/-- The sphere `z` in the 3-sphere is worth the square of its weight. -/
theorem eulerValue_oneSphere :
    eulerValue wt (slabBetweenCobordism hx hy hz false n) = wt ⟨2, z⟩ ^ 2 := by
  have hl : ∀ s ∈ wallSimplices,
      (slabBetween hx hy hz false).complex.label s = some ⟨2, z⟩ := fun s hs =>
    (label_slabBetween_merged hx hy hz).trans (if_pos hs)
  rw [eulerValue_slabBetween hwt hx hy hz n (F := wallSimplices) (fun s hs => by rw [hl s hs]; rfl)
    (by decide +kernel), prod_congr rfl fun s hs => by rw [hl s hs], prod_faceWeight,
    show ∑ s ∈ wallSimplices, (-1 : ℤ) ^ (s.card + 1) = 2 by decide +kernel]
  rfl

/-- The parallel spheres `x` and `y` are worth the product of the squares of their weights. -/
theorem eulerValue_twoSpheres :
    eulerValue wt (slabBetweenCobordism hx hy hz true n) = wt ⟨2, x⟩ ^ 2 * wt ⟨2, y⟩ ^ 2 := by
  have hsub : ∀ s ∈ wallSimplices ∪ upperWall, s ∈ (range 8).powerset := by decide +kernel
  have h0 : ∀ s ∈ wallSimplices, (slabBetween hx hy hz true).complex.label s = some ⟨2, x⟩ :=
    fun s hs => label_slabBetween hx hy hz
      ((threeShade_mem s (hsub s (mem_union_left _ hs))).1.1 hs)
  have h1 : ∀ s ∈ upperWall, (slabBetween hx hy hz true).complex.label s = some ⟨2, y⟩ :=
    fun s hs => label_slabBetween hx hy hz
      ((threeShade_mem s (hsub s (mem_union_right _ hs))).2.1 hs)
  rw [eulerValue_slabBetween hwt hx hy hz n (F := wallSimplices ∪ upperWall)
    (fun s hs => by
      rcases mem_union.1 hs with hs | hs
      exacts [by rw [h0 s hs]; rfl, by rw [h1 s hs]; rfl]) (by decide +kernel),
    prod_union (by decide +kernel), prod_congr rfl fun s hs => by rw [h0 s hs],
    prod_congr (s₁ := upperWall) rfl fun s hs => by rw [h1 s hs], prod_faceWeight, prod_faceWeight,
    show ∑ s ∈ wallSimplices, (-1 : ℤ) ^ (s.card + 1) = 2 by decide +kernel,
    show ∑ s ∈ upperWall, (-1 : ℤ) ^ (s.card + 1) = 2 by decide +kernel]
  rfl

end FurtherNotions.RTDefect

end
