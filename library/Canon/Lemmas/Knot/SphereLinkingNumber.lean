/-
Values of the linking number of the 3-sphere: the great circle and its twisted parallels.
-/
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StereographicLinking

/-!
# Values of the linking number in the 3-sphere

* `Knot.Link.sphereLinkingNumber_of_forall_ne_spherePole`: for a link of the 3-sphere that misses
  the pole, the linking number is computed on the stereographic projections of the components.
* `Knot.Link.sphereLinkingNumber_greatCircle_parallel`: a link of the 3-sphere whose components are
  the great circle `t ↦ (e^{it}, 0)` and the curve `t ↦ (e^{it}, e^{ikt}) / √2` has linking number
  `k`.  For `k = 1` these are two fibres of the Hopf fibration: with the orientation of the
  3-sphere used by `Knot.Link.sphereLinkingNumber` they have linking number `+1`.
* `Knot.SphereTube.sphereLinkingNumber_corePair_tube`: the great circle and the parallel of its
  `k` times twisted tube have linking number `k`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ}

/-- For a link of the 3-sphere that misses the pole, the linking number of two different
components is the integer nearest to the Gauss linking integral of their stereographic projections
divided by `4π`. -/
theorem sphereLinkingNumber_of_forall_ne_spherePole
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (h : ∀ i t, L i t ≠ spherePole)
    {i j : Fin n} (hij : i ≠ j) :
    L.sphereLinkingNumber i j =
      round (linkingIntegral (fun s => stereoProj (L i s : EuclideanSpace ℝ (Fin 4)))
        (fun t => stereoProj (L j t : EuclideanSpace ℝ (Fin 4))) / (4 * Real.pi)) := by
  obtain ⟨k, hk, hproj⟩ := L.exists_toSphere_eq h
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere (IsotopicB.of_eq hk.symm),
    linkingNumber_of_ne _ hij]
  have ei : k i = fun s => stereoProj (L i s : EuclideanSpace ℝ (Fin 4)) := funext (hproj i)
  have ej : k j = fun t => stereoProj (L j t : EuclideanSpace ℝ (Fin 4)) := funext (hproj j)
  rw [ei, ej]

/-- A link of the 3-sphere whose components are the great circle `t ↦ (cos t, sin t, 0, 0)` and
its `k` times twisted parallel `t ↦ (cos t, sin t, cos (k t), sin (k t)) / √2` has linking number
`k`. -/
theorem sphereLinkingNumber_greatCircle_parallel (k : ℤ)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : ∀ t, (L 1 t : EuclideanSpace ℝ (Fin 4)) =
      (√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)]) :
    L.sphereLinkingNumber 0 1 = k := by
  obtain ⟨k₀, hk₀, hI⟩ := L.exists_toSphere_eq_of_greatCircle_parallel k h0 h1
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere (IsotopicB.of_eq hk₀.symm),
    linkingNumber_of_ne _ (by decide), hI]
  have h : 4 * Real.pi * (k : ℝ) / (4 * Real.pi) = k := by
    field_simp
  rw [h, round_intCast]

end Link

namespace SphereTube

/-- The great circle of the 3-sphere and the parallel of its `k` times twisted tube have linking
number `k`. -/
theorem sphereLinkingNumber_corePair_tube (k : ℤ) :
    ((tube k).corePair 0).sphereLinkingNumber 0 1 = k := by
  obtain ⟨k₀, hk₀, hI⟩ := exists_toSphere_eq_corePair_tube k
  rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere (Link.IsotopicB.of_eq hk₀.symm),
    k₀.linkingNumber_eq_of_linkingIntegral_eq (by decide) hI]

end SphereTube

end Knot
