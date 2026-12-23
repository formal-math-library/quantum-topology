/-
Vassiliev invariants of links of the 3-sphere from their restrictions to links of `ℝ³`.
-/
import Canon.Lemmas.Knot.SingularLinkMap
import Canon.Lemmas.Vassiliev.SingularSphere

/-!
# Vassiliev invariants of the 3-sphere and of `ℝ³`

A Vassiliev invariant of links of the 3-sphere restricts to a Vassiliev invariant of links of
`ℝ³`, of the same order (`Knot.Link.IsVassilievOfOrderLE.comp_toSphere`).  Conversely an isotopy
invariant of links of the sphere is a Vassiliev invariant as soon as its restriction is one,
because every complete resolution in the sphere is, corner by corner, isotopic to the image of
one of `ℝ³`.

## Main results

* `Knot.Link.isVassilievOfOrderLE_of_comp_toSphere`: an isotopy invariant of links of the 3-sphere
  whose restriction to links of `ℝ³` is a Vassiliev invariant of order at most `d` is a Vassiliev
  invariant of order at most `d`.
-/

open scoped Manifold ContDiff

open Metric

namespace Knot

namespace Link

/-- A function of links of the 3-sphere that is invariant under isotopy and restricts, on the
links of `ℝ³`, to a Vassiliev invariant of order at most `d`, is a Vassiliev invariant of order
at most `d`: a complete resolution of a singular link of the sphere is, corner by corner,
isotopic to the image of a complete resolution of a singular link of `ℝ³`. -/
theorem isVassilievOfOrderLE_of_comp_toSphere {A : Type*} [AddCommGroup A] {n d : ℕ}
    {v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → A}
    (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    (h : Link.IsVassilievOfOrderLE d fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n =>
      v L.toSphere) :
    Link.IsVassilievOfOrderLE d v := by
  refine ⟨hv, fun k K T hk hT => ?_⟩
  obtain ⟨K', T', hT', hiso⟩ := Vassiliev.exists_resolution_toSphere K T hT
  rw [← h.2 k K' T' hk hT']
  exact Finset.sum_congr rfl fun ε _ => by rw [hv _ _ (hiso ε)]

end Link

end Knot
