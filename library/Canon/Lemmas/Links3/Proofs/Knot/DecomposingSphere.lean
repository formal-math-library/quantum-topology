import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Links3.Proofs.Knot.DecomposingSphere.Picture
import Canon.Published3.Knot.DecomposingSphere

/-!
# Decomposing spheres and the cuts of the proofs

The proofs cut a knot of `ℝ³` along a sphere at two parameters and close the two arcs up by a circle
in a chart of the sphere (`Knot.SplitsAlong`). A sphere cuts a knot into two types at some
parameters if and only if, in the 3-sphere, it is a decomposing sphere of the knot for these types.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.DecomposingSphere

open Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {X Y j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The cuts of the proofs are the official decompositions**, for the spheres that the proofs use
(`Knot.IsPresentedSphere`). -/
theorem exists_splitsAlong_iff (hS : IsPresentedSphere S) :
    (∃ a b, SplitsAlong S j a b X Y) ↔
      IsDecomposingSphere (stereoInv '' S) X.toSphere Y.toSphere j.toSphere := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨φ, j', -, -, τ, hφ, hj', hτ, -⟩ := id h
    obtain ⟨_, hk⟩ := exists_isPicture hS hτ
    obtain ⟨k, ⟨hn, hp, P, hP, hPS, hPk⟩, η, hη, hkη⟩ := hk.exists_circle hτ
    obtain ⟨k₁, k₂, -, -, hs⟩ := exists_isSumPosition_of_circle_germ k hη hkη hn hp
    obtain ⟨hX, hY⟩ := h.unique hS.hasFramedSumPrinciple
      (splitsAlong_of_diffeomorph hP hPS hs hφ fun t => by rw [hPk, hj'])
    obtain ⟨ψ, hψ, h0, h1⟩ := hP.exists_family
    exact ⟨k₁, k₂, k, ψ, j'.toSphere, hs, hX.symm.toSphere, hY.symm.toSphere, hψ, h0,
      (image_congr fun x _ => h1 x).trans hPS, fun t => (h1 _).trans (hPk t), 1, fun _ => φ,
      fun i => ⟨hφ.contDiff, hφ.deriv_pos, hφ.add_two_pi, fun t => by
        rw [Subsingleton.elim i 0]
        exact congrArg stereoInv (hj' t)⟩⟩
  · rintro ⟨k₁, k₂, k, ψ, K', hs, hX, hY, hψ, h0, hψS, h1, σ, θ, hθ⟩
    obtain ⟨hθs, hθd, hθp, hK'⟩ := hθ 0
    rw [Subsingleton.elim (σ 0) 0] at hK'
    exact ⟨_, _, (splitsAlong_of_diffeomorph (.of_family hψ h0 fun _ => rfl) hψS hs
      ⟨hθs, hθd, hθp, rfl, rfl⟩ fun t => (h1 t).trans (hK' t)).congr
        (Link.isotopic_of_isotopic_toSphere hX) (Link.isotopic_of_isotopic_toSphere hY)⟩

end Published3.Links.DecomposingSphere
