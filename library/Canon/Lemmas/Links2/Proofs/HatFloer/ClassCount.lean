import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.TorusSigns
import Canon.Published2.HatFloer.ClassCount

/-!
# The signed numbers of disks in the classes of a grid torus

The proofs count, with signs, the holomorphic disks in a class between two states of a grid diagram.
This is the official signed number of disks in a class, for the tori of the grid circles.  The
states correspond to all generators of these tori, by the equivalence
`FloerAnalysis.Grid.gridGenerators`.

## Main result

* `Published2.Links.HatFloer.classCount_eq`: the two numbers agree for all classes between states.
-/

open Set HeegaardFloer FloerAnalysis.Grid
open scoped Manifold ContDiff

namespace Published2.Links.HatFloer

variable {n : ℕ} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace AngleTorus n))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ horizontal n)) (torus (range ∘ vertical n)))
  (J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace AngleTorus n))

/-- For the tori of the horizontal and the vertical circles of a grid, the signed number of disks in
a class between two states is the official signed number of disks in this class between the
generators of the two states.  The official notion allows any two subspaces of a manifold instead of
these tori. -/
theorem classCount_eq {x y : Grid.State n} (φ : GridClass n x y) :
    FarFloer.Signs.classCount o J φ =
      Published2.HatFloer.classCount o J (x := gridGenerators n x) (y := gridGenerators n y) φ :=
  rfl

end Published2.Links.HatFloer
