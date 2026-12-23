import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.ModTwoClasses
import Canon.Published3.Topology.RelativeCohomologyMap

/-!
# Maps of relative classes modulo two

For relative classes modulo two, a proof of the library has its own names for the class of a
cocycle, for the homomorphism induced by a map of pairs and for the second Steenrod square as a map
on cocycles. They agree with the official notions under the isomorphism
`Published3.Links.ModTwoClasses.relativeClassesEquiv`.
-/

open AlgebraicTopology Canon.ModTwoCochain

namespace Published3.Links.ModTwoClasses

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The class of a relative cocycle is its image under the quotient map. -/
theorem classMk_eq_mkQ {𝒜 : Set (Set X)} {f : Cochain X n} (hf : IsRelCocycle 𝒜 f) :
    classMk hf = Submodule.mkQ _ (⟨f, hf⟩ : relCocycles 𝒜 n) :=
  rfl

/-- The class of the square of a relative cocycle is the second Steenrod square of its class. -/
theorem relativeClassesEquiv_squareHom (S : Set X) (f : relCocycles {S} n) :
    relativeClassesEquiv (n + 2) S (squareHom {S} n f) =
      steenrodSq 2 S rfl (relativeClassesEquiv n S (classMk f.2)) :=
  relativeClassesEquiv_squareClass S rfl (classMk f.2)

/-- The homomorphism induced by a map of pairs is the official one. -/
theorem relativeClassesEquiv_pullbackClass {S : Set X} {T : Set Y} (φ : C(X, Y))
    (h : Set.MapsTo φ S T) (x : Classes {T} n) :
    relativeClassesEquiv n S (pullbackClass φ (mapsFamily_singleton h) n x) =
      RelativeCohomology.pullback (ZMod 2) (ZMod 2) n φ h (relativeClassesEquiv n T x) := by
  obtain ⟨f, hf, rfl⟩ := classMk_surjective x
  rfl

end Published3.Links.ModTwoClasses
