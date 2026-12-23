/-
Diffeomorphisms of a surface acting on its skein algebra.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.TwistStable
import Canon.Published2.SkeinAlgebraMap

/-!
# The action of diffeomorphisms on the skein algebra

The proofs let an orientation-preserving diffeomorphism of a surface act on the skein algebra by an
endomorphism, `Skein.diffeoAct`.  It is the automorphism by which the mapping class of the
diffeomorphism acts officially.
-/

open scoped Manifold ContDiff

namespace Published2.Links.SkeinAlgebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- **The action of a diffeomorphism.**  For every oriented surface without boundary, every ring of
coefficients and every orientation-preserving diffeomorphism `g`: the endomorphism of the skein
algebra in the proofs is the official automorphism of the mapping class of `g`. -/
theorem diffeoAct_eq (g : Surface.diffeoGroup o (∅ : Set S)) :
    Skein.diffeoAct (R := R) (A := A) g =
      (SkeinAlgebra.mappingClassAction o R A (QuotientGroup.mk g) : _ →ₐ[R] _) :=
  rfl

end Published2.Links.SkeinAlgebra
