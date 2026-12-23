/-
Lemmas only: the groups of the bidegrees of a marked diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned

/-!
# The groups of the bidegrees

On a marked diagram whose circles span the winding of every loop, the generators carry a degree and
a level.  The signed count of the rigid discs that meet neither kind of points lowers the degree by
one and keeps the level, so its homology splits into groups, one for each pair of numbers.  Two
diagrams have the same groups when, for generic paths on both, every system of orientations and
every bigrading of the second come with ones of the first with isomorphic groups.

## Main results

* `FurtherNotions.SignedKnotFloer.IsBigrading`: the pairs of a degree and a level.
* `FurtherNotions.SignedKnotFloer.bidegreeGroup`: the group of a pair.
* `FurtherNotions.SignedKnotFloer.HasSameBidegreeGroups`: the relation of having the same groups.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer FarFloer.Signs Finsupp
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- The first of the two numbers of a generator is a degree and the second a level. -/
structure IsBigrading (D : PointedDiagram) (z : Finset D.Surface) (N : D.Generator → ℤ × ℤ) :
    Prop where
  /-- The first numbers differ by the difference of the degrees. -/
  degree : ∀ x y m, D.HasDegreeDifference x y m → (N x).1 - (N y).1 = m
  /-- The second numbers are levels. -/
  level : D.IsLevel z fun x => (N x).2

/-- The group of the pair `b`: the homology of the signed count of the rigid discs that meet
neither kind of points, on the generators with the pair `b`. -/
abbrev bidegreeGroup (D : PointedDiagram) (z : Finset D.Surface)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (N : D.Generator → ℤ × ℤ) (b : ℤ × ℤ) : Type _ :=
  supportedHomology (blockedDifferential z o J) {x | N x = b} {x | N x = b + (1, 0)}

/-- If the circles of `P` span the winding of every loop then so do those of `Q`, and for all data
and generic paths every system and bigrading of `Q` have counterparts on `P` with isomorphic groups
of all pairs. -/
def HasSameBidegreeGroups (P Q : MarkedDiagram) : Prop :=
  P.1.IsSpanned → Q.1.IsSpanned ∧
    ∀ (A : AnalyticData P.1) (A' : AnalyticData Q.1),
      ∃ Good Good', A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
        ∀ J J', Good J → Good' J' →
          ∀ (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
              (torus (range ∘ Q.1.upper))) (N' : Q.1.Generator → ℤ × ℤ),
            IsBigrading Q.1 Q.2 N' →
            ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
                (torus (range ∘ P.1.upper))) (N : P.1.Generator → ℤ × ℤ),
              IsBigrading P.1 P.2 N ∧
                ∀ b, Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+ bidegreeGroup Q.1 Q.2 o' J' N' b)

end FurtherNotions.SignedKnotFloer

end
