/-
Surfaces can be cut twice along circles, and what is left is determined by the circles.
-/
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.FurtherNotions.SurfaceGluing.Conversion
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutTwiceExists
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutUnique

/-!
# Surfaces that are cut twice

A decorated surface can be cut twice along finitely many disjoint circles that avoid its marked
points, and the circles determine what is left.

## Main result

* `DefectTQFT.FRS.CapPairs.exists_forall_diffeomorph`
-/

open AlgebraicTopology BordismB CategoryTheory DGGPR Manifold FurtherNotions.SurfaceGluing
open DefectTQFT.RoundSphere (S2)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS.CapPairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A surface can be cut twice in one way.**  For finitely many disjoint circles with collars that
avoid the marked points there is a surface that is cut twice along them, and any other one has the
same rest, up to a diffeomorphism that matches the pieces, the marked points and the Lagrangian
subspaces. -/
theorem exists_forall_diffeomorph {E : DecoratedSurface C} {ι : Type} [Finite ι] {ε : ℝ}
    (hε : 0 < ε ∧ ε < 1) (U U' : ι → C) {f : ι → S2 → E.surface.carrier}
    (hm : ∀ m ∈ E.marks, m.pt ∉ equators f)
    (ho : ∀ i u, |height u| < ε →
      @IsOrientedAt (ClosedOrientedManifold.sphere 2) E.surface (f i) u)
    (hi : ∀ i j u v, |height u| < ε → |height v| < ε → f i u = f j v → i = j ∧ u = v) :
    ∃ S, ∃ P : @CapPairs C _ _ _ E ι ε U U' S, P.circle = f ∧
      ∀ S' (P' : @CapPairs C _ _ _ E ι ε U U' S'), P'.circle = f →
        ∃ g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier,
          S.surface.orientation.Preserves S'.surface.orientation g ∧
          (∀ x ∉ equators f, g (P.rest x) = P'.rest x) ∧
          (∀ i b, ∀ u ∈ polarCap ε b, g (P.cap i b u) = P'.cap i b u) ∧
          (∀ x s v V, HasMark S' (g x) s (mfderiv (𝓡 2) (𝓡 2) g x v) V ↔ HasMark S x s v V) ∧
          ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ a ∈ S.lagrangian ↔
            a ∈ S'.lagrangian := by
  obtain ⟨N, ⟨K⟩⟩ := exists_cutPieces hε ho hi
  obtain ⟨L, hL⟩ := Published2.ExtendedSurface.exists_isLagrangianB N
  obtain ⟨H, sphere, hs⟩ := exists_isSpheres U U'
  obtain ⟨S, T, -⟩ := exists_twiceCut_of_pieces K hm hL hs
  refine ⟨S, .ofTwiceCut T, rfl, fun S' P' h => ?_⟩
  subst h
  exact exists_diffeomorph_twiceCut T P'.toTwiceCut

end DefectTQFT.FRS.CapPairs
