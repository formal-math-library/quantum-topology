import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.MarkedArrowExtension

/-!
# Paths of points of a prestack over edges of algebras

The paths of points of a prestack over the members of a family of edges of animated algebras, with
a given end.  Deformations are these paths for the augmentations of square-zero extensions.

## Main definitions and results

* `FurtherNotions.pathsTo f Y σ`: the paths over `f` that end at `σ`.
* `FurtherNotions.pathsTo.start`: their starts.
* `FurtherNotions.toPaths`: a family of edges of points, as a map to the paths.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] {N : SSet.{u + 1}}
  (f : N ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k)) (Y : Prestack k)
  (σ : Y.points _⦋0⦌)

/-- The paths of points of a prestack over a family of edges of algebras that end at a point. -/
def pathsTo : (pullback ((ihom (Δ[1] : SSet.{u + 1})).map Y.proj) f : SSet.{u + 1}).Subcomplex :=
  (Subcomplex.ofSimplex σ).preimage (pullback.fst _ _ ≫
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
      (ihom.ev (Δ[1] : SSet.{u + 1})).app Y.points)

/-- The start of a path. -/
def pathsTo.start : (pathsTo f Y σ : SSet.{u + 1}) ⟶ Y.points :=
  (pathsTo f Y σ).ι ≫ pullback.fst _ _ ≫
    SSet.evalAt Y.points (stdSimplex.obj₀Equiv.symm 0)

/-- The start lies over the start of the edge of algebras. -/
theorem pathsTo.start_proj : start f Y σ ≫ Y.proj =
    ((pathsTo f Y σ).ι ≫ pullback.snd _ _) ≫ f ≫
      SSet.evalAt (animatedAlgebras k) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [start, ← Category.assoc, comp_evalAt_uncurry, Category.assoc, ← Category.assoc _ f,
    comp_evalAt_uncurry, ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    pullback.condition]

variable {f Y σ} {R : SSet.{u + 1}} (r : R ⟶ N) (c : (Δ[1] : SSet.{u + 1}) ⊗ R ⟶ Y.points)
  (hc : c ≫ Y.proj = Δ[1] ◁ r ≫ MonoidalClosed.uncurry f)
  (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 R) ≫ c = SSet.const σ)

/-- A family of edges of points over a family of edges of algebras. -/
def edgesLift : R ⟶ pullback ((ihom (Δ[1] : SSet.{u + 1})).map Y.proj) f :=
  pullback.lift (MonoidalClosed.curry c) r (by
    rw [← MonoidalClosed.curry_natural_right, hc, MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_uncurry])

include h₁ in
/-- The edges end at the point. -/
theorem range_edgesLift_le : Subcomplex.range (edgesLift r c hc) ≤ pathsTo f Y σ := by
  have e : edgesLift r c hc ≫ pullback.fst _ _ ≫
      SSet.evalAt Y.points (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = SSet.const σ := by
    rw [edgesLift, pullback.lift_fst_assoc, comp_evalAt_uncurry, MonoidalClosed.uncurry_curry, h₁]
  rintro n _ ⟨x, rfl⟩
  refine ⟨(SimplexCategory.isTerminalZero.from _).op, ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e n) x).symm

/-- **A family of edges of points that end at the point, as paths.** -/
def toPaths : R ⟶ pathsTo f Y σ :=
  Subcomplex.lift (edgesLift r c hc) (range_edgesLift_le r c hc h₁)

/-- The edges of the paths of a family. -/
theorem toPaths_ι : toPaths r c hc h₁ ≫ (pathsTo f Y σ).ι = edgesLift r c hc :=
  Subcomplex.lift_ι _ _

/-- The paths of a family lie over its edges of algebras. -/
theorem toPaths_snd : toPaths r c hc h₁ ≫ (pathsTo f Y σ).ι ≫ pullback.snd _ _ = r := by
  rw [reassoc_of% toPaths_ι, edgesLift, pullback.lift_snd]

/-- The paths of a family start where its edges do. -/
theorem toPaths_start : toPaths r c hc h₁ ≫ pathsTo.start f Y σ =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 R) ≫ c := by
  rw [pathsTo.start, reassoc_of% toPaths_ι, edgesLift, pullback.lift_fst_assoc,
    comp_evalAt_uncurry, MonoidalClosed.uncurry_curry]

end FurtherNotions
