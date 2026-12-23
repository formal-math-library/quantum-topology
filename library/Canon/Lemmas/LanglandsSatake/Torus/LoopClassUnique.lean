import Canon.Lemmas.LanglandsStatement.SatakeTorus.LoopClass
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Diagonal
import Canon.Lemmas.LanglandsStatement.SatakeTorus.TorusDivisorOrder

/-!
# A trivialised torus torsor has exactly one loop class at a rational point

On a smooth connected curve the order of a trivialised torsor at a rational point is a coefficient
there, and a coefficient determines the loop class whatever the uniformiser, the section on the
disc and the loop.  So the loop class is a function of the torsor and the point.

## Main results

* `LanglandsSatake.eq_cocharacterPoint_trivialisedOrder`: the loop class is minus the order.
* `LanglandsSatake.hasLoopClassAt_unique`: two loop classes at one point agree.
* `LanglandsSatake.existsUnique_hasLoopClassAt`: there is exactly one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open LanglandsStatement AlgebraicGeometry.SplitTorus

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M]
  {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [ConnectedSpace X.left] {U : X.left.Opens}
  {a : TrivialisedTorsor (torusScheme k M) (openInclusion U)}
  {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

omit [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M] [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] [ConnectedSpace X.left] in
/-- A torsor with a loop class at a point is trivialised on a non-empty open set, as the punctured
disc maps to it. -/
theorem nonempty_of_hasLoopClassAt {y : TorusGrassmannianPoints k M} (h : HasLoopClassAt a p y) :
    Nonempty U := by
  obtain ⟨-, -, -, q, -⟩ := h
  exact ⟨q.left (default : PrimeSpectrum (LaurentSeries k))⟩

omit [ConnectedSpace X.left] in
/-- **The loop class is minus the order of the torsor at the point.** -/
theorem eq_cocharacterPoint_trivialisedOrder [IsIntegral X.left] [IsLocallyNoetherian X.left]
    [Nonempty U] {y : TorusGrassmannianPoints k M} (h : HasLoopClassAt a p y) :
    y = cocharacterPoint k (-trivialisedOrder (ratPointImage p) a) :=
  eq_cocharacterPoint_of_hasLoopClassAt
    (haveI := ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk X.hom
      (isClosed_singleton_ratPointImage p)
     (hasCoefficientAt_iff a _ _).2 rfl) h

/-- **Two loop classes at one point agree**, whatever the uniformiser, the section on the disc
and the loop. -/
theorem hasLoopClassAt_unique {y y' : TorusGrassmannianPoints k M} (h : HasLoopClassAt a p y)
    (h' : HasLoopClassAt a p y') : y = y' := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := nonempty_of_hasLoopClassAt h
  rw [eq_cocharacterPoint_trivialisedOrder h, eq_cocharacterPoint_trivialisedOrder h']

/-- **A torsor trivialised on a non-empty open set has exactly one loop class at each rational
point.** -/
theorem existsUnique_hasLoopClassAt [Nonempty U]
    (a : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃! y, HasLoopClassAt a p y := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk X.hom
    (isClosed_singleton_ratPointImage p)
  exact ⟨_, hasLoopClassAt_of_hasCoefficientAt ((hasCoefficientAt_iff a _ _).2 rfl),
    fun y h => eq_cocharacterPoint_trivialisedOrder h⟩

end LanglandsSatake
