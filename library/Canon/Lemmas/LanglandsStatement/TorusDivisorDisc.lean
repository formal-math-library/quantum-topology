import Canon.LanglandsStatement.TorusDivisor
import Canon.Lemmas.ClassicalLanglands.Curve.PowerSeriesDisc
import Canon.Lemmas.LanglandsStatement.TorusDivisorLine

/-!
# Coefficients of trivial torsors, and the formal disc

The trivial torsor trivialised by a map to the torus has as coefficients the orders of the
characters.  On the formal disc the coordinate gives the coefficient one at the closed point.

## Main results

* `LanglandsStatement.TorusDivisorTests.hasCoefficientAt_twisted`: trivial torsors.
* `LanglandsStatement.TorusDivisorTests.hasCoefficientAt_coord`: the coordinate of the disc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement.TorusDivisorTests

open SplitTorus

section Trivial

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [AddGroup.FG M]
  {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- The trivial torsor with the section `(id, g)` over `U`. -/
abbrev twisted (g : Over.mk (U.ι ≫ X.hom) ⟶ torusScheme k M) :
    TrivialisedTorsor (torusScheme k M) (openInclusion U) :=
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.2 inferInstance
  BeilinsonDrinfeldLineWitness.twist (openInclusion U) g

/-- A torsor trivialised by `g` has at `p` the orders of the `χ(g)`. -/
theorem hasCoefficientAt_twisted [IsIntegral X.left] [IsLocallyNoetherian X.left]
    [Nonempty U.toScheme] (g : Over.mk (U.ι ≫ X.hom) ⟶ torusScheme k M) (p : X.left) (l : M →+ ℤ)
    (h : ∀ χ, Scheme.ord (X.left.germToFunctionField U (characterValue g χ)) p = l χ) :
    HasCoefficientAt (twisted g) p l := by
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨e, g', hne, he, ht, hv⟩ := TrivialisedTorsor.exists_frame g
  exact ⟨⊤, e, g', hne, trivial, he, ht, fun χ => (congrArg (Scheme.ord · p) (hv _)).trans (h χ)⟩

end Trivial

open PowerSeriesSpec

variable (k : Type) [Field k]

/-- The formal disc over `k`. -/
abbrev discOver : Over (Spec (CommRingCat.of k)) :=
  Over.mk (discToBase k k)

instance : IsIntegral (discOver k).left :=
  inferInstanceAs (IsIntegral (disc k))

instance : IsLocallyNoetherian (discOver k).left :=
  inferInstanceAs (IsLocallyNoetherian (disc k))

/-- The punctured disc, where the coordinate is invertible. -/
abbrev puncture : (discOver k).left.Opens :=
  (disc k).basicOpen (coord k)

instance : Nonempty (puncture k).toScheme := by
  refine Set.nonempty_coe_sort.2 (Set.nonempty_iff_ne_empty.2 fun h => ?_)
  have h' : (disc k).basicOpen (coord k) = ⊥ := TopologicalSpace.Opens.ext h
  exact coord_ne_zero k ((basicOpen_eq_bot_iff (X := disc k) (coord k)).1 h')

/-- The map of the punctured disc to `𝔾_m` given by the coordinate. -/
def coordMap : Over.mk ((puncture k).ι ≫ (discOver k).hom) ⟶ torusScheme k ℤ :=
  functionMap (RingedSpace.isUnit_res_basicOpen (disc k).toRingedSpace (coord k)).unit

/-- The trivial torsor trivialised by the coordinate has coefficient `1` at the closed point. -/
theorem hasCoefficientAt_coord :
    HasCoefficientAt (twisted (coordMap k)) (closedPt k) (AddMonoidHom.id ℤ) := by
  have hne : Nonempty (⊤ : (disc k).Opens) := ⟨⟨closedPt k, trivial⟩⟩
  refine hasCoefficientAt_twisted _ _ _ fun χ => (ord_functionMap _ χ _).trans ?_
  refine (congrArg (χ * ·) ((congrArg (Scheme.ord · (closedPt k))
    ((disc k).presheaf.germ_res_apply (homOfLE le_top) _ _ _)).trans (ord_coord k))).trans ?_
  exact mul_one χ

end LanglandsStatement.TorusDivisorTests

end
