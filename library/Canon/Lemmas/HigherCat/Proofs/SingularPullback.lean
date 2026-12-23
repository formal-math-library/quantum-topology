import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.Lemmas.Checks.Proofs.HigherCat.TopologicalSpaces

/-!
# The singular complex of a homotopy pullback of spaces

The singular complex of the homotopy pullback of two continuous maps is the homotopy fibre product
of their singular maps.  A commutative square gives a map to the homotopy pullback with constant
paths, on both sides.

## Main definitions and results

* `HigherCat.singularPullback f g`, an isomorphism by `HigherCat.isIso_singularPullback`.
* `HigherCat.singularPullback_fst`: it is compatible with the projections.
* `HigherCat.map_comp_singularPullback`: it is compatible with constant paths.
-/

universe u

open CategoryTheory Checks.TopologicalSpaces

namespace HigherCat

variable {W X Y Z : TopCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The homotopy pullback of two continuous maps, with its points written in another order. -/
def homotopyPullbackIso :
    TopCat.of (ContinuousMap.HomotopyPullback f.hom g.hom) ≅ fibreProduct f g where
  hom := TopCat.ofHom ⟨fun t => ⟨(t.1.2.1, t.1.2.2, t.1.1), t.2⟩, by fun_prop⟩
  inv := TopCat.ofHom ⟨fun t => ⟨(t.1.2.2, t.1.1, t.1.2.1), t.2⟩, by fun_prop⟩

/-- The map from the singular complex of the homotopy pullback to the homotopy fibre product. -/
noncomputable def singularPullback :
    TopCat.toSSet.obj (TopCat.of (ContinuousMap.HomotopyPullback f.hom g.hom)) ⟶
      hoPullback (TopCat.toSSet.map f) (TopCat.toSSet.map g) :=
  TopCat.toSSet.map (homotopyPullbackIso f g).hom ≫ comparison f g

/-- **The singular complex of a homotopy pullback** is the homotopy fibre product of the singular
maps. -/
theorem isIso_singularPullback : IsIso (singularPullback f g) :=
  have := isIso_comparison f g
  inferInstanceAs (IsIso (_ ≫ _))

/-- The comparison is compatible with the projections to the first space. -/
theorem singularPullback_fst : singularPullback f g ≫ hoPullback.fst _ _ =
    TopCat.toSSet.map (TopCat.ofHom ⟨fun t => t.1.2.1, by fun_prop⟩) := by
  rw [singularPullback, Category.assoc, comparison, hoPullback.mk_fst, ← Functor.map_comp]
  rfl

variable {f g}

/-- The comparison sends constant paths to constant paths. -/
theorem map_comp_singularPullback {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g)
    {c : W ⟶ TopCat.of (ContinuousMap.HomotopyPullback f.hom g.hom)}
    (hc : c ≫ (homotopyPullbackIso f g).hom = fibreProduct.lift f g w)
    (w' : TopCat.toSSet.map a ≫ TopCat.toSSet.map f = TopCat.toSSet.map b ≫ TopCat.toSSet.map g) :
    TopCat.toSSet.map c ≫ singularPullback f g = hoPullback.lift w' := by
  rw [singularPullback, ← Category.assoc, ← Functor.map_comp, hc, map_lift_comp_comparison f g w w']

end HigherCat
