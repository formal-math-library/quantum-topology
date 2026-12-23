import Canon.Lemmas.FurtherNotions.WebsterWilliamson.DiagramRetract
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Pages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.IsometryTower

/-!
# The pages of the diagram of a closed braid

The second page of the constant sheaf on the space of the diagram of a closed braid, for the closed
subsets of its letters, is the second page of the toric variety of the braid with open ends, with
coefficients in the direct image of the constant sheaf of the closed braid.

## Main result

* `FurtherNotions.WebsterWilliamson.nonempty_secondPage_diagram_iso`
-/

open CategoryTheory TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The map to the closed braid commutes with the Frobenius maps. -/
theorem frobenius_comp_toClosedBraid :
    TopCat.ofHom DiagramSpace.frobenius ≫ TopCat.ofHom (toClosedBraid (w := w)) =
      TopCat.ofHom toClosedBraid ≫ TopCat.ofHom ClosedBraid.frobenius :=
  TopCat.hom_ext (ContinuousMap.ext toClosedBraid_frobenius)

/-- The map that cuts the closure open commutes with the Frobenius maps. -/
theorem frobenius_comp_cut :
    TopCat.ofHom ClosedBraid.frobenius ≫ TopCat.ofHom (ClosedBraid.cut (w := w)) =
      TopCat.ofHom ClosedBraid.cut ≫ TopCat.ofHom OpenBraid.frobenius :=
  TopCat.hom_ext (ContinuousMap.ext ClosedBraid.cut_frobenius)

/-- The second page of the constant sheaf of a closed braid, for closed subsets that come from the
braid with open ends. -/
theorem nonempty_secondPage_cut_iso
    (L : List (InvariantClosed (TopCat.ofHom (OpenBraid.frobenius (w := w))) × Bool)) (i r l : ℤ) :
    Nonempty (secondPage (L.map fun Z ↦ (preimageClosed _ (frobenius_comp_cut w) Z.1, Z.2))
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _)) i r l ≅
        secondPage L ((directPlus _ (frobenius_comp_cut w)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))) i r l) :=
  nonempty_secondPage_iso (TopCat.hom_ext (ContinuousMap.ext (ClosedBraid.base_isometries w)))
    (frobenius_comp_cut w) (isFibrewiseRetract_isometries w).preservesLocal
    (ClosedBraid.isIso_unit_isometries w ℂ) (b := TopCat.ofHom LineIsometries.base)
    LineIsometries.isClosedMap_base (LineIsometries.isFreeQuotient_base
      (X := TopCat.of (OpenBraid w)) _ _).isCompact_fibre L essImage_constant i r l

/-- The second page of the diagram of a closed braid, for given signs of the letters and the
constant sheaf that is shifted by `m` and twisted by `m / 2`. -/
theorem nonempty_secondPage_diagram_iso (s : Fin w.length → Bool) (m i r l : ℤ) :
    Nonempty (secondPage (φ := TopCat.ofHom DiagramSpace.frobenius)
      (List.ofFn fun a ↦ (⟨DiagramSpace.wall a, DiagramSpace.preimage_wall a⟩, s a))
        (twistedConstant _ m) i r l ≅
      secondPage (φ := TopCat.ofHom OpenBraid.frobenius)
        (List.ofFn fun a ↦ (⟨OpenBraid.wall a, OpenBraid.preimage_wall a⟩, s a))
          ((directPlus _ (frobenius_comp_cut w)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))) (i + m) (r + m) l) := by
  let L : List (InvariantClosed (TopCat.ofHom (OpenBraid.frobenius (w := w))) × Bool) :=
    List.ofFn fun a ↦ (⟨OpenBraid.wall a, OpenBraid.preimage_wall a⟩, s a)
  have h : (L.map fun Z ↦ (preimageClosed _ (frobenius_comp_cut w) Z.1, Z.2)).map
      (fun Z ↦ (preimageClosed _ (frobenius_comp_toClosedBraid w) Z.1, Z.2)) =
        List.ofFn fun a ↦ (⟨DiagramSpace.wall a, DiagramSpace.preimage_wall a⟩, s a) := by
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun a ↦ Prod.ext (Subtype.ext (Closeds.ext (Set.ext fun y ↦
      mem_wall_iff.symm))) rfl)
  rw [← h]
  obtain ⟨e₁⟩ := nonempty_secondPage_twistedConstant_iso ((L.map fun Z ↦
    (preimageClosed _ (frobenius_comp_cut w) Z.1, Z.2)).map
      (fun Z ↦ (preimageClosed _ (frobenius_comp_toClosedBraid w) Z.1, Z.2))) m i r l
  obtain ⟨e₂⟩ := nonempty_secondPage_constant_iso (frobenius_comp_toClosedBraid w)
    (isFibrewiseRetract_toClosedBraid w).preservesLocal (DiagramSpace.isIso_unit_toClosedBraid ℂ)
      (L.map fun Z ↦ (preimageClosed _ (frobenius_comp_cut w) Z.1, Z.2)) (i + m) (r + m) l
  obtain ⟨e₃⟩ := nonempty_secondPage_cut_iso w L (i + m) (r + m) l
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩

end FurtherNotions.WebsterWilliamson
