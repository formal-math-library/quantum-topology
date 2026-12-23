import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Moving the field points of a prestack

Naturally equivalent families of points are pointwise isomorphic in the homotopy category of
points, compatibly with the images of edges, and every point is isomorphic there to the point of a
dg point.

## Main results

* `LanglandsSpectral.exists_natural_iso_of_areNaturallyEquivalent`: the isomorphisms.
* `LanglandsSpectral.exists_dgPoint_iso`: the dg point.
-/

universe u

open CategoryTheory SSet Simplicial Opposite DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **Naturally equivalent families of points** indexed by a category are isomorphic in the
homotopy category of points at each object, compatibly with the edges of the arrows. -/
theorem exists_natural_iso_of_areNaturallyEquivalent {C : Type (u + 1)} [Category.{u} C]
    {f g : (nerve C : SSet.{u + 1}) ⟶ Y.points} (h : AreNaturallyEquivalent f g) :
    ∃ a : ∀ A : C, hoObj (g.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) ≅
        hoObj (f.app (op ⦋0⦌) (ComposableArrows.mk₀ A)),
      ∀ (A A' : C) (m : A ⟶ A'),
        Truncated.HomotopyCategory.homMk ((nerve.edgeMk m).map g).toTruncated ≫ (a A').hom =
          (a A).hom ≫
            Truncated.HomotopyCategory.homMk ((nerve.edgeMk m).map f).toTruncated := by
  have := Prestack.pointSlice.quasicategory_base Y
  obtain ⟨θ⟩ := h.symm.nonempty_iso_hoFunctor
  exact ⟨fun A => θ.app (hoObj (ComposableArrows.mk₀ A)), fun A A' m =>
    θ.hom.naturality (Truncated.HomotopyCategory.homMk (nerve.edgeMk m).toTruncated)⟩

/-- **Every point is isomorphic to the point of a dg point.** -/
theorem exists_dgPoint_iso [Algebra ℚ k] (y : Y.points _⦋0⦌) :
    ∃ w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (hoObj w.1.1 ≅ hoObj y) := by
  obtain ⟨w, j, hj⟩ := Prestack.exists_dgPoint_model (isEquivalence_toAnimated k) y
  exact ⟨w, Prestack.nonempty_iso_of_isInvertibleEdge j hj⟩

end LanglandsSpectral

end
