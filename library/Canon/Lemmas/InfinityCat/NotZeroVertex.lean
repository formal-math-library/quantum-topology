import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# A criterion for a vertex that is not zero

If an infinity-category is equivalent to one with two parallel edges that a map to the nerve of a
category separates, then some vertex of it is not a zero vertex.

## Main result

* `InfinityCat.exists_not_isZeroVertex_of_isEquivalence`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- Arrows of a category that a faithful functor sends to the same arrow, with the same ends, are
equal. -/
theorem composableArrows_one_ext_of_faithful {C D : Type u} [Category.{u} C] [Category.{u} D]
    (Φ : C ⥤ D) [Φ.Faithful] {a b : ComposableArrows C 1} (h₀ : a.obj 0 = b.obj 0)
    (h₁ : a.obj 1 = b.obj 1) (h : a ⋙ Φ = b ⋙ Φ) : a = b := by
  refine ComposableArrows.ext₁ h₀ h₁ (Φ.map_injective ?_)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h (homOfLE (Fin.zero_le _))

/-- If a map to the nerve of a category separates two parallel edges of `Y`, an infinity-category
equivalent to `Y` has a vertex that is not zero. -/
theorem exists_not_isZeroVertex_of_isEquivalence {X Y : SSet.{u}} {e : X ⟶ Y}
    (he : IsEquivalence e) {D : Type u} [Category.{u} D] (G : Y ⟶ nerve D) {x y : Y _⦋0⦌}
    (E₀ E₁ : Edge x y) (hG : G.app _ E₀.edge ≠ G.app _ E₁.edge) :
    ∃ M, ¬ IsZeroVertex X M := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hX := he.1
  have hY := he.2.1
  obtain ⟨i, -, hi⟩ := he.2.2
  obtain ⟨θ⟩ := hi.nonempty_iso_hoFunctor
  let ηX := nerveAdjunction.unit.app X
  let ηY := nerveAdjunction.unit.app Y
  let Φ := (hoFunctor.map (i ≫ e)).toFunctor
  have : Φ.Faithful :=
    have : (hoFunctor.map (𝟙 Y)).toFunctor.Faithful := by
      rw [hoFunctor.map_id]
      exact inferInstanceAs (𝟭 _).Faithful
    Functor.Faithful.of_iso θ.symm
  have hXe : ηX.app _ (i.app _ E₀.edge) = ηX.app _ (i.app _ E₁.edge) :=
    congrArg Edge.edge (nerve.homEquiv.injective
      (map_edge_eq_of_trivialFibrations_toUnit_homSpace ((h _).1 _) ηX (E₀.map i) (E₁.map i)))
  have hnat : ∀ s : Y _⦋1⦌, ηY.app _ ((i ≫ e).app _ s) =
      (nerveMap Φ).app _ (ηY.app _ s) := fun s =>
    congrArg (fun m => m.app _ s) (nerveAdjunction.unit.naturality (i ≫ e))
  have hY' : ηY.app _ E₀.edge = ηY.app _ E₁.edge := by
    refine composableArrows_one_ext_of_faithful Φ ?_ ?_ ?_
    · refine congrArg (fun z : (nerve (hoFunctor.obj Y)) _⦋0⦌ => z.obj 0)
        ((E₀.map ηY).src_eq.trans (E₁.map ηY).src_eq.symm)
    · refine congrArg (fun z : (nerve (hoFunctor.obj Y)) _⦋0⦌ => z.obj 0)
        ((E₀.map ηY).tgt_eq.trans (E₁.map ηY).tgt_eq.symm)
    · refine (hnat E₀.edge).symm.trans (Eq.trans ?_ (hnat E₁.edge))
      have hn : ∀ s : X _⦋1⦌, ηY.app _ (e.app _ s) =
          (nerveFunctor.map (hoFunctor.map e)).app _ (ηX.app _ s) := fun s =>
        congrArg (fun m => m.app _ s) (nerveAdjunction.unit.naturality e)
      exact (hn _).trans ((congrArg ((nerveFunctor.map (hoFunctor.map e)).app _) hXe).trans
        (hn _).symm)
  apply hG
  have hfac : G = ηY ≫ nerveFunctor.map ((nerveAdjunction.homEquiv Y (Cat.of D)).symm G) := by
    exact ((nerveAdjunction.homEquiv Y (Cat.of D)).apply_symm_apply G).symm.trans
      (Adjunction.homEquiv_unit _ _ _ _)
  rw [hfac]
  exact congrArg ((nerveFunctor.map ((nerveAdjunction.homEquiv Y (Cat.of D)).symm G)).app _) hY'

end InfinityCat
