import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion

/-!
# Final spaces and pullback squares of spaces under equivalences

The final objects of the infinity-category of spaces are the contractible Kan complexes, and a
cylinder of squares of spaces whose maps at the corners are homotopy equivalences has a pullback
square at one end exactly when it has one at the other.

## Main results

* `isHomTerminal_iff_exists_contraction`
* `isHomotopyEquivalence_edgeMap_iff`
* `isPullbackSquare_iff_of_cylinder`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat
open InfinityCat.SpacesProduct (edgeOfHom exists_edgeOfHom_eq exists_vertexOf_eq)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- An object of spaces is final exactly when its Kan complex is contractible. -/
theorem isHomTerminal_iff_exists_contraction
    (v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) :
    IsHomTerminal SSet.infinityCategoryOfSpaces.{u} v ↔
      ∃ x : (InfinityCat.vertexKan v).obj _⦋0⦌,
        Nonempty (SSet.Homotopy (SSet.const x) (𝟙 (InfinityCat.vertexKan v).obj)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  rw [← isStronglyFinal_iff_isHomTerminal]
  constructor
  · intro hv
    have hp := (isStronglyFinal_iff_isHomTerminal (Y := SSet.infinityCategoryOfSpaces.{u})
      SSet.kanComplexNerve.point.{u}).2 SSet.isHomTerminal_pt.{u}
    obtain ⟨e⟩ := hp.nonempty_edge v
    obtain ⟨f, g, ⟨H⟩, -⟩ :=
      exists_isHomotopyEquivalence_of_isInvertibleEdge (hv.isInvertibleEdge hp e)
    refine ⟨g.app _ (stdSimplex.obj₀Equiv.symm 0), ⟨SSet.RelativeMorphism.Homotopy.mk H.h
      (H.h₀.trans ?_) H.h₁ H.rel⟩⟩
    have hg : g = SSet.const (g.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
      SSet.yonedaEquiv.injective ((congrArg (g.app _)
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))).trans
          (SSet.yonedaEquiv_const _).symm)
    exact (congrArg (f.hom ≫ ·) hg).trans (SSet.comp_const _ _)
  · rintro ⟨x, ⟨H⟩⟩
    refine isStronglyFinal_of_contractible ⟨SSet.const x, ⟨SSet.RelativeMorphism.Homotopy.mk H.h
      (H.h₀.trans (SSet.comp_const _ _).symm) H.h₁ H.rel⟩, ⟨SSet.RelativeMorphism.Homotopy.ofEq
        (congrArg SSet.RelativeMorphism.botEquiv.symm (toUnit_unique _ _))⟩⟩

/-- A map of Kan complexes gives an invertible edge of spaces exactly when it is a homotopy
equivalence. -/
theorem isInvertibleEdge_edgeOfHom_iff {X Y : InfinityCat.Kan.{u}} (f : X ⟶ Y) :
    SSet.IsInvertibleEdge SSet.infinityCategoryOfSpaces.{u} (edgeOfHom f).edge ↔
      InfinityCat.IsHomotopyEquivalence f.hom := by
  refine ⟨fun h => ?_, fun h => InfinityCat.isInvertibleEdge_ofNerve f h⟩
  have hi : IsIso (homotopyHom (edgeOfHom f)) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk (edgeOfHom f)).1 h
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (inv (homotopyHom (edgeOfHom f)))
  obtain ⟨g, rfl⟩ := exists_edgeOfHom_eq v
  have hg : homotopyHom (edgeOfHom g) = inv (homotopyHom (edgeOfHom f)) := hv
  have hid : ∀ Z : InfinityCat.Kan.{u}, homotopyHom (edgeOfHom (𝟙 Z)) = 𝟙 _ := fun Z => by
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _)
    refine congrArg homotopyHom (SSet.Edge.ext ?_)
    exact (congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app _)
      (nerve.σ₀_mk₀_eq Z).symm).trans
        (NatTrans.naturality_apply (CoherentNerve.ofNerve InfinityCat.Kan.{u})
          (SimplexCategory.σ 0).op _)
  refine ⟨g.hom, (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff (f ≫ g) (𝟙 X)).1 ?_,
    (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff (g ≫ f) (𝟙 Y)).1 ?_⟩ <;>
    rw [← SpacesProduct.homotopyHom_edgeOfHom_comp, hg, hid]
  · exact IsIso.hom_inv_id _
  · exact IsIso.inv_hom_id _

/-- An edge of spaces is invertible exactly when its map is a homotopy equivalence. -/
theorem isHomotopyEquivalence_edgeMap_iff (σ : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌) :
    InfinityCat.IsHomotopyEquivalence (SSet.infinityCategoryOfSpaces.edgeMap σ) ↔
      SSet.IsInvertibleEdge SSet.infinityCategoryOfSpaces.{u} σ := by
  obtain ⟨X, hX⟩ := exists_vertexOf_eq (SSet.infinityCategoryOfSpaces.{u}.δ 1 σ)
  obtain ⟨Y, hY⟩ := exists_vertexOf_eq (SSet.infinityCategoryOfSpaces.{u}.δ 0 σ)
  obtain ⟨f, hf⟩ := exists_edgeOfHom_eq (SSet.Edge.mk σ hX.symm hY.symm)
  obtain rfl : σ = (edgeOfHom f).edge := (congrArg SSet.Edge.edge hf).symm
  rw [isInvertibleEdge_edgeOfHom_iff, DerivedGeometry.edgeMap_edgeOfHom]
  rfl

/-- Squares of spaces joined by a cylinder of equivalences are pullback squares together. -/
theorem isPullbackSquare_iff_of_cylinder
    {s t : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (H : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u})
    (h₀ : ι₀ ≫ H = s) (h₁ : ι₁ ≫ H = t)
    (hH : ∀ i j : Fin 2, IsHomotopyEquivalence (SSet.infinityCategoryOfSpaces.edgeMap
      (SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex i j)) (𝟙 Δ[1]) ≫ H)))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map t) ((unitSquareTriangle 1 0).map t) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let C := SSet.infinityCategoryOfSpaces.{u}
  let e : Edge (homVertexEquiv _ C s) (homVertexEquiv _ C t) :=
    Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry H))
      (by
        rw [δ_one_yonedaEquiv, ← (homVertexEquiv _ C).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
          Equiv.symm_apply_apply]
        exact h₀)
      (by
        rw [δ_zero_yonedaEquiv, ← (homVertexEquiv _ C).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
          Equiv.symm_apply_apply]
        exact h₁)
  have he : ((ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj C).IsInvertibleEdge e.edge :=
    isInvertibleEdge_curry_of_components H fun v => by
      obtain ⟨i, j, rfl⟩ := exists_eq_unitSquareVertex v
      exact (isHomotopyEquivalence_edgeMap_iff _).1 (hH i j)
  refine ⟨fun hs => ?_, isPullbackSquare_of_invertible e he⟩
  obtain ⟨I⟩ := he
  refine isPullbackSquare_of_invertible (I.inv.ofEq e.tgt_eq e.src_eq) ?_ hs
  exact ⟨({ inv := Edge.mk' e.edge, homInvId := I.invHomId, invHomId := I.homInvId } :
    I.inv.InvStruct).ofEq rfl⟩

end FoundationalLemmas.SigmaInfinity

end
