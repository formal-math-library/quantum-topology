import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Representable presheaves of a simplicial set have points

Under a Yoneda embedding of a simplicial set the value at a vertex of its representable presheaf
has a point, the one of the identity.

See more: Lurie, *Higher topos theory*, Section 5.1.3.

## Main results

* `FurtherTheory.exists_pointed_value_of_isSimplicialSetYonedaEmbedding`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace FurtherTheory

open InfinityFoundations

variable {S C : SSet.{w + 1}}

/-- The adjoint of a map to presheaves composed with restriction along `f` is the adjoint
composed with `f` in both variables. -/
theorem adjointFunctor_comp_restriction (f : S ⟶ C) (j : C ⟶ presheaves.{w} C) :
    adjointFunctor (f ≫ j ≫ (pre (opFunctor.map f)).app kanComplexNerve.{w}) =
      (opFunctor.map f ⊗ₘ f) ≫ adjointFunctor j := by
  have e : ∀ {A : SSet.{w + 1}} (g : A ⟶ presheaves.{w} A),
      adjointFunctor g = MonoidalClosed.uncurry g := fun g => by
    rw [MonoidalClosed.uncurry_eq]
    rfl
  rw [e, e, uncurry_natural_left, uncurry_natural_left, MonoidalClosed.uncurry_pre,
    whisker_exchange_assoc, MonoidalCategory.tensorHom_def', MonoidalClosed.uncurry_eq,
    Category.assoc]

/-- An edge lies over its source and its target in the twisted diagonal. -/
theorem twistedDiagonal_app_edge {a b : C _⦋0⦌} (e : Edge a b) :
    (twistedDiagonal C).app (op ⦋0⦌) e.edge = (opObjEquiv.symm a, b) := by
  refine Prod.ext (Eq.trans ?_ e.src_eq) (Eq.trans ?_ e.tgt_eq)
  · have h : (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj ⦋0⦌) ⦋0⦌ :
        ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 1 := by
      ext i; fin_cases i; rfl
    change C.map (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj ⦋0⦌) ⦋0⦌ :
      ⦋0⦌ ⟶ ⦋1⦌).op e.edge = _
    rw [h]
    rfl
  · have h : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 0 := by
      ext i; fin_cases i; rfl
    change C.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌).op e.edge = _
    rw [h]
    rfl

/-- The value at a vertex of the representable presheaf of that vertex has a point. -/
theorem exists_pointed_value_of_isSimplicialSetYonedaEmbedding {y : S ⟶ presheaves.{w} S}
    (h : IsSimplicialSetYonedaEmbedding y) (s : S _⦋0⦌) :
    ∃ t, pointedSpacesProjection.{w}.app _ t =
      (adjointFunctor y).app (op ⦋0⦌) (opObjEquiv.symm s, s) := by
  obtain ⟨C, f, j, hC, -, -, ⟨-, χ, hχ⟩, hy⟩ := h
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  let e : (edgewiseSubdivision.obj C) _⦋0⦌ := (Edge.id (f.app _ s)).edge
  have he := twistedDiagonal_app_edge (Edge.id (f.app _ s))
  let t₀ := (pullback.snd (adjointFunctor j) pointedSpacesProjection.{w}).app _ (χ.app _ e)
  have ht₀ : pointedSpacesProjection.{w}.app _ t₀ =
      (adjointFunctor (f ≫ j ≫ (pre (opFunctor.map f)).app kanComplexNerve.{w})).app _
        (opObjEquiv.symm s, s) := by
    rw [adjointFunctor_comp_restriction]
    have h₁ := (ConcreteCategory.congr_hom (NatTrans.congr_app hχ.1 (op ⦋0⦌)) e).trans he
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := adjointFunctor j) (g := pointedSpacesProjection.{w})) (op ⦋0⦌)) (χ.app _ e)).symm.trans
        (congrArg (fun z => (adjointFunctor j).app (op ⦋0⦌) z) h₁)
  let c : S.op _⦋0⦌ := opObjEquiv.symm s
  have hval : ∀ g : S ⟶ presheaves.{w} S, (g ≫ evalAt kanComplexNerve.{w} c).app _ s =
      (adjointFunctor g).app (op ⦋0⦌) (c, s) := fun g => by
    change ((ihom.ev S.op).app kanComplexNerve.{w}).app (op ⦋0⦌)
        ((SSet.const c).app (op ⦋0⦌) (g.app (op ⦋0⦌) s), g.app (op ⦋0⦌) s) =
      ((ihom.ev S.op).app kanComplexNerve.{w}).app (op ⦋0⦌) (c, g.app (op ⦋0⦌) s)
    rw [SSet.const_app_vertex]
  obtain ⟨a, ha⟩ := (hy.comp_right (evalAt kanComplexNerve.{w} c)).exists_edge s
  have hq : SSet.leftFibrations pointedSpacesProjection.{w} :=
    InfinityCat.altSlice.leftFibrations_forget _
  obtain ⟨b, -, hb⟩ := hq.exists_edge_to_of_invertible t₀ a.edge
    (a.tgt_eq.trans ((hval _).trans ht₀.symm)) ((InfinityCat.isInvertibleEdge_iff_edge _).1 ha)
  exact ⟨_, ((δ_naturality_apply pointedSpacesProjection 1 b).trans (congrArg _ hb)).trans
    (a.src_eq.trans (hval y))⟩

end FurtherTheory
