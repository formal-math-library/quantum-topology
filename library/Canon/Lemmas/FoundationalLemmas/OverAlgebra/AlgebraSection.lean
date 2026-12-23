import Canon.AlgebraicTopology.Quasicategory.Algebra.BimoduleOperad
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.NerveHornUnique
import Canon.Lemmas.InfinityCat.BMInert
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.SSet.ArrowVertex

/-!
# The algebras of a section over the bimodule operad

For a functor `P : E ⥤ BM` with a section `Φ` that sends inert maps to maps coCartesian over
pointed finite sets, the restrictions of `Φ` to the two algebra colours are algebras.

* `FoundationalLemmas.OverAlgebra.InertSection`: such a section.
* `FoundationalLemmas.OverAlgebra.algebraOfSection`: the algebra in an algebra colour.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable {E : Type} [Category.{0} E] (P : E ⥤ BM) (Φ : BM ⥤ E)

/-- The map of nerves of a functor to `BM^⊗`. -/
abbrev overBM : SSet.uliftFunctor.{u}.obj (nerve E) ⟶ bmNerve.{u} :=
  SSet.uliftFunctor.map (nerveMap P)

/-- The map of nerves of a section. -/
abbrev sectionNerve : bmNerve.{u} ⟶ SSet.uliftFunctor.{u}.obj (nerve E) :=
  SSet.uliftFunctor.map (nerveMap Φ)

/-- A section of `P` that sends inert maps to maps coCartesian over pointed finite sets. -/
structure InertSection : Prop where
  /-- It is a section. -/
  comp_eq : Φ ⋙ P = 𝟭 BM
  /-- It sends inert maps to coCartesian maps. -/
  existsUnique : ∀ ⦃x y : BM⦄ (f : x ⟶ y),
    FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f) → ∀ ⦃z : E⦄ (g : Φ.obj x ⟶ z)
      (w : (P ⋙ BM.toAss ⋙ Ass.toFinPointed).obj (Φ.obj y) ⟶
        (P ⋙ BM.toAss ⋙ Ass.toFinPointed).obj z),
      (P ⋙ BM.toAss ⋙ Ass.toFinPointed).map (Φ.map f) ≫ w =
        (P ⋙ BM.toAss ⋙ Ass.toFinPointed).map g →
      ∃! h : Φ.obj y ⟶ z, (P ⋙ BM.toAss ⋙ Ass.toFinPointed).map h = w ∧ Φ.map f ≫ h = g

variable {P Φ}

/-- The nerve of the section lies over `BM^⊗`. -/
theorem InertSection.over (h : InertSection P Φ) : sectionNerve.{u} Φ ≫ overBM P = 𝟙 _ := by
  refine (SSet.uliftFunctor.map_comp _ _).symm.trans ((congrArg SSet.uliftFunctor.map
    (show nerveMap Φ ≫ nerveMap P = nerveMap (𝟭 BM) from ?_)).trans rfl)
  rw [← h.comp_eq]
  rfl

/-- An inert map of `BM^⊗` stays inert under the section and the projection. -/
theorem InertSection.inert_map (h : InertSection P Φ) {x y : BM} (f : x ⟶ y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f)) :
    FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map (P.map (Φ.map f))) := by
  have key : ∀ F : BM ⥤ BM, F = 𝟭 BM →
      FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map (F.map f)) := by
    rintro F rfl
    exact hf
  exact key (Φ ⋙ P) h.comp_eq

/-- The section sends inert maps to maps coCartesian over `BM^⊗`. -/
theorem InertSection.existsUnique_over (h : InertSection P Φ) {x y : BM} (f : x ⟶ y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f)) ⦃z : E⦄ (g : Φ.obj x ⟶ z)
    (w : P.obj (Φ.obj y) ⟶ P.obj z) (hw : P.map (Φ.map f) ≫ w = P.map g) :
    ∃! k : Φ.obj y ⟶ z, P.map k = w ∧ Φ.map f ≫ k = g := by
  have hw' : (BM.toAss ⋙ Ass.toFinPointed).map (P.map (Φ.map f)) ≫
      (BM.toAss ⋙ Ass.toFinPointed).map w = (BM.toAss ⋙ Ass.toFinPointed).map (P.map g) := by
    rw [← Functor.map_comp, hw]
  obtain ⟨k, ⟨hk, hfk⟩, hu⟩ := h.existsUnique f hf g ((BM.toAss ⋙ Ass.toFinPointed).map w) hw'
  refine ⟨k, ⟨?_, hfk⟩, fun k' hk' =>
    hu k' ⟨congrArg (fun a => (BM.toAss ⋙ Ass.toFinPointed).map a) hk'.1, hk'.2⟩⟩
  exact (BMInert.bm_isCoCartesian_of_inert _ (h.inert_map f hf) (P.map g) _ hw').unique
    ⟨hk, by rw [← P.map_comp, hfk]⟩ ⟨rfl, hw⟩

/-- The section sends an inert edge to one coCartesian over `BM^⊗` whose morphism cancels. -/
theorem InertSection.edge (h : InertSection P Φ) (e : bmNerve.{u} _⦋1⦌)
    (he : FinPointed.inert (bmProj.app _ e).down.hom) :
    IsInertOver (overBM P ≫ bmProj) ((sectionNerve Φ).app _ e) ∧
      InfinityCat.IsCoCartesianEdge (overBM P) ((sectionNerve Φ).app _ e) ∧
      CancelsOver P ((sectionNerve Φ).app _ e) := by
  have hv : (overBM P ≫ bmProj).app _ ((sectionNerve Φ).app _ e) = bmProj.app _ e :=
    congrArg (fun φ : bmNerve.{u} ⟶ bmNerve.{u} => bmProj.app (op ⦋1⦌) (φ.app _ e)) h.over
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hedge : (sectionNerve Φ).app _ (ULift.up (ComposableArrows.mk₁ f) : bmNerve.{u} _⦋1⦌) =
      (ULift.up (ComposableArrows.mk₁ (Φ.map f)) :
        (SSet.uliftFunctor.{u}.obj (nerve E)) _⦋1⦌) :=
    congrArg ULift.up (nerveMap_app_mk₁ Φ f)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hv]
    exact he
  · rw [hedge]
    exact isCocartesianEdge_uliftFunctor_nerveMap (P ⋙ BM.toAss ⋙ Ass.toFinPointed) _
      (h.existsUnique f he)
  · rw [hedge]
    intro n σ₀ τ hτ hσ₀
    obtain ⟨⟨l⟩⟩ :=
      isCocartesianEdge_uliftFunctor_nerveMap.{u} P _ (h.existsUnique_over f he) n σ₀ τ
      hσ₀ ⟨hτ⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  · rw [hedge]
    intro z g g' hP hg
    exact (h.existsUnique_over f he (Φ.map f ≫ g) (P.map g) (P.map_comp _ _).symm).unique
      ⟨rfl, rfl⟩ ⟨hP.symm, hg.symm⟩

variable (h : InertSection P Φ)

/-- The map of the algebra of a section. -/
abbrev algebraMapOf (Φ : BM ⥤ E) (c : Fin 2) : assNerve.{u} ⟶ SSet.uliftFunctor.{u}.obj (nerve E) :=
  bmAlgColour c ≫ sectionNerve Φ

include h in
/-- The map of the algebra lies over its colour. -/
theorem algebraMapOf_over (c : Fin 2) : algebraMapOf.{u} Φ c ≫ overBM P = bmAlgColour c := by
  rw [algebraMapOf, Category.assoc, h.over, Category.comp_id]

/-- The algebra of a section in an algebra colour. -/
def algebraOfSection (c : Fin 2) : (bmSideAlgebras (overBM.{u} P) c : SSet.{u}) _⦋0⦌ :=
  ⟨SSet.yonedaEquiv (pullback.lift (curry (fst assNerve.{u} Δ[0] ≫ algebraMapOf Φ c)) (𝟙 _) (by
      rw [Category.id_comp, ← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
        Equiv.symm_apply_apply,
        ← curry_natural_right, Category.assoc, algebraMapOf_over h])),
    SSet.ArrowVertex.mem_largestWith_zero.2 fun e he => by
      rw [relativeFunctorSpace.toHom, homOfVertex, ← SSet.yonedaEquiv_comp,
        Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]
      exact (h.edge _ he.1).1⟩

/-- The map of the algebra of a section. -/
theorem toHom_algebraOfSection (c : Fin 2) :
    relativeFunctorSpace.toHom ((bmSideAlgebras (overBM.{u} P) c).ι.app _
      (algebraOfSection h c)) = algebraMapOf Φ c := by
  change relativeFunctorSpace.toHom (SSet.yonedaEquiv _) = _
  rw [relativeFunctorSpace.toHom, homOfVertex, ← SSet.yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

end FoundationalLemmas.OverAlgebra

end
