import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoherentThreeSimplex
import Canon.Lemmas.InfinityCat.PrLDuality.FamilySimplices

/-!
# Triangles of infinity-categories from natural equivalences

A natural equivalence is an edge of the space of functors, so two edges of the infinity-category
of infinity-categories out of one vertex and a functor that carries the first functor to the
second, up to natural equivalence, are two sides of a triangle whose third side has that functor.

## Main results

* `InfinityCat.CatTransfer.exists_sHomEdge_of_areNaturallyEquivalent`: the edge of the space.
* `InfinityCat.CatInfty.exists_triangle_of_areNaturallyEquivalent`: the triangle.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

open TwoCells (funSimplex δ_funSimplex)

/-- A homotopy with invertible components is an edge of the mapping space. -/
theorem CatTransfer.exists_sHomEdge_of_areNaturallyEquivalent {X Y : CatObj.{u}} {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent (X := X.carrier) (Y := Y.carrier) f g) :
    ∃ e : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have : Quasicategory Y.carrier := Y.toQCat.property
  have hv : ∀ k : X.carrier ⟶ Y.carrier,
      homEquiv' X.carrier Y.carrier k = MapEdge.mapVertex k := fun k => by
    apply Functor.functorHom_ext
    intro d p
    rfl
  have hF : IsInvertibleFamily H := fun c e => by
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective e
    let c' : X.carrier _⦋1⦌ := X.carrier.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c
    rcases (show φ = 𝟙 _ ∨ ∃ v, φ = SimplexCategory.const ⦋1⦌ ⦋1⦌ v from by
      rcases eq_or_ne (φ.toOrderHom 0) (φ.toOrderHom 1) with h | h
      · exact Or.inr ⟨φ.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
          fun i => by fin_cases i <;> simp [← h]))⟩
      · have h01 := φ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
        refine Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
        revert h h01
        generalize ha : φ.toOrderHom 0 = a
        generalize hb : φ.toOrderHom 1 = b
        fin_cases i <;> intro h h01 <;> fin_cases a <;> fin_cases b <;> simp_all)
      with rfl | ⟨v, rfl⟩
    · exact (isInvertibleEdge_iff_edge _).1 (hH c)
    · have key : H.app _ (c', SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ v)) =
          Y.carrier.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ v).op
            (H.app _ (c', SSet.stdSimplex.objEquiv.symm (𝟙 _))) := by
        refine Eq.trans ?_ (NatTrans.naturality_apply H (SimplexCategory.const ⦋1⦌ ⦋1⦌ v).op _)
        refine congrArg (H.app _) (Prod.ext ?_ ?_)
        · refine Eq.trans ?_ (Functor.map_comp_apply X.carrier _ _ c)
          exact congrArg (fun θ => X.carrier.map θ c) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
        · rfl
      exact key ▸ LocalizationExistence.isInvertibleEdge_degenerate _ v
  refine ⟨⟨funSimplex H, (funSimplex_mem_core_iff H).2 hF⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact (MapEdge.mapEdge H h₀ h₁).src_eq.trans (hv f).symm
  · exact (MapEdge.mapEdge H h₀ h₁).tgt_eq.trans (hv g).symm

/-- An edge of a coherent nerve is the edge of its arrow. -/
theorem Straightening.ofNerve_mk₁_of_arrowOfEdge {C : Type (u + 1)} [Category.{u} C]
    [SimplicialCategory C] {s : (SimplicialNerve C) _⦋1⦌} {P Q : C} {f : P ⟶ Q}
    (h : Straightening.arrowOfEdge s = Arrow.mk f) :
    (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = s := by
  refine Eq.trans ?_ (eq_ofOrderFunctor_mk₁ s).symm
  exact congrArg (fun a : Arrow C => ofOrderFunctor (down.{u} 1 ⋙ ComposableArrows.mk₁ a.hom))
    h.symm

/-- **Two edges and a natural equivalence of their functors give a triangle.** -/
theorem CatInfty.exists_triangle_of_areNaturallyEquivalent {x y z : CatInfty.{u} _⦋0⦌}
    (a : Edge x y) (c : Edge x z)
    {g : (show CatObj.{u} from EnrichedFunctor.obj y ⟨⟨0⟩⟩) ⟶ EnrichedFunctor.obj z ⟨⟨0⟩⟩}
    (h : AreNaturallyEquivalent (CatInfty.functor c).hom ((CatInfty.functor a).hom ≫ g)) :
    ∃ S : CatInfty.{u} _⦋2⦌, CatInfty.{u}.δ 2 S = a.edge ∧ CatInfty.{u}.δ 1 S = c.edge ∧
      Straightening.arrowOfEdge (C := CatObj.{u}) (CatInfty.{u}.δ 0 S) = Arrow.mk g := by
  obtain ⟨e, he₁, he₀⟩ := CatTransfer.exists_sHomEdge_of_areNaturallyEquivalent h
  refine ⟨triangle (show (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : CatObj.{u}) ⟶ _ from
    (CatInfty.functor a).hom) g e he₀, ?_, ?_, ?_⟩
  · exact (δ_two_triangle _ _ _ _).trans
      (Straightening.ofNerve_mk₁_of_arrowOfEdge (CatTransfer.arrowOfEdge_edge a))
  · refine (δ_one_triangle _ _ _ _).trans ?_
    exact (congrArg (fun k => (ofNerve CatObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ k))
      ((congrArg (homEquiv' _ _).symm he₁).trans (Equiv.symm_apply_apply _ _))).trans
      (Straightening.ofNerve_mk₁_of_arrowOfEdge (CatTransfer.arrowOfEdge_edge c))
  · refine (congrArg Straightening.arrowOfEdge (δ_zero_triangle _ _ _ _)).trans ?_
    exact congrArg Arrow.mk (underlying_ofOrderFunctor_map_edgePath _ _ _ _)

end InfinityCat
