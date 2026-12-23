import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.CorepresentedFunctor
import Canon.Lemmas.InfinityCat.AdjointLifting.FunctorArrows
import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.UniversalArrowCancellation
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits

/-!
# Universal arrows out of colimits

Let `G : X ⟶ S` be a functor of quasicategories and let `x` be a colimit of a diagram in `S` all of
whose values have universal arrows to `G`.  If `X` has colimits of that shape, `x` has a universal
arrow to `G`, and these are the arrows that are, on the diagram, universal arrows followed by a
colimit cocone in `X`.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.14 and its proof.

## Main results

* `InfinityCat.isUniversalArrow_of_isColimitCocone`: universal arrows out of colimits, recognised.
* `InfinityCat.exists_isUniversalArrow_of_isColimitCocone`: they exist.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

noncomputable section

namespace InfinityCat

variable {K X S : SSet.{u}} [Quasicategory X] [Quasicategory S] {G : X ⟶ S}

omit [Quasicategory X] in
/-- A colimit cocone is a universal arrow to the constant diagrams. -/
theorem IsColimitCocone.isUniversalArrow_constFunctor {h : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌}
    (hh : IsColimitCocone h x) {v : ((ihom K).obj S) _⦋0⦌} (e : Edge v ((constFunctor K S).app _ x))
    (he : e.edge = mapSimplex h) : IsUniversalArrow (constFunctor K S) e := by
  have he' : e.edge = TwoCells.funSimplex h :=
    he.trans (TwoCells.funSimplex_eq_yonedaEquiv_curry h).symm
  have hv : v = MapEdge.mapVertex (ι₀ ≫ h) :=
    e.src_eq.symm.trans ((congrArg _ he').trans (MapEdge.mapEdge h rfl rfl).src_eq)
  subst hv
  exact FurtherNotions.GluedExcision.isUniversalArrow_of_isColimitCocone hh he'

/-- **Universal arrows out of colimits, recognised**: an arrow out of a colimit which is, on the
diagram, a family of universal arrows followed by a colimit cocone is universal. -/
theorem isUniversalArrow_of_isColimitCocone {y : K ⟶ S} {g : K ⟶ X} {H : K ⊗ Δ[1] ⟶ S}
    (h₀ : ι₀ ≫ H = y) (h₁ : ι₁ ≫ H = g ≫ G)
    (hu : ∀ k, IsUniversalArrow G (d := g.app _ k) (MapEdge.component H h₀ h₁ k))
    {h : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌} (hy : ι₀ ≫ h = y) (hh : IsColimitCocone h x)
    {c : K ⊗ Δ[1] ⟶ X} {m : X _⦋0⦌} (hg : ι₀ ≫ c = g) (hc : IsColimitCocone c m)
    (e : Edge x (G.app _ m)) (w₀ : ι₀ ≫ c ≫ G = g ≫ G) (w₁ : ι₁ ≫ c ≫ G = SSet.const (G.app _ m))
    (he : MapEdge.cls h hy hh.1 ≫ constCls K e = MapEdge.cls H h₀ h₁ ≫ MapEdge.cls (c ≫ G) w₀ w₁) :
    IsUniversalArrow G e := by
  obtain ⟨W, W₀, W₁, hW⟩ := MapEdge.exists_cls_eq (MapEdge.cls h hy hh.1 ≫ constCls K e)
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hW.symm
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ :=
    (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (he.symm.trans hW.symm)
  have hconst (Z : SSet.{u}) (z : Z _⦋0⦌) : mapVertex (SSet.const z) = (constFunctor K Z).app _ z :=
    (TwoCells.funSimplex_eq_yonedaEquiv_curry _).symm.trans (constFunctor_app z).symm
  have hG : constFunctor K X ≫ (ihom K).map G = G ≫ constFunctor K S := by
    rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]
  -- the two cocones as edges of the diagrams
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Edge (mapVertex g) ((constFunctor K X).app _ m),
      E₁.edge = mapSimplex c :=
    ⟨Edge.mk (mapSimplex c) (by rw [δ_one_mapSimplex, hg])
      (by rw [δ_zero_mapSimplex, hc.1, hconst]), rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : Edge (mapVertex y) ((constFunctor K S).app _ x),
      E₂.edge = mapSimplex h :=
    ⟨Edge.mk (mapSimplex h) (by rw [δ_one_mapSimplex, hy])
      (by rw [δ_zero_mapSimplex, hh.1, hconst]), rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E₃ : Edge (mapVertex y) ((constFunctor K S).app _ (G.app _ m)),
      E₃.edge = mapSimplex W :=
    ⟨Edge.mk (mapSimplex W) (by rw [δ_one_mapSimplex, W₀])
      (by rw [δ_zero_mapSimplex, W₁, hconst]), rfl⟩
  obtain ⟨E₄, hE₄⟩ : ∃ E₄ : Edge (mapVertex y) ((constFunctor K X ≫ (ihom K).map G).app _ m),
      E₄.edge = mapSimplex W :=
    ⟨E₃.ofEq rfl (by rw [hG]; rfl), hE₃⟩
  have h₄ : IsUniversalArrow (constFunctor K X ≫ (ihom K).map G) E₄ :=
    ComplementaryLemmas.isUniversalArrow_comp (isUniversalArrow_familyEdge H h₀ h₁ hu)
      (hc.isUniversalArrow_constFunctor E₁ hE₁) (Edge.CompStruct.mk (mapSimplex τ)
        ((δ_mapSimplex τ 2).trans (congrArg mapSimplex hτ₂))
        ((δ_mapSimplex τ 0).trans ((congrArg mapSimplex hτ₀).trans
          ((ihom_map_app_mapSimplex G c).symm.trans (congrArg _ hE₁.symm))))
        ((δ_mapSimplex τ 1).trans ((congrArg mapSimplex hτ₁).trans hE₄.symm)))
  refine (hh.isUniversalArrow_constFunctor E₂ hE₂).of_comp_of_compStruct
    ((FurtherNotions.GluedExcision.isUniversalArrow_congr hG (hE₄.trans hE₃.symm)).1 h₄)
    (Edge.CompStruct.mk (mapSimplex σ)
      ((δ_mapSimplex σ 2).trans ((congrArg mapSimplex hσ₂).trans hE₂.symm))
      ((δ_mapSimplex σ 0).trans ((congrArg mapSimplex hσ₀).trans ?_))
      ((δ_mapSimplex σ 1).trans ((congrArg mapSimplex hσ₁).trans hE₃.symm)))
  exact (TwoCells.funSimplex_eq_yonedaEquiv_curry _).symm.trans
    (constFunctor_app_edge K e.edge).symm

/-- **Universal arrows out of colimits exist**: a colimit of objects with universal arrows has
one. -/
theorem exists_isUniversalArrow_of_isColimitCocone (hX : HasColimitsOfShape K X)
    {h : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌} (hh : IsColimitCocone h x)
    (hu : ∀ k, ∃ (m : X _⦋0⦌) (e : Edge ((ι₀ ≫ h).app _ k) (G.app _ m)), IsUniversalArrow G e) :
    ∃ (m : X _⦋0⦌) (e : Edge x (G.app _ m)), IsUniversalArrow G e := by
  obtain ⟨g, H, h₀, h₁, hu⟩ := exists_diagram_of_isUniversalArrow _ hu
  obtain ⟨c, m, hg, hc⟩ := hX g
  obtain ⟨e, he⟩ := hh.exists_cls_comp_constCls_eq rfl hh.1 (MapEdge.cls H h₀ h₁ ≫
    MapEdge.cls (c ≫ G) (by rw [reassoc_of% hg]) (by rw [reassoc_of% hc.1, const_comp]))
  exact ⟨m, e, isUniversalArrow_of_isColimitCocone h₀ h₁ hu rfl hh hg hc e _ _ he⟩

end InfinityCat
