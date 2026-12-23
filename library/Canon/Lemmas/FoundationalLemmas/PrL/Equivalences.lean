import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.CoherentThreeSimplex
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# The equivalences of `PrL` are the equivalences of infinity-categories

An edge of `PrL` is invertible exactly when the cocontinuous map that it is has an inverse up to
invertible natural transformations; the inverse is then cocontinuous as well.

## Main results

* `FoundationalLemmas.PrL.isInvertibleEdge_ofNerve_iff`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

namespace FoundationalLemmas.PrL

variable {X Y : PresentableObj.{w, u}}

/-- The ends of an edge of a mapping space of `PrL` are naturally equivalent maps. -/
theorem areNaturallyEquivalent_of_edge_mappingSpace {f g : X ⟶ Y} (e : (sHom X Y) _⦋1⦌)
    (h1 : (sHom X Y).δ 1 e = homEquiv' X Y f) (h0 : (sHom X Y).δ 0 e = homEquiv' X Y g) :
    AreNaturallyEquivalent (f.1 : X.carrier ⟶ Y.carrier) g.1 := by
  obtain ⟨e, he⟩ := e
  have hi : IsInvertibleEdge (SSet.Edge.mk' e) :=
    isInvertibleEdge_of_edge_eq (ConcreteCategory.congr_hom
      ((SimplicialCategory.sHom X.carrier Y.carrier).map_id (op ⦋1⦌)) _) (he.1 (𝟙 _))
  have key := areNaturallyEquivalent_of_isInvertibleEdge hi
  have q1 : (SimplicialCategory.sHom X.carrier Y.carrier).δ 1 e = homEquiv' _ _ f.1 :=
    congrArg Subtype.val h1
  have q0 : (SimplicialCategory.sHom X.carrier Y.carrier).δ 0 e = homEquiv' _ _ g.1 :=
    congrArg Subtype.val h0
  rw [q1, q0, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at key
  exact key

/-- Naturally equivalent cocontinuous maps are the ends of an edge of the mapping space. -/
theorem exists_edge_mappingSpace_of_areNaturallyEquivalent {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent (f.1 : X.carrier ⟶ Y.carrier) g.1) :
    ∃ s : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 s = homEquiv' X Y f ∧ (sHom X Y).δ 0 s = homEquiv' X Y g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have := MapEdge.isIso_cls H h₀ h₁ hH
  let e := MapEdge.mapEdge H h₀ h₁
  have he : InfinityCat.IsInvertibleEdge e :=
    (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 this)
  have hv : ∀ k : X.carrier ⟶ Y.carrier,
      homEquiv' X.carrier Y.carrier k = MapEdge.mapVertex k := fun k => by
    apply Functor.functorHom_ext
    intro d p
    rfl
  refine ⟨⟨e.edge, mem_mappingSpace_iff_exists.2 ⟨mem_core_of_isInvertibleEdge e he,
    SimplexCategory.δ 1, ?_⟩⟩, Subtype.ext (e.src_eq.trans (hv _).symm),
    Subtype.ext (e.tgt_eq.trans (hv _).symm)⟩
  rw [show (sHom X.carrier Y.carrier).map (SimplexCategory.δ (1 : Fin 2)).op e.edge =
    homEquiv' X.carrier Y.carrier f.1 from e.src_eq.trans (hv _).symm, Equiv.symm_apply_apply]
  exact f.2

/-- The edge of a cocontinuous map from the vertex of its source to that of its target. -/
noncomputable def edgeOf (f : X ⟶ Y) : Edge (X := InfinityCat.PrL.{w, u})
    ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X))
    ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm Y)) :=
  Edge.mk ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve _) (1 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve _) (0 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- An edge of `PrL` is invertible exactly when its map is an equivalence of
infinity-categories. -/
theorem isInvertibleEdge_ofNerve_iff (f : X ⟶ Y) :
    InfinityCat.IsInvertibleEdge (edgeOf f) ↔
      InfinityCat.IsEquivalence (f.1 : X.carrier ⟶ Y.carrier) := by
  have hid : ∀ Z : PresentableObj.{w, u},
      (Edge.id (X := InfinityCat.PrL.{w, u})
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm Z))).edge =
      (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 Z)) := fun Z =>
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve _) (0 : Fin 1) (nerveEquiv.symm Z)).symm.trans
      (congrArg _ (nerve.σ_zero_nerveEquiv_symm Z))
  constructor
  · rintro ⟨g, l, ⟨c⟩, ⟨d⟩⟩
    have hback : ∀ s : Edge (X := InfinityCat.PrL.{w, u})
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm Y))
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X)),
        ∃ k : Y ⟶ X, s.edge =
          (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ k) := fun s => by
      obtain ⟨A, B, k, hk⟩ : ∃ (A B : PresentableObj.{w, u}) (k : A ⟶ B), s.edge =
          (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ k) :=
        ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ s.edge⟩
      have h₁ : (CoherentNerve.ofNerve PresentableObj.{w, u}).app (op ⦋0⦌) (nerveEquiv.symm A) =
          (CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm Y) :=
        ((edgeOf k).src_eq).symm.trans ((congrArg _ hk.symm).trans s.src_eq)
      have h₀ : (CoherentNerve.ofNerve PresentableObj.{w, u}).app (op ⦋0⦌) (nerveEquiv.symm B) =
          (CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm X) :=
        ((edgeOf k).tgt_eq).symm.trans ((congrArg _ hk.symm).trans s.tgt_eq)
      obtain rfl := nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _ h₁)
      obtain rfl := nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _ h₀)
      exact ⟨k, hk⟩
    obtain ⟨g', hg⟩ := hback g
    obtain ⟨l', hl⟩ := hback l
    obtain ⟨a, ha₀, ha₁, -⟩ := CoherentNerve.exists_triangle_of_faces c.simplex f g' (𝟙 X)
      c.d₂ (c.d₀.trans hg) (c.d₁.trans (hid X))
    obtain ⟨b, hb₀, hb₁, -⟩ := CoherentNerve.exists_triangle_of_faces d.simplex l' f (𝟙 Y)
      (d.d₂.trans hl) d.d₀ (d.d₁.trans (hid Y))
    have h₁ : AreNaturallyEquivalent (𝟙 X.carrier) (f.1 ≫ g'.1) :=
      areNaturallyEquivalent_of_edge_mappingSpace a ha₁ ha₀
    have h₂ : AreNaturallyEquivalent (𝟙 Y.carrier) (l'.1 ≫ f.1) :=
      areNaturallyEquivalent_of_edge_mappingSpace b hb₁ hb₀
    refine ⟨inferInstance, inferInstance, g'.1, h₁, ?_⟩
    have i₁ := h₂.comp_right g'.1
    have i₂ := h₁.comp_left l'.1
    simp only [Category.id_comp, Category.assoc, Category.comp_id] at i₁ i₂
    exact ((i₁.trans i₂.symm).comp_right f.1).trans h₂.symm
  · intro hf
    obtain ⟨_, _, g, h₁, h₂⟩ := hf
    let g' : Y ⟶ X := ⟨g, IsEquivalence.preservesSmallColimits
      ⟨inferInstance, inferInstance, f.1, h₂.symm, h₁.symm⟩⟩
    obtain ⟨s, hs₁, hs₀⟩ :=
      exists_edge_mappingSpace_of_areNaturallyEquivalent (f := 𝟙 X) (g := f ≫ g') h₁
    obtain ⟨t, ht₁, ht₀⟩ :=
      exists_edge_mappingSpace_of_areNaturallyEquivalent (f := 𝟙 Y) (g := g' ≫ f) h₂.symm
    obtain ⟨e, he, hinv⟩ :=
      CoherentNerve.exists_invStruct_of_homotopies f g' s hs₁ hs₀ t ht₁ ht₀
    have : Quasicategory InfinityCat.PrL.{w, u} := quasicategory_prL
    exact isInvertibleEdge_of_edge_eq (f := e) he
      ((isInvertibleEdge_iff_edge (X := InfinityCat.PrL.{w, u}) e).2 ⟨hinv.some.ofEq rfl⟩)

end FoundationalLemmas.PrL
