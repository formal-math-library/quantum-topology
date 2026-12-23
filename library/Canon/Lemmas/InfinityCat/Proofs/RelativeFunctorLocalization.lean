import Canon.Bridge.Proofs.InfinityCat.RelativeCategoryLocalization
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Projection
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Functors that give the same localization

Let `j : D ⥤ D'` be a functor that sends a class `W` of arrows to a class `W'`, and suppose that it
induces weak equivalences on the levels of the classification diagrams, that is on the categories of
chains of every length, with transformations in the classes.  Then `j` followed by a localization at
`W'` is a localization at `W`.

See more: Mazel-Gee, *The universality of the Rezk nerve*, Theorem 3.8.

## Main results

* `InfinityCat.exists_extension_of_chainsMap`
* `InfinityCat.areNaturallyEquivalent_of_chainsMap`
* `InfinityCat.isLocalizationAt_of_chainsMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable {D D' : Type u} [SmallCategory D] [SmallCategory D'] {W : MorphismProperty D}
  [W.IsMultiplicative] {W' : MorphismProperty D'} [W'.IsMultiplicative] (j : D ⥤ D')
  (hj : W ≤ W'.inverseImage j) {V : SSet.{u}}

/-- A functor that respects the classes, on classification diagrams. -/
def chainsMap : W.nerveClassificationDiagram ⟶ W'.nerveClassificationDiagram where
  app _ := nerveMap
    { obj := fun c => ⟨c.obj ⋙ j⟩
      map := fun f => ⟨Functor.whiskerRight f.hom j, fun i => hj _ (f.property i)⟩
      map_id := fun _ => WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ => j.map_id _))
      map_comp := fun _ _ =>
        WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ => j.map_comp _ _)) }
  naturality _ _ _ := rfl

theorem constantRow_comp_chainsMap :
    constantRow W ≫ chainsMap j hj = rowZeroMap (nerveMap j) ≫ constantRow W' := by
  refine NatTrans.ext (funext fun m => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i i' f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact WideSubcategory.hom_ext _ (NatTrans.ext (funext fun _ => j.map_id _))

theorem whiskerLeft_chainsMap_comp_evalChain (m : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.{u}.obj m.unop ◁ (chainsMap j hj).app m ≫ evalChain W' m =
      evalChain W m ≫ nerveMap j := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i i' f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (j.map_comp _ _).symm

theorem chainsMap_comp_classificationMap [Quasicategory V] {g : nerve D' ⟶ V}
    (hg : ∀ ⦃x y : D'⦄ (f : x ⟶ y), W' f →
      IsInvertibleEdge (Edge.mk' (g.app _ (ComposableArrows.mk₁ f))))
    (hg' : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' ((nerveMap j ≫ g).app _ (ComposableArrows.mk₁ f)))) :
    chainsMap j hj ≫ classificationMap g hg = classificationMap (nerveMap j ≫ g) hg' := by
  refine NatTrans.ext (funext fun m => ?_)
  refine (cancel_mono (core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V)).ι).1 ?_
  show (chainsMap j hj).app m ≫ curry (evalChain W' m ≫ g) = curry (evalChain W m ≫ nerveMap j ≫ g)
  rw [← curry_natural_left, ← Category.assoc, whiskerLeft_chainsMap_comp_evalChain, Category.assoc]

/-- Let a map of two variables invert an edge of the second variable at all vertices of the first.
If it inverts an edge of the first variable at the source of this edge, then also at its target. -/
theorem isInvertibleEdge_of_pairEdge {A B : SSet.{u}} [Quasicategory V] (p : A ⊗ B ⟶ V)
    {a a' : A _⦋0⦌} {b b' : B _⦋0⦌} (i : Edge a a') (q : Edge b b')
    (hq : ∀ k, V.IsInvertibleEdge ((pairEdge (Edge.id k) q).map p).edge)
    (hi : V.IsInvertibleEdge ((pairEdge i (Edge.id b)).map p).edge) :
    V.IsInvertibleEdge ((pairEdge i (Edge.id b')).map p).edge := by
  rw [isInvertibleEdge_iff_isIso_homMk] at hi ⊢
  have := fun k => (isInvertibleEdge_iff_isIso_homMk _).1 (hq k)
  exact IsIso.of_isIso_fac_left (hh := @IsIso.comp_isIso _ _ _ _ _ _ _ hi (this _))
    (homMk_square p i q).symm

/-- The map underlying a map of the classification diagram into a classifying diagram inverts the
class. -/
theorem isInvertibleEdge_diagonalMap_constantRow [Quasicategory V]
    (h : W'.nerveClassificationDiagram ⟶ classifyingDiagram V) ⦃x y : D'⦄ (f : x ⟶ y) (hf : W' f) :
    IsInvertibleEdge (Edge.mk' ((diagonalMap (constantRow W' ≫ h)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f))) := by
  let N : SSet.{u} := W'.nerveClassificationDiagram.obj (op ⦋1⦌)
  let φ : N ⟶ (ihom (SSet.stdSimplex.{u}.obj ⦋1⦌)).obj V := h.app (op ⦋1⦌) ≫ Subcomplex.ι _
  let t : (SSet.stdSimplex.{u}.obj ⦋1⦌) _⦋1⦌ := (SSet.stdSimplex.objEquiv (n := ⦋1⦌)).symm (𝟙 _)
  let c₀ : WideSubcategory (W'.functorCategory (Fin 2)) := ⟨ComposableArrows.mk₁ (𝟙 x)⟩
  let c₁ : WideSubcategory (W'.functorCategory (Fin 2)) := ⟨ComposableArrows.mk₁ f⟩
  let ε : c₀ ⟶ c₁ := ⟨ComposableArrows.homMk₁ (𝟙 x) f rfl, fun i => match i with
    | 0 => W'.id_mem x
    | 1 => hf⟩
  have hval (c : WideSubcategory (W'.functorCategory (Fin 2))) :
      (diagonalMap (constantRow W' ≫ h)).app (op ⦋1⦌) c.obj =
        (uncurry φ).app (op ⦋1⦌) (t, N.σ 0 (ComposableArrows.mk₀ c)) := by
    have hp : uncurry φ = SSet.stdSimplex.{u}.obj ⦋1⦌ ◁ φ ≫ evalSimplex ⦋1⦌ V := by
      rw [evalSimplex, ← uncurry_natural_left, Category.comp_id]
    have e : N.σ 0 (ComposableArrows.mk₀ c) = ((constantRow W').app (op ⦋1⦌)).app (op ⦋1⦌) c.obj :=
      (nerve.σ₀_mk₀_eq c).trans (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rw [e, hp]
    rfl
  refine (isInvertibleEdge_iff_edge _).2 ((congrArg V.IsInvertibleEdge (hval c₁)).mpr
    (isInvertibleEdge_of_pairEdge (uncurry φ) (Edge.mk' t) (nerve.edgeMk ε) (fun k => ?_) ?_))
  · let y := (h.app (op ⦋1⦌)).app (op ⦋1⦌) (ComposableArrows.mk₁ ε)
    have hy : IsInvertibleEdge (Edge.mk' y.1) :=
      isInvertibleEdge_of_edge_eq (f' := Edge.mk' y.1)
        (((ihom (SSet.stdSimplex.{u}.obj ⦋1⦌)).obj V).map_id_apply _ y.1) (y.2 (𝟙 _))
    have e : (φ ≫ Canon.evalVertex k V).app (op ⦋1⦌) (ComposableArrows.mk₁ ε) =
        (uncurry φ).app (op ⦋1⦌) ((Edge.id k).edge, ComposableArrows.mk₁ ε) := by
      rw [Canon.comp_evalVertex]
      exact congrArg (fun z => (uncurry φ).app (op ⦋1⦌) (z, ComposableArrows.mk₁ ε))
        (congrArg (fun θ => (SSet.stdSimplex.{u}.obj ⦋1⦌).map (Quiver.Hom.op θ) k)
          (Subsingleton.elim _ _))
    exact (congrArg V.IsInvertibleEdge e).mp
      ((isInvertibleEdge_iff_edge _).1 (hy.map (Canon.evalVertex k V)))
  · let g := diagonalMap (constantRow W' ≫ h)
    have e : g.app (op ⦋1⦌) c₀.obj = V.σ 0 (g.app (op ⦋0⦌) (ComposableArrows.mk₀ x)) :=
      (congrArg (g.app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq x).symm).trans (σ_naturality_apply g 0 _)
    exact (congrArg V.IsInvertibleEdge ((hval c₀).symm.trans e)).mpr
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

variable {j hj} [Quasicategory V]
  (hweq : ∀ m, Canon.IsWeakEquivalence ((chainsMap (W := W) (W' := W') j hj).app m))

include hweq

/-- A map that inverts the first class extends to a map that inverts the second one. -/
theorem exists_extension_of_chainsMap (g : nerve D ⟶ V)
    (hg : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' (g.app _ (ComposableArrows.mk₁ f)))) :
    ∃ g' : nerve D' ⟶ V, (∀ ⦃x y : D'⦄ (f : x ⟶ y), W' f →
        IsInvertibleEdge (Edge.mk' (g'.app _ (ComposableArrows.mk₁ f)))) ∧
      AreNaturallyEquivalent (nerveMap j ≫ g') g := by
  have hV : Canon.IsInjectivelyFibrant
      (classifyingDiagram V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    isInjectivelyFibrant_classifyingDiagram
  have := Canon.mapSpace.kanComplex (X := W'.nerveClassificationDiagram) hV
  have := Canon.mapSpace.kanComplex (X := W.nerveClassificationDiagram) hV
  obtain ⟨c, hc⟩ :=
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hweq hV).bijective_mapπ₀.2
      (SSet.π₀.mk (Canon.mapSpace.ofHom (classificationMap g hg)))
  obtain ⟨v, rfl⟩ := c.mk_surjective
  obtain ⟨h, rfl⟩ := Canon.mapSpace.ofHom_surjective v
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  obtain ⟨H, H₀, H₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hV hc
  refine ⟨diagonalMap (constantRow W' ≫ h), isInvertibleEdge_diagonalMap_constantRow h, ?_⟩
  have e₀ : diagonalMap (constantRow W ≫ chainsMap j hj ≫ h) =
      nerveMap j ≫ diagonalMap (constantRow W' ≫ h) := by
    rw [← Category.assoc, constantRow_comp_chainsMap, Category.assoc, diagonalMap_rowZeroMap]
  have e₁ : diagonalMap (constantRow W ≫ classificationMap g hg) = g := by
    rw [constantRow_classificationMap, diagonalMap_rowZeroMap_classifyingRow]
  rw [← e₀]
  refine (congrArg (AreNaturallyEquivalent _) e₁).mp ?_
  refine areNaturallyEquivalent_diagonalMap
    (Functor.whiskerRight (constantRow W) (tensorRight (Δ[1] : SSet.{u})) ≫ H)
    (fun j ↦ ?_) fun j ↦ ?_
  · show ι₀ ≫ (constantRow W).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₀_comp_assoc, H₀]
    rfl
  · show ι₁ ≫ (constantRow W).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₁_comp_assoc, H₁]
    rfl

/-- Maps that invert the second class are equivalent if their restrictions are. -/
theorem areNaturallyEquivalent_of_chainsMap {g g' : nerve D' ⟶ V}
    (hg : ∀ ⦃x y : D'⦄ (f : x ⟶ y), W' f →
      IsInvertibleEdge (Edge.mk' (g.app _ (ComposableArrows.mk₁ f))))
    (hg' : ∀ ⦃x y : D'⦄ (f : x ⟶ y), W' f →
      IsInvertibleEdge (Edge.mk' (g'.app _ (ComposableArrows.mk₁ f))))
    (h : AreNaturallyEquivalent (nerveMap j ≫ g) (nerveMap j ≫ g')) :
    AreNaturallyEquivalent g g' := by
  obtain ⟨α, α₀, α₁, hα⟩ := h
  have hV : Canon.IsInjectivelyFibrant
      (classifyingDiagram V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    isInjectivelyFibrant_classifyingDiagram
  have := Canon.mapSpace.kanComplex (X := W'.nerveClassificationDiagram) hV
  have := Canon.mapSpace.kanComplex (X := W.nerveClassificationDiagram) hV
  have hend : ∀ {a : nerve D' ⟶ V}, (∀ ⦃x y : D'⦄ (f : x ⟶ y), W' f →
      IsInvertibleEdge (Edge.mk' (a.app _ (ComposableArrows.mk₁ f)))) → ∀ ⦃x y : D⦄ (f : x ⟶ y),
        W f → IsInvertibleEdge (Edge.mk' ((nerveMap j ≫ a).app _ (ComposableArrows.mk₁ f))) :=
    fun {a} ha _ _ f hf => isInvertibleEdge_of_edge_eq
      (congrArg (a.app _) (nerveMap_app_mk₁ j f).symm) (ha _ (hj f hf))
  let K := classificationHomotopy (W := W) α hα (by rw [α₀]; exact hend hg)
    (by rw [α₁]; exact hend hg')
  have hK₀ : ∀ i, ι₀ ≫ K.app i = (chainsMap j hj ≫ classificationMap g hg).app i := fun i ↦ by
    rw [chainsMap_comp_classificationMap j hj hg (hend hg)]
    refine (cancel_mono (core _).ι).1 ?_
    show ι₀ ≫ curry ((α_ _ _ _).inv ≫ evalChain W i ▷ Δ[1] ≫ α) =
      curry (evalChain W i ≫ nerveMap j ≫ g)
    rw [← curry_natural_left, ← α₀]
    rfl
  have hK₁ : ∀ i, ι₁ ≫ K.app i = (chainsMap j hj ≫ classificationMap g' hg').app i := fun i ↦ by
    rw [chainsMap_comp_classificationMap j hj hg' (hend hg')]
    refine (cancel_mono (core _).ι).1 ?_
    show ι₁ ≫ curry ((α_ _ _ _).inv ≫ evalChain W i ▷ Δ[1] ≫ α) =
      curry (evalChain W i ≫ nerveMap j ≫ g')
    rw [← curry_natural_left, ← α₁]
    rfl
  have hπ : SSet.π₀.mk (Canon.mapSpace.ofHom (chainsMap j hj ≫ classificationMap g hg)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (chainsMap j hj ≫ classificationMap g' hg')) :=
    SSet.π₀.sound (Edge.mk (show (Canon.mapSpace W.nerveClassificationDiagram
        (classifyingDiagram V)) _⦋1⦌ from K)
      (NatTrans.ext (funext fun j ↦ by
        show _ ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ K.app j = fst _ _ ≫ _
        rw [← (Canon.fst_comp_ι _).1, Category.assoc, hK₀]))
      (NatTrans.ext (funext fun j ↦ by
        show _ ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ K.app j = fst _ _ ≫ _
        rw [← (Canon.fst_comp_ι _).2, Category.assoc, hK₁])))
  have hπ' : SSet.π₀.mk (Canon.mapSpace.ofHom (classificationMap g hg)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (classificationMap g' hg')) :=
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hweq hV).bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom,
        Canon.mapSpace.precomp_ofHom]
      exact hπ)
  obtain ⟨H, H₀, H₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hV hπ'
  have e : ∀ {a : nerve D' ⟶ V} (ha : ∀ ⦃x y : D'⦄ (f : x ⟶ y), W' f →
      IsInvertibleEdge (Edge.mk' (a.app _ (ComposableArrows.mk₁ f)))),
        diagonalMap (constantRow W' ≫ classificationMap a ha) = a := fun ha ↦ by
    rw [constantRow_classificationMap, diagonalMap_rowZeroMap_classifyingRow]
  rw [← e hg, ← e hg']
  refine areNaturallyEquivalent_diagonalMap
    (Functor.whiskerRight (constantRow W') (tensorRight (Δ[1] : SSet.{u})) ≫ H)
    (fun j ↦ ?_) fun j ↦ ?_
  · show ι₀ ≫ (constantRow W').app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₀_comp_assoc, H₀]
    rfl
  · show ι₁ ≫ (constantRow W').app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₁_comp_assoc, H₁]
    rfl

/-- **A functor that is a weak equivalence on all levels gives the same localization.** -/
theorem isLocalizationAt_of_chainsMap {i : nerve D' ⟶ V} (hi : IsLocalizationAt (nerveEdges W') i) :
    IsLocalizationAt (nerveEdges W) (nerveMap j ≫ i) := by
  have hiff : ∀ {K Y : SSet.{u}} [Quasicategory Y] {f g : K ⟶ Y},
      AreNaturallyEquivalent f g ↔ NatEquiv f g := areNaturallyEquivalent_iff_vertexIso
  have hinv : ∀ {E : SSet.{u}} [Quasicategory E] (g : V ⟶ E) ⦃x y : D'⦄ (f : x ⟶ y), W' f →
      IsInvertibleEdge (Edge.mk' ((i ≫ g).app _ (ComposableArrows.mk₁ f))) :=
    fun g _ _ f hf => isInvertibleEdge_mk' (isInvertibleEdge_app g (hi.1 _ hf))
  refine isLocalizationAt_of_extension (fun e he => ?_) (fun E _ f hf => ?_) fun E _ f g h => ?_
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact (congrArg (fun z => V.IsInvertibleEdge (i.app _ z)) (nerveMap_app_mk₁ j f)).mpr
      (hi.1 _ (hj f he))
  · obtain ⟨g, hg, hgf⟩ := exists_extension_of_chainsMap hweq f fun _ _ a ha =>
      isInvertibleEdge_mk' (hf _ ha)
    obtain ⟨g', hg'⟩ := exists_extension hi ‹Quasicategory E› g fun e he => by
      obtain ⟨x, y, a, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (isInvertibleEdge_iff_edge _).1 (hg a he)
    refine ⟨g', ?_⟩
    rw [Category.assoc]
    exact natEquiv_trans (natEquiv_comp_left (nerveMap j) hg') (hiff.1 hgf)
  · rw [Category.assoc, Category.assoc] at h
    exact natEquiv_of_comp hi ‹Quasicategory E› (hiff.1
      (areNaturallyEquivalent_of_chainsMap hweq (hinv f) (hinv g) (hiff.2 h)))

end InfinityCat
