import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.PairArrow
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.Supplements.HigherCat.EquivalenceCategory
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Diagrams of spaces with a map from a restriction

Let the restriction of diagrams of spaces along a functor have a right adjoint that keeps Kan
complexes and weak equivalences, with weak equivalences as counit.  For a natural weak equivalence
`G ⟶ G'` the diagrams whose restriction is equivalent to `G` then have the same nerve as those whose
restriction is equivalent to `G'`: such a diagram over `G'` is pulled back along the map of the
coextensions of `G` and `G'`.

## Main definitions

* `Supplements.EquivalenceCategory.Coextension P Q i`: such a right adjoint.
* `Supplements.EquivalenceCategory.Coextension.pull`: pulling back diagrams over `G'` to `G`.

## Main results

* `Supplements.EquivalenceCategory.Coextension.isWeakEquivalence_nerveMap_map`
-/

open CategoryTheory Simplicial HigherCat FurtherTheory.FusionLoops.HigherCat

noncomputable section

namespace Supplements.EquivalenceCategory

section

variable {J : Type*} [Category J] {F G H F' G' H' W W' : J ⥤ SSet.{0}} {f : F ⟶ H} {g : G ⟶ H}
  {f' : F' ⟶ H'} {g' : G' ⟶ H'}

/-- The second projection of levelwise homotopy fibre products is natural in the cospan. -/
theorem hoPullbackFunctor_map_snd (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') : hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.snd f' g' =
      hoPullbackFunctor.snd f g ≫ b :=
  NatTrans.ext (funext fun j => hoPullback.map_snd (a.app j) (b.app j) (c.app j)
    (congrArg (fun t => t.app j) h₁) (congrArg (fun t => t.app j) h₂))

/-- A map followed by the comparison of a square with a homotopy fibre product, as the comparison of
another square followed by a map of homotopy fibre products. -/
theorem comp_hoPullbackFunctor_lift_eq {u : W ⟶ W'} {a : W ⟶ F} {b : W ⟶ G}
    (h : a ≫ f = b ≫ g) {a' : W' ⟶ F'} {b' : W' ⟶ G'} (h' : a' ≫ f' = b' ≫ g') {p : F ⟶ F'}
    {q : G ⟶ G'} {c : H ⟶ H'} (h₁ : f ≫ c = p ≫ f') (h₂ : g ≫ c = q ≫ g') (ha : u ≫ a' = a ≫ p)
    (hb : u ≫ b' = b ≫ q) : u ≫ hoPullbackFunctor.lift h' =
      hoPullbackFunctor.lift h ≫ hoPullbackFunctor.map p q c h₁ h₂ := by
  ext j : 2
  have e {A B B' C : J ⥤ SSet.{0}} {x : A ⟶ B} {y : B ⟶ C} {x' : A ⟶ B'} {y' : B' ⟶ C}
    (k : x ≫ y = x' ≫ y') : x.app j ≫ y.app j = x'.app j ≫ y'.app j :=
    congrArg (fun t => t.app j) k
  exact (hoPullback.comp_lift (e h') (u.app j)).trans ((hoPullback.lift_congr _ (e ha) (e hb)).trans
    (hoPullback.lift_map (e h) _ _ _ (e h₁) (e h₂)).symm)

end

variable {D J : Type} [SmallCategory D] [SmallCategory J] {P : ObjectProperty (D ⥤ SSet.{0})}
  {Q : ObjectProperty (J ⥤ SSet.{0})} {i : J ⥤ D}

/-- A *coextension* of diagrams of Kan complexes with a property: a right adjoint of the restriction
along a functor, which keeps Kan complexes and weak equivalences, with weak equivalences as
counit. -/
structure Coextension (P : ObjectProperty (D ⥤ SSet.{0})) (Q : ObjectProperty (J ⥤ SSet.{0}))
    (i : J ⥤ D) where
  /-- The coextension of a diagram. -/
  functor : (J ⥤ SSet.{0}) ⥤ D ⥤ SSet.{0}
  /-- It is right adjoint to the restriction. -/
  adj : (Functor.whiskeringLeft J D SSet.{0}).obj i ⊣ functor
  property_comp (F : D ⥤ SSet.{0}) : P F → Q (i ⋙ F)
  kanComplex {F : D ⥤ SSet.{0}} : P F → ∀ d, SSet.KanComplex (F.obj d)
  of_isWeakEquivalence {F F' : D ⥤ SSet.{0}} (f : F' ⟶ F) : P F →
    (∀ d, SSet.KanComplex (F'.obj d)) → (∀ d, IsWeakEquivalence (f.app d)) → P F'
  kanComplex_functor {G : J ⥤ SSet.{0}} : Q G → ∀ d, SSet.KanComplex ((functor.obj G).obj d)
  isWeakEquivalence_map {G G' : J ⥤ SSet.{0}} (w : G ⟶ G') :
    (∀ j, IsWeakEquivalence (w.app j)) → ∀ d, IsWeakEquivalence ((functor.map w).app d)
  isWeakEquivalence_counit (G : J ⥤ SSet.{0}) (j : J) :
    IsWeakEquivalence ((adj.counit.app G).app j)

namespace Coextension

variable (E : Coextension P Q i) {G G' H : EquivalenceCategory Q}

/-- The restriction of diagrams. -/
abbrev restriction : EquivalenceCategory P ⥤ EquivalenceCategory Q := restrict i E.property_comp

/-- The map to the coextension of `G` of a diagram whose restriction maps to `G`. -/
def transpose (X : CostructuredArrow E.restriction G) :
    X.left.diagram ⟶ E.functor.obj G.diagram :=
  E.adj.homEquiv X.left.diagram G.diagram X.hom.1

theorem transpose_naturality {X Y : CostructuredArrow E.restriction G} (φ : X ⟶ Y) :
    φ.left.1 ≫ E.transpose Y = E.transpose X :=
  (E.adj.homEquiv_naturality_left φ.left.1 Y.hom.1).symm.trans
    (congrArg (E.adj.homEquiv _ _) (congrArg Subtype.val (CostructuredArrow.w φ)))

theorem transpose_map (w : G ⟶ G') (X : CostructuredArrow E.restriction G) :
    E.transpose ((CostructuredArrow.map w).obj X) = E.transpose X ≫ E.functor.map w.1 :=
  E.adj.homEquiv_naturality_right X.hom.1 w.1

theorem transpose_comp_counit (X : CostructuredArrow E.restriction G) :
    Functor.whiskerLeft i (E.transpose X) ≫ E.adj.counit.app G.diagram = X.hom.1 :=
  (E.adj.homEquiv_counit _ _ _).symm.trans ((E.adj.homEquiv _ _).symm_apply_apply X.hom.1)

section

variable (w : H ⟶ G) (X : CostructuredArrow E.restriction G)

/-- The homotopy fibre product of a diagram over `G` with the coextension of `H` is equivalent to
the diagram. -/
theorem isWeakEquivalence_fst (d : D) :
    IsWeakEquivalence ((hoPullbackFunctor.fst (E.transpose X) (E.functor.map w.1)).app d) := by
  have := E.kanComplex X.left.property d
  have := E.kanComplex_functor H.property d
  have := E.kanComplex_functor G.property d
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (E.isWeakEquivalence_map w.1 w.2 d)

/-- Its restriction is equivalent to that of the coextension of `H`. -/
theorem isWeakEquivalence_snd (j : J) : IsWeakEquivalence
    ((hoPullbackFunctor.snd (E.transpose X) (E.functor.map w.1)).app (i.obj j)) := by
  have := E.kanComplex X.left.property (i.obj j)
  have := E.kanComplex_functor H.property (i.obj j)
  have := E.kanComplex_functor G.property (i.obj j)
  have h : IsWeakEquivalence ((E.transpose X).app (i.obj j)) :=
    (E.isWeakEquivalence_counit G.diagram j).of_comp_right
      ((congrArg (fun f : i ⋙ X.left.diagram ⟶ G.diagram => IsWeakEquivalence (f.app j))
        (E.transpose_comp_counit X)).mpr (X.hom.2 j))
  exact isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence h _

/-- A diagram over `G`, pulled back to `H`. -/
def pullLeft : EquivalenceCategory P :=
  ⟨hoPullbackFunctor (E.transpose X) (E.functor.map w.1),
    E.of_isWeakEquivalence (hoPullbackFunctor.fst _ _) X.left.property (fun d => by
      have := E.kanComplex X.left.property d
      have := E.kanComplex_functor H.property d
      have := E.kanComplex_functor G.property d
      exact kanComplex_hoPullback ((E.transpose X).app d) ((E.functor.map w.1).app d))
      (E.isWeakEquivalence_fst w X)⟩

/-- Its projection to the diagram over `G`. -/
def pullFst : E.pullLeft w X ⟶ X.left :=
  ⟨hoPullbackFunctor.fst _ _, E.isWeakEquivalence_fst w X⟩

/-- A diagram over `G`, pulled back to `H`, with the map from its restriction to `H`. -/
def pullObj : CostructuredArrow E.restriction H :=
  CostructuredArrow.mk (S := E.restriction) (Y := E.pullLeft w X)
    ⟨Functor.whiskerLeft i (hoPullbackFunctor.snd (E.transpose X) (E.functor.map w.1)) ≫
      E.adj.counit.app H.diagram,
      fun j => (E.isWeakEquivalence_snd w X j).comp (E.isWeakEquivalence_counit H.diagram j)⟩

theorem transpose_pullObj :
    E.transpose (E.pullObj w X) = hoPullbackFunctor.snd (E.transpose X) (E.functor.map w.1) :=
  (E.adj.homEquiv _ _).symm.injective
    (((E.adj.homEquiv _ _).symm_apply_apply _).trans (E.adj.homEquiv_counit _ _ _).symm)

variable {w X} {Z : CostructuredArrow E.restriction H}

/-- A map to a diagram that is pulled back, from its two components. -/
def homMk (m : Z.left.diagram ⟶ hoPullbackFunctor (E.transpose X) (E.functor.map w.1))
    (a : Z.left ⟶ X.left) (h₁ : m ≫ hoPullbackFunctor.fst _ _ = a.1)
    (h₂ : m ≫ hoPullbackFunctor.snd _ _ = E.transpose Z) : Z ⟶ E.pullObj w X :=
  CostructuredArrow.homMk ⟨m, fun d => (E.isWeakEquivalence_fst w X d).of_comp_right
      ((congrArg (fun f : Z.left.diagram ⟶ X.left.diagram => IsWeakEquivalence (f.app d)) h₁).mpr
        (a.2 d))⟩
    (Subtype.ext ((Category.assoc _ _ _).symm.trans ((congrArg
      (fun f => Functor.whiskerLeft i f ≫ E.adj.counit.app H.diagram) h₂).trans
        (E.transpose_comp_counit Z))))

end

/-- Pulling back the diagrams over `G` to `H`, as diagrams. -/
def pullDiagram (w : H ⟶ G) : CostructuredArrow E.restriction G ⥤ D ⥤ SSet.{0} where
  obj X := hoPullbackFunctor (E.transpose X) (E.functor.map w.1)
  map φ := hoPullbackFunctor.map φ.left.1 (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (E.transpose_naturality φ).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  map_id X := NatTrans.ext (funext fun _ => hoPullback.map_id _ _)
  map_comp φ ψ := by
    rw [hoPullbackFunctor.map_comp]
    exact hoPullbackFunctor.map_congr _ _ rfl (Category.comp_id _).symm (Category.comp_id _).symm

/-- Pulling back the diagrams over `G` to `H`. -/
def pull (w : H ⟶ G) : CostructuredArrow E.restriction G ⥤ CostructuredArrow E.restriction H where
  obj := E.pullObj w
  map {X _} φ := E.homMk ((E.pullDiagram w).map φ) (E.pullFst w X ≫ φ.left)
    (hoPullbackFunctor.map_fst φ.left.1 (𝟙 _) (𝟙 _)
      ((Category.comp_id (E.transpose X)).trans (E.transpose_naturality φ).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((hoPullbackFunctor_map_snd φ.left.1 (𝟙 _) (𝟙 _)
      ((Category.comp_id (E.transpose X)).trans (E.transpose_naturality φ).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      ((Category.comp_id _).trans (E.transpose_pullObj w X).symm))
  map_id X := CostructuredArrow.hom_ext _ _ (Subtype.ext ((E.pullDiagram w).map_id X))
  map_comp φ ψ := CostructuredArrow.hom_ext _ _ (Subtype.ext ((E.pullDiagram w).map_comp φ ψ))

/-- The square of a map over `G'` from a diagram over `G`. -/
theorem left_comp_transpose {w : G ⟶ G'} {X : CostructuredArrow E.restriction G}
    {Y : CostructuredArrow E.restriction G'} (φ : (CostructuredArrow.map w).obj X ⟶ Y) :
    φ.left.1 ≫ E.transpose Y = E.transpose X ≫ E.functor.map w.1 :=
  (E.transpose_naturality φ).trans (E.transpose_map w X)

/-- A map over `G'` from a diagram over `G`, as a map to the diagram that is pulled back. -/
def toPull {w : G ⟶ G'} {X : CostructuredArrow E.restriction G}
    {Y : CostructuredArrow E.restriction G'} (φ : (CostructuredArrow.map w).obj X ⟶ Y) :
    X ⟶ (E.pull w).obj Y :=
  E.homMk (hoPullbackFunctor.lift (E.left_comp_transpose φ)) φ.left
    (NatTrans.ext (funext fun d =>
      hoPullback.lift_fst (congrArg (fun t => t.app d) (E.left_comp_transpose φ))))
    (NatTrans.ext (funext fun d =>
      hoPullback.lift_snd (congrArg (fun t => t.app d) (E.left_comp_transpose φ))))

theorem toPull_naturality {w : G ⟶ G'} {X X' : CostructuredArrow E.restriction G}
    {Y Y' : CostructuredArrow E.restriction G'} (φ : (CostructuredArrow.map w).obj X ⟶ Y)
    (φ' : (CostructuredArrow.map w).obj X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : a.left ≫ φ'.left = φ.left ≫ b.left) : a ≫ E.toPull φ' = E.toPull φ ≫ (E.pull w).map b :=
  CostructuredArrow.hom_ext _ _ (Subtype.ext (comp_hoPullbackFunctor_lift_eq
    (E.left_comp_transpose φ) (E.left_comp_transpose φ')
    ((Category.comp_id _).trans (E.transpose_naturality b).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (congrArg Subtype.val h)
    ((E.transpose_naturality a).trans (Category.comp_id _).symm)))

/-- The diagrams over `G` map to their values over `G'` that are pulled back. -/
def unit (w : G ⟶ G') :
    𝟭 (CostructuredArrow E.restriction G) ⟶ CostructuredArrow.map w ⋙ E.pull w where
  app X := E.toPull (w := w) (X := X) (Y := (CostructuredArrow.map w).obj X) (𝟙 _)
  naturality X Y φ := E.toPull_naturality (𝟙 ((CostructuredArrow.map w).obj X))
    (𝟙 ((CostructuredArrow.map w).obj Y)) φ ((CostructuredArrow.map w).map φ)
    ((Category.comp_id φ.left).trans (Category.id_comp φ.left).symm)

/-- The diagrams over `G` map to the same diagrams, pulled back along the identity. -/
def unit' : 𝟭 (CostructuredArrow E.restriction G) ⟶ E.pull (𝟙 G) where
  app X := E.toPull (CostructuredArrow.homMk (𝟙 X.left) (by simp))
  naturality _ _ φ := E.toPull_naturality _ _ _ _
    ((Category.comp_id φ.left).trans (Category.id_comp φ.left).symm)

theorem map_comp_id (w : G ⟶ G') : E.functor.map w.1 ≫ 𝟙 _ =
    E.functor.map w.1 ≫ E.functor.map (𝟙 G' : G' ⟶ G').1 :=
  congrArg (E.functor.map w.1 ≫ ·) (E.functor.map_id G'.diagram).symm

/-- The diagrams over `G'` that are pulled back to `G` map to those pulled back along the
identity. -/
def comparison (w : G ⟶ G') : E.pull w ⋙ CostructuredArrow.map w ⟶ E.pull (𝟙 G') where
  app X := E.homMk (Z := (CostructuredArrow.map w).obj ((E.pull w).obj X))
    (hoPullbackFunctor.map (𝟙 X.left.diagram) (E.functor.map w.1) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (E.map_comp_id w))
    (E.pullFst w X) ((hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _))
    ((hoPullbackFunctor_map_snd _ _ _ _ _).trans ((congrArg (· ≫ E.functor.map w.1)
      (E.transpose_pullObj w X).symm).trans (E.transpose_map w _).symm))
  naturality _ _ φ := CostructuredArrow.hom_ext _ _ (Subtype.ext
    (hoPullbackFunctor.map_comp_eq ((Category.comp_id _).trans (E.transpose_naturality φ).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (E.map_comp_id w)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (E.map_comp_id w)
      ((Category.comp_id _).trans (E.transpose_naturality φ).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) rfl))

/-- **Diagrams over the values of a restriction.** For equivalent `G` and `G'` the diagrams whose
restriction is equivalent to `G` have the same nerve as those whose restriction is equivalent to
`G'`. -/
theorem isWeakEquivalence_nerveMap_map (w : G ⟶ G') : IsWeakEquivalence
    (nerveMap (CostructuredArrow.map w :
      CostructuredArrow E.restriction G ⥤ CostructuredArrow E.restriction G')) :=
  FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag _ (E.pull w)
    (Zigzag.of_inv (E.unit w)) ((Zigzag.of_hom (E.comparison w)).trans (Zigzag.of_inv E.unit'))

end Coextension

end Supplements.EquivalenceCategory
