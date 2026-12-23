import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyColimitFinal
import Canon.Lemmas.HigherCat.HomotopyColimitResolution
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Homotopy left Kan extensions

The homotopy left Kan extension of a diagram of simplicial sets along a functor `q : C ⥤ D` has at
`d` the homotopy colimit of the diagram over the category of maps from values of `q` to `d` as its
value. A map to the restriction of a diagram `Z` induces a weak equivalence from the homotopy left
Kan extension to `Z`, if it is one on a homotopy final part of these categories with a weakly
contractible nerve.

Suppose that for every `d` such a part consists of isomorphisms. This is so if the fibres of `q` are
contractible and the lifts of a map `q c ⟶ d` that start at `c` form a contractible category. Then
the restriction of a diagram along `q` determines the diagram up to natural weak equivalence.

## Main definitions

* `HigherCat.homotopyLan`, `HigherCat.uliftHomotopyLan`: the homotopy left Kan extension.
* `HigherCat.HasContractibleFinalParts`, `HigherCat.HasContractibleLifts`: the condition on `q`.

## Main results

* `HigherCat.HasContractibleFinalParts.areWeaklyEquivalent_uliftHomotopyLan`,
  `HigherCat.HasContractibleLifts.areWeaklyEquivalent_uliftHomotopyLan`: diagrams with a given
  homotopy left Kan extension.
* `HigherCat.areWeaklyEquivalent_of_restrict`: diagrams are determined by their restrictions.
-/

universe u v w

open CategoryTheory Simplicial FoundationalLemmas.Cofinal

namespace HigherCat

section Small

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (q : C ⥤ D)

/-- The functor induced by an identity on maps from values of `q` is the identity. -/
theorem costructuredArrow_map_id (d : D) :
    CostructuredArrow.map (𝟙 d) = 𝟭 (CostructuredArrow q d) :=
  CategoryTheory.Functor.ext (fun _ => CostructuredArrow.map_id) fun _ _ _ =>
    CostructuredArrow.hom_ext _ _ (by simp)

/-- The functor induced by a composite on maps from values of `q` is the composite. -/
theorem costructuredArrow_map_comp {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') :
    (CostructuredArrow.map (f ≫ g) : CostructuredArrow q d ⥤ _) =
      CostructuredArrow.map f ⋙ CostructuredArrow.map g :=
  CategoryTheory.Functor.ext (fun _ => CostructuredArrow.map_comp) fun _ _ _ =>
    CostructuredArrow.hom_ext _ _ (by simp)

/-- The homotopy left Kan extension of diagrams of simplicial sets along a functor `q`: the value
at `d` is the homotopy colimit over the category of maps from values of `q` to `d`. -/
def homotopyLan : (C ⥤ SSet.{u}) ⥤ (D ⥤ SSet.{u}) where
  obj F :=
    { obj := fun d => (homotopyColimit _).obj (CostructuredArrow.proj q d ⋙ F)
      map := fun {_ d'} g =>
        homotopyColimit.pre (CostructuredArrow.map g) (CostructuredArrow.proj q d' ⋙ F)
      map_id := fun d => by
        ext k c
        exact homotopyColimit.elements_chain_ext _ _ (congrArg
          (((c : ComposableArrows _ _) ⋙ CategoryOfElements.π _) ⋙ ·)
            (costructuredArrow_map_id q d)) (Sigma.ext CostructuredArrow.map_id HEq.rfl)
      map_comp := fun g g' => by
        ext k c
        exact homotopyColimit.elements_chain_ext _ _ (congrArg
          (((c : ComposableArrows _ _) ⋙ CategoryOfElements.π _) ⋙ ·)
            (costructuredArrow_map_comp q g g')) (Sigma.ext CostructuredArrow.map_comp HEq.rfl) }
  map φ :=
    { app := fun d => (homotopyColimit _).map (Functor.whiskerLeft (CostructuredArrow.proj q d) φ)
      naturality := fun _ _ _ => homotopyColimit.pre_comp_map _ _ }

namespace homotopyLan

/-- The maps from the values of a diagram `Z` at the objects over `d` to its value at `d`. -/
def toValue (Z : D ⥤ SSet.{u}) (d : D) :
    CostructuredArrow.proj q d ⋙ q ⋙ Z ⟶ (Functor.const _).obj (Z.obj d) where
  app X := Z.map X.hom
  naturality X Y f := by
    refine (Z.map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact congrArg Z.map (CostructuredArrow.w f)

/-- The map from the homotopy left Kan extension of the restriction of a diagram to the
diagram. -/
def counit : (Functor.whiskeringLeft C D SSet.{u}).obj q ⋙ homotopyLan q ⟶ 𝟭 _ where
  app Z :=
    { app := fun d => (homotopyColimit _).map (toValue q Z d) ≫ homotopyColimit.toConst (Z.obj d)
      naturality := fun d d' g => by
        ext k c
        exact congrArg (fun φ => φ.app k (c.obj 0).2) (Z.map_comp (c.obj 0).1.hom g) }
  naturality Z Z' φ := by
    ext d k c
    exact congrArg (fun ψ => ψ.app k (c.obj 0).2) (φ.naturality (c.obj 0).1.hom).symm

end homotopyLan

/-- The homotopy colimit of a constant diagram on a category with a weakly contractible nerve is
weakly equivalent to the value. -/
theorem homotopyColimit.isWeakEquivalence_toConst
    (h : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve C))) (K : SSet.{u}) :
    IsWeakEquivalence (toConst (J := C) K) := by
  let Φ : C ⥤ Discrete PUnit.{u + 1} := (Functor.const C).obj ⟨⟨⟩⟩
  have h₁ := isWeakEquivalence_pre_of_contractible Φ ((Functor.const _).obj K) fun y => by
    have : (StructuredArrow.proj y Φ).Full :=
      ⟨fun f => ⟨StructuredArrow.homMk f (Subsingleton.elim _ _), rfl⟩⟩
    have : (StructuredArrow.proj y Φ).EssSurj :=
      ⟨fun a => ⟨StructuredArrow.mk (eqToHom (Subsingleton.elim y (Φ.obj a))), ⟨Iso.refl a⟩⟩⟩
    have : (StructuredArrow.proj y Φ).IsEquivalence := { }
    exact isWeakEquivalence_nerve_of_equivalence (StructuredArrow.proj y Φ).asEquivalence h
  have h₂ : IsWeakEquivalence (toConst (J := Discrete PUnit.{u + 1}) K) :=
    (isWeakEquivalence_ι_of_isTerminal (F := (Functor.const _).obj K) (t := ⟨⟨⟩⟩)
      (Limits.IsTerminal.ofUniqueHom (fun _ => eqToHom (Subsingleton.elim _ _))
        fun _ _ => Subsingleton.elim _ _)).of_comp_left (by
      rw [ι_toConst]
      exact isWeakEquivalence_id _)
  exact h₁.comp h₂

/-- For a property `P` of maps from values of a functor `q`, the functor *has contractible final
parts* in `P` if for every `d` a homotopy final part of the category of maps from values of `q` to
`d` has a weakly contractible nerve and consists of maps with this property. -/
def HasContractibleFinalParts (P : ∀ ⦃c d⦄, (q.obj c ⟶ d) → Prop) : Prop :=
  ∀ d, ∃ (I : Type u) (_ : SmallCategory I) (Φ : I ⥤ CostructuredArrow q d),
    (∀ i, P (Φ.obj i).hom) ∧
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve I)) ∧
    ∀ X, IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow X Φ)))

/-- A functor `q` *has contractible lifts* if for every `d` a homotopy final part of the category of
maps from values of `q` to `d` has a weakly contractible nerve and consists of isomorphisms. -/
def HasContractibleLifts : Prop :=
  HasContractibleFinalParts q fun _ _ f => IsIso f

variable {q}

/-- A map from a diagram `G` to the restriction of a diagram `Z` along `q` induces a weak
equivalence from the value of the homotopy left Kan extension of `G` at `d` to that of `Z`, if it is
one on a homotopy final part of the maps from values of `q` to `d` with a weakly contractible
nerve. -/
theorem homotopyLan.isWeakEquivalence_map_comp_counit {G : C ⥤ SSet.{u}} {Z : D ⥤ SSet.{u}}
    (τ : G ⟶ q ⋙ Z) {d : D} {I : Type u} [SmallCategory I] (Φ : I ⥤ CostructuredArrow q d)
    (hI : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve I)))
    (hΦ : ∀ X, IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow X Φ))))
    (hτ : ∀ i, IsWeakEquivalence (τ.app (Φ.obj i).left ≫ Z.map (Φ.obj i).hom)) :
    IsWeakEquivalence (((homotopyLan q).map τ ≫ (homotopyLan.counit q).app Z).app d) := by
  have h := isWeakEquivalence_homotopyColimit_map_of_final Φ
    (Functor.whiskerLeft (CostructuredArrow.proj q d) τ ≫ toValue q Z d) hΦ hτ
  rw [Functor.map_comp] at h
  refine h.comp (homotopyColimit.isWeakEquivalence_toConst ?_ (Z.obj d))
  refine (isWeakEquivalence_of_isCofinal
    (isLeftCofinal_nerveMap_of_isWeakEquivalence Φ hΦ)).of_comp_left ?_
  rwa [SSet.stdSimplex.isTerminalObj₀.comp_from]

end Small

section Universes

/-- A category with a weakly contractible nerve keeps it in a larger universe. -/
theorem isWeakEquivalence_nerve_asSmall {C : Type w} [SmallCategory C]
    (h : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve C))) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve (AsSmall.{u} C))) := by
  let e : nerve (AsSmall.{u} C) ≅ SSet.uliftFunctor.{u}.obj (nerve C) :=
    { hom := { app := fun _ => ↾fun s => ⟨(s : ComposableArrows _ _) ⋙ AsSmall.down⟩
               naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => ↾fun s => (s.down : ComposableArrows _ _) ⋙ AsSmall.up
               naturality := fun _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have he : IsWeakEquivalence e.hom := @isWeakEquivalence_of_isIso _ _ _ e.isIso_hom
  have hs : IsWeakEquivalence (SSet.Ulift.simplexIso.{u, w} ⦋0⦌).hom :=
    @isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)
  have := he.comp (((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{u} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 h))).comp hs)
  rwa [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]
    at this

variable {C D : Type w} [SmallCategory C] [SmallCategory D] {q : C ⥤ D}

/-- A functor with contractible final parts keeps them in a larger universe. -/
theorem HasContractibleFinalParts.asSmall {P : ∀ ⦃c d⦄, (q.obj c ⟶ d) → Prop}
    (hq : HasContractibleFinalParts q P) :
    HasContractibleFinalParts (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D)
      fun _ _ f => P f.down := by
  intro d
  obtain ⟨I, _, Φ, hΦ, hI, h⟩ := hq (ULift.down d)
  let Φ' : AsSmall.{u} I ⥤
      CostructuredArrow (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D) d :=
    { obj := fun i => CostructuredArrow.mk (Y := AsSmall.up.obj (Φ.obj (ULift.down i)).left)
        (AsSmall.up.map (Φ.obj (ULift.down i)).hom)
      map := fun f => CostructuredArrow.homMk (AsSmall.up.map (Φ.map f.down).left)
        (congrArg ULift.up (CostructuredArrow.w (Φ.map f.down)))
      map_id := fun i => CostructuredArrow.hom_ext _ _
        (congrArg (fun f : Φ.obj _ ⟶ Φ.obj _ => AsSmall.up.map f.left) (Φ.map_id (ULift.down i)))
      map_comp := fun f g => CostructuredArrow.hom_ext _ _
        (congrArg (fun f : Φ.obj _ ⟶ Φ.obj _ => AsSmall.up.map f.left)
          (Φ.map_comp f.down g.down)) }
  refine ⟨AsSmall.{u} I, inferInstance, Φ', fun i => hΦ (ULift.down i),
    isWeakEquivalence_nerve_asSmall hI, fun X => ?_⟩
  let X₀ : CostructuredArrow q (ULift.down d) :=
    CostructuredArrow.mk (Y := ULift.down X.left) X.hom.down
  let G : StructuredArrow X₀ Φ ⥤ StructuredArrow X Φ' :=
    { obj := fun a => StructuredArrow.mk (Y := AsSmall.up.obj a.right)
        (CostructuredArrow.homMk (AsSmall.up.map a.hom.left)
          (congrArg ULift.up (CostructuredArrow.w a.hom)))
      map := fun f => StructuredArrow.homMk (AsSmall.up.map f.right)
        (CostructuredArrow.hom_ext _ _
          (congrArg (fun f => AsSmall.up.map f.left) (StructuredArrow.w f))) }
  have : G.Faithful := ⟨fun h => StructuredArrow.hom_ext _ _
    (congrArg (fun f => f.right.down) h)⟩
  have : G.Full := ⟨fun {a b} f => ⟨StructuredArrow.homMk (f.right.down : a.right ⟶ b.right)
    (CostructuredArrow.hom_ext _ _
      (congrArg (fun f => f.left.down) (StructuredArrow.w f))), rfl⟩⟩
  have : G.EssSurj := ⟨fun b => ⟨StructuredArrow.mk (Y := ULift.down b.right)
    (CostructuredArrow.homMk b.hom.left.down (congrArg ULift.down (CostructuredArrow.w b.hom))),
    ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := { }
  exact isWeakEquivalence_nerve_of_equivalence (G.asEquivalence.symm.trans AsSmall.equiv)
    (isWeakEquivalence_nerve_asSmall (h X₀))

end Universes

open CobordismProgram

/-- Restrictions of weakly equivalent diagrams along a functor are weakly equivalent. -/
theorem _root_.CobordismProgram.AreWeaklyEquivalent.whiskerLeft {C D : Type*} [Category* C]
    [Category* D] (R : C ⥤ D) {F G : D ⥤ SSet.{u}} (h : AreWeaklyEquivalent F G) :
    AreWeaklyEquivalent (R ⋙ F) (R ⋙ G) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨Functor.whiskerLeft R τ, fun x => hτ _⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

section Small

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {q : C ⥤ D} {E : Type w}
  [Category.{v} E]

/-- Homotopy left Kan extensions of weakly equivalent families of diagrams are weakly
equivalent. -/
theorem _root_.CobordismProgram.AreWeaklyEquivalent.homotopyLan (q : C ⥤ D)
    {F F' : E × C ⥤ SSet.{u}} (h : AreWeaklyEquivalent F F') :
    AreWeaklyEquivalent (Functor.uncurry.obj (Functor.curry.obj F ⋙ HigherCat.homotopyLan q))
      (Functor.uncurry.obj (Functor.curry.obj F' ⋙ HigherCat.homotopyLan q)) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨Functor.uncurry.map (Functor.whiskerRight (Functor.curry.map τ) _),
      fun d => isWeakEquivalence_homotopyColimit_map _ fun X => hτ _⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A map `τ` from a family `G` of diagrams on `C` to the restriction of a family `Z` of diagrams on
`D` makes the homotopy left Kan extension of `G` weakly equivalent to `Z`, if there are contractible
final parts of maps `q c ⟶ d` for which the composites of `τ` and `Z` are weak equivalences. -/
theorem HasContractibleFinalParts.areWeaklyEquivalent_homotopyLan {G : E × C ⥤ SSet.{u}}
    {Z : E × D ⥤ SSet.{u}} (τ : G ⟶ (𝟭 E).prod q ⋙ Z)
    (hq : HasContractibleFinalParts q fun c d f => ∀ e, IsWeakEquivalence
      (τ.app (e, c) ≫ Z.map ((𝟙 e, f) : (e, q.obj c) ⟶ (e, d)))) :
    AreWeaklyEquivalent (Functor.uncurry.obj (Functor.curry.obj G ⋙ homotopyLan q)) Z := by
  let e : Functor.curry.obj ((𝟭 E).prod q ⋙ Z) ≅
      Functor.curry.obj Z ⋙ (Functor.whiskeringLeft C D SSet.{u}).obj q :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      ext c : 2
      exact congrArg (fun g : q.obj c ⟶ q.obj c => Z.map ((f, g) : (x, q.obj c) ⟶ (y, q.obj c)))
        (q.map_id c)
  let ε : Functor.uncurry.obj (Functor.curry.obj G ⋙ homotopyLan q) ⟶
      Functor.uncurry.obj (Functor.curry.obj Z) :=
    Functor.uncurry.map (Functor.whiskerRight (Functor.curry.map τ ≫ e.hom) (homotopyLan q) ≫
      Functor.whiskerLeft (Functor.curry.obj Z) (homotopyLan.counit q))
  refine .rel _ _ ⟨ε ≫ Functor.currying.counitIso.hom.app Z, fun x => ?_⟩
  rw [NatTrans.comp_app]
  obtain ⟨I, _, Φ, hΦ, hI, h⟩ := hq x.2
  exact (homotopyLan.isWeakEquivalence_map_comp_counit ((Functor.curry.map τ ≫ e.hom).app x.1) Φ hI
    h fun i => hΦ i x.1).comp (isWeakEquivalence_of_isIso _)

end Small

variable {C D : Type w} [SmallCategory C] [SmallCategory D]

/-- The homotopy left Kan extension along a functor of categories in a smaller universe. -/
def uliftHomotopyLan (q : C ⥤ D) : (C ⥤ SSet.{max u w}) ⥤ (D ⥤ SSet.{max u w}) :=
  (Functor.whiskeringLeft _ _ _).obj (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙
    homotopyLan (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D) ⋙
      (Functor.whiskeringLeft _ _ _).obj (AsSmall.up : D ⥤ AsSmall.{u} D)

variable {q : C ⥤ D} {E : Type*} [Category* E]

/-- Homotopy left Kan extensions of weakly equivalent families of diagrams are weakly
equivalent. -/
theorem _root_.CobordismProgram.AreWeaklyEquivalent.uliftHomotopyLan (q : C ⥤ D)
    {F F' : E × C ⥤ SSet.{max u w}} (h : AreWeaklyEquivalent F F') :
    AreWeaklyEquivalent
      (Functor.uncurry.obj (Functor.curry.obj F ⋙ HigherCat.uliftHomotopyLan.{u} q))
      (Functor.uncurry.obj (Functor.curry.obj F' ⋙ HigherCat.uliftHomotopyLan.{u} q)) := by
  have h' : AreWeaklyEquivalent ((𝟭 E).prod (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ F)
      ((𝟭 E).prod (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ F') := h.whiskerLeft _
  exact (h'.homotopyLan (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D)).whiskerLeft
    ((𝟭 E).prod (AsSmall.up : D ⥤ AsSmall.{u} D))

/-- A map `τ` from a family `G` of diagrams on `C` to the restriction of a family `Z` of diagrams on
`D` makes the homotopy left Kan extension of `G` weakly equivalent to `Z`, if there are contractible
final parts of maps `q c ⟶ d` for which the composites of `τ` and `Z` are weak equivalences. -/
theorem HasContractibleFinalParts.areWeaklyEquivalent_uliftHomotopyLan
    {G : E × C ⥤ SSet.{max u w}} {Z : E × D ⥤ SSet.{max u w}} (τ : G ⟶ (𝟭 E).prod q ⋙ Z)
    (hq : HasContractibleFinalParts q fun c d f => ∀ e, IsWeakEquivalence
      (τ.app (e, c) ≫ Z.map ((𝟙 e, f) : (e, q.obj c) ⟶ (e, d)))) :
    AreWeaklyEquivalent (Functor.uncurry.obj (Functor.curry.obj G ⋙ uliftHomotopyLan.{u} q)) Z := by
  let τ' : (𝟭 E).prod (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ G ⟶
      (𝟭 E).prod (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D) ⋙
        (𝟭 E).prod (AsSmall.down : AsSmall.{u} D ⥤ D) ⋙ Z :=
    Functor.whiskerLeft ((𝟭 E).prod (AsSmall.down : AsSmall.{u} C ⥤ C)) τ
  exact (HasContractibleFinalParts.areWeaklyEquivalent_homotopyLan τ' hq.asSmall).whiskerLeft
    ((𝟭 E).prod (AsSmall.up : D ⥤ AsSmall.{u} D))

/-- If a family of diagrams on `C` is weakly equivalent to the restriction of a family on `D`, then
its homotopy left Kan extension is weakly equivalent to the family on `D`. -/
theorem HasContractibleLifts.areWeaklyEquivalent_uliftHomotopyLan (hq : HasContractibleLifts q)
    {F : E × C ⥤ SSet.{max u w}} {Z : E × D ⥤ SSet.{max u w}}
    (h : AreWeaklyEquivalent F ((𝟭 E).prod q ⋙ Z)) :
    AreWeaklyEquivalent (Functor.uncurry.obj (Functor.curry.obj F ⋙ uliftHomotopyLan.{u} q)) Z := by
  refine (h.uliftHomotopyLan.{u} q).trans _ _ _
    (HasContractibleFinalParts.areWeaklyEquivalent_uliftHomotopyLan.{u} (𝟙 _) fun d => ?_)
  obtain ⟨I, _, Φ, hΦ, h⟩ := hq d
  refine ⟨I, inferInstance, Φ, fun i e => ?_, h⟩
  have := (isIso_prod_iff E D (f := ((𝟙 e, (Φ.obj i).hom) :
    (e, q.obj (Φ.obj i).left) ⟶ (e, d)))).2 ⟨inferInstance, hΦ i⟩
  exact (isWeakEquivalence_id _).comp (isWeakEquivalence_of_isIso _)

/-- Two diagrams of simplicial sets are weakly equivalent if their restrictions along a functor
with contractible lifts are. -/
theorem areWeaklyEquivalent_of_restrict (hq : HasContractibleLifts q)
    {Z Z' : E × D ⥤ SSet.{max u w}}
    (hZ : AreWeaklyEquivalent ((𝟭 E).prod q ⋙ Z) ((𝟭 E).prod q ⋙ Z')) :
    AreWeaklyEquivalent Z Z' :=
  ((hq.areWeaklyEquivalent_uliftHomotopyLan.{u} (.refl _)).symm _ _).trans _ _ _
    (hq.areWeaklyEquivalent_uliftHomotopyLan.{u} hZ)

end HigherCat
