import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Invariants of the homotopy category of simplicial sets with an action

An isomorphism with a point in the homotopy category of simplicial sets with an action of a
simplicial monoid comes from a weakly contractible simplicial set, and isomorphic objects of this
homotopy category have a path component fixed by a given vertex of the monoid at the same time.

## Main results

* `HigherCat.isWeakEquivalence_toUnit_of_localization_iso`.
* `HigherCat.exists_fixed_component_of_localization_iso`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherCat

variable {G : SSet.{0}} [MonObj G]

/-- Postcomposition on homotopy classes. -/
def HomotopyClass.postcompose (X : SSet.{0}) {W W' : SSet.{0}} (c : W ⟶ W') :
    HomotopyClass X W → HomotopyClass X W' :=
  Quot.lift (fun g => HomotopyClass.mk (g ≫ c)) fun _ _ ⟨H⟩ => Quot.sound
    ⟨{ h := H.h ≫ c
       h₀ := by simp
       h₁ := by simp
       rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }⟩

variable (G) in
/-- The homotopy classes of the maps of the underlying simplicial set into the Kan complexes. -/
def homotopyClassesFunctor : Mod SSet.{0} G ⥤
    (ObjectProperty.FullSubcategory (fun W : SSet.{0} => SSet.KanComplex W) ⥤ Type)ᵒᵖ where
  obj X := op
    { obj := fun W => HomotopyClass X.X W.obj
      map := fun c => ↾HomotopyClass.postcompose X.X c.hom
      map_id := fun W => by
        ext a
        obtain ⟨a, rfl⟩ := Quot.exists_rep a
        exact congrArg HomotopyClass.mk (Category.comp_id a)
      map_comp := fun c c' => by
        ext a
        obtain ⟨a, rfl⟩ := Quot.exists_rep a
        exact congrArg HomotopyClass.mk (Category.assoc a c.hom c'.hom).symm }
  map {X Y} f := Quiver.Hom.op
    { app := fun W => ↾HomotopyClass.precomp f.hom W.obj
      naturality := fun W W' c => by
        ext a
        obtain ⟨a, rfl⟩ := Quot.exists_rep a
        exact congrArg HomotopyClass.mk (Category.assoc f.hom a c.hom).symm }
  map_id X := Quiver.Hom.unop_inj <| by
    ext W a
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    exact congrArg HomotopyClass.mk (Category.id_comp a)
  map_comp f g := Quiver.Hom.unop_inj <| by
    ext W a
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    exact congrArg HomotopyClass.mk (Category.assoc f.hom g.hom a)

/-- A simplicial set with an action that is a point in the homotopy category is weakly
contractible. -/
theorem isWeakEquivalence_toUnit_of_localization_iso (X : Mod SSet.{0} G)
    (m : ModObj G (𝟙_ SSet.{0})) :
    let V : MorphismProperty (Mod SSet.{0} G) := fun _ _ f => IsEquivariantWeakEquivalence f
    (V.Q.obj X ≅ V.Q.obj { X := 𝟙_ SSet.{0}, mod := m }) →
      IsWeakEquivalence (toUnit X.X) := by
  intro V e
  let Φ := homotopyClassesFunctor G
  have hΦ : V.IsInvertedBy Φ := fun A B f hf => by
    have : ∀ W, IsIso ((Φ.map f).unop.app W) := fun W => by
      have := W.property
      exact (isIso_iff_bijective _).2 (hf W.obj)
    have : IsIso (Φ.map f).unop := NatIso.isIso_of_isIso_app _
    exact (isIso_unop_iff _).1 this
  let r := Localization.fac Φ hΦ V.Q
  let i : Φ.obj X ≅ Φ.obj { X := 𝟙_ SSet.{0}, mod := m } :=
    (r.app X).symm ≪≫ (Localization.lift Φ hΦ V.Q).mapIso e ≪≫ r.app _
  let η := i.unop
  intro W hW
  let P : ObjectProperty.FullSubcategory (fun W : SSet.{0} => SSet.KanComplex W) :=
    ⟨𝟙_ SSet.{0}, kanComplex_tensorUnit⟩
  let W' : ObjectProperty.FullSubcategory (fun W : SSet.{0} => SSet.KanComplex W) := ⟨W, hW⟩
  have key : ∀ c : 𝟙_ SSet.{0} ⟶ W,
      η.hom.app W' (HomotopyClass.mk c) = HomotopyClass.mk (toUnit X.X ≫ c) := by
    intro c
    let c' : P ⟶ W' := ObjectProperty.homMk c
    obtain ⟨a, ha⟩ := Quot.exists_rep (η.hom.app P (HomotopyClass.mk (𝟙 _)))
    refine (congrArg (fun f => η.hom.app W' (HomotopyClass.mk f)) (Category.id_comp c).symm).trans
      ((ConcreteCategory.congr_hom (η.hom.naturality c') (HomotopyClass.mk (𝟙 _))).trans ?_)
    refine (congrArg (HomotopyClass.postcompose X.X c) ha.symm).trans ?_
    exact congrArg (fun f => HomotopyClass.mk (f ≫ c)) (toUnit_unique a (toUnit _))
  have e' : HomotopyClass.precomp (toUnit X.X) W = fun a => η.hom.app W' a := by
    funext a
    obtain ⟨c, rfl⟩ := Quot.exists_rep a
    exact (key c).symm
  rw [e']
  exact (isIso_iff_bijective (η.hom.app W')).1 inferInstance

/-- The translation of a simplicial set with an action by a vertex of the monoid. -/
def translateByVertex (g : G _⦋0⦌) (X : Mod SSet.{0} G) : X.X ⟶ X.X where
  app k := ↾fun x => smulApp G X.X (G.map (SimplexCategory.const k.unop ⦋0⦌ 0).op g) x
  naturality k k' θ := by
    ext x
    refine Eq.trans ?_ (map_smulApp G X.X θ _ x).symm
    refine congrArg (fun a => smulApp G X.X a (X.X.map θ x)) ?_
    refine Eq.trans (congrArg (fun φ => G.map φ g) ?_) (G.map_comp_apply _ θ g)
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Equivariant maps commute with the translations on path components. -/
theorem mapπ₀_translateByVertex (g : G _⦋0⦌) {X Y : Mod SSet.{0} G} (f : X ⟶ Y)
    (c : SSet.π₀ X.X) :
    SSet.mapπ₀ f.hom (SSet.mapπ₀ (translateByVertex g X) c) =
      SSet.mapπ₀ (translateByVertex g Y) (SSet.mapπ₀ f.hom c) := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact congrArg SSet.π₀.mk ((isModHom_iff_smulApp G _ _ f.hom).1 inferInstance _ _ x)

/-- The path components fixed by the translation by a vertex. -/
def fixedComponents (g : G _⦋0⦌) : Mod SSet.{0} G ⥤ Type where
  obj X := {c : SSet.π₀ X.X // SSet.mapπ₀ (translateByVertex g X) c = c}
  map {X Y} f := ↾fun c => ⟨SSet.mapπ₀ f.hom c.1,
    (mapπ₀_translateByVertex g f c.1).symm.trans (congrArg _ c.2)⟩
  map_id X := by
    ext ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    rfl
  map_comp f f' := by
    ext ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    rfl

/-- Isomorphic objects of the homotopy category have a fixed path component at the same time. -/
theorem exists_fixed_component_of_localization_iso (g : G _⦋0⦌) {X Y : Mod SSet.{0} G}
    (x : X.X _⦋0⦌) (hx : SSet.π₀.mk (smulApp G X.X g x) = SSet.π₀.mk x) :
    let V : MorphismProperty (Mod SSet.{0} G) := fun _ _ f => IsEquivariantWeakEquivalence f
    (V.Q.obj X ≅ V.Q.obj Y) →
      ∃ y : Y.X _⦋0⦌, SSet.π₀.mk (smulApp G Y.X g y) = SSet.π₀.mk y := by
  intro V e
  let Ψ := fixedComponents g
  have hΨ : V.IsInvertedBy Ψ := fun A B f hf => by
    refine (isIso_iff_bijective _).2
      ⟨fun a b h => Subtype.ext (hf.bijective_mapπ₀.1 (congrArg Subtype.val h)), fun b => ?_⟩
    obtain ⟨a, ha⟩ := hf.bijective_mapπ₀.2 b.1
    refine ⟨⟨a, hf.bijective_mapπ₀.1 ?_⟩, Subtype.ext ha⟩
    rw [mapπ₀_translateByVertex, ha]
    exact b.2
  have hg : ∀ Z : Mod SSet.{0} G, ∀ z : Z.X _⦋0⦌,
      SSet.mapπ₀ (translateByVertex g Z) (SSet.π₀.mk z) = SSet.π₀.mk (smulApp G Z.X g z) := by
    intro Z z
    refine congrArg (fun a => SSet.π₀.mk (smulApp G Z.X a z)) ?_
    refine (congrArg (fun φ => G.map φ g) ?_).trans (ConcreteCategory.congr_hom (G.map_id _) g)
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  let r := Localization.fac Ψ hΨ V.Q
  let b := (r.app X).inv ≫ (Localization.lift Ψ hΨ V.Q).map e.hom ≫ (r.app Y).hom
  let c := b ⟨SSet.π₀.mk x, (hg X x).trans hx⟩
  obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective c.1
  refine ⟨y, ?_⟩
  rw [← hg, hy]
  exact c.2

end HigherCat
