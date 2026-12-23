import Canon.Lemmas.HigherCat.IsoNerve
import Canon.Lemmas.HigherCat.NerveIsofibration

/-!
# The arrows of the classification diagram of a category

The classification diagram `N(C, Iso C)` of a category `C` receives a map from the nerve of `C`,
regarded as a simplicial space with discrete levels: a chain of `n` arrows of `C` is a vertex
of the level `n`, which is the nerve of the groupoid of such chains and their isomorphisms.

The map from the space of arrows of the classification diagram to the product of two copies of
its space of objects, which sends an arrow to its source and its target, is a Kan fibration:
isomorphisms of the source and of the target of an arrow of `C` extend to an isomorphism of
arrows. Its fibre over a pair of objects `x`, `y` of `C` is the discrete set of the arrows of
`C` from `x` to `y`: an isomorphism of arrows that is the identity on source and target is an
identity.

For a groupoid `G` the constant simplicial space on the nerve of `G` maps to the classification
diagram of `G` by a weak homotopy equivalence at every level.

## Main definitions

* `HigherCat.isoNerveIncl C`: the map from the nerve of `C` to the classification diagram.
* `HigherCat.isoNerveConst G`: the map from the constant simplicial space on the nerve of a
  groupoid `G` to the classification diagram.

## Main results

* `HigherCat.fibration_lift_isoNerve_map_const`: source and target form a Kan fibration.
* `HigherCat.isPullback_isoNerveIncl_app_one`: its fibres are the sets of arrows of `C`.
* `HigherCat.isWeakEquivalence_isoNerveConst_app`: the levelwise weak homotopy equivalence for
  a groupoid.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable (C : Type u) [Category.{v} C]

/-! ### Identities of the groupoids of chains -/

section Core

variable {C} {J : Type*} [Category J]

/-- The isomorphism underlying an identity arrow of a core, given by an equality of objects. -/
theorem core_eqToHom_iso_hom {D : Type*} [Category D] {X Y : Core D} (h : X = Y) :
    (eqToHom h).iso.hom = eqToHom (congrArg Core.of h) := by
  subst h
  rfl

/-- The components of an identity arrow of a groupoid of functors and their isomorphisms, given
by an equality of objects. -/
theorem core_eqToHom_iso_hom_app {X Y : Core (J ⥤ C)} (h : X = Y) (j : J) :
    (eqToHom h).iso.hom.app j = eqToHom (congrArg (fun Z : Core (J ⥤ C) => Z.of.obj j) h) := by
  subst h
  rfl

/-- An isomorphism of functors all of whose components are identities is an identity arrow of
the groupoid of functors and their isomorphisms. -/
theorem core_exists_eq_eqToHom {e e' : Core (J ⥤ C)} (ε : e ⟶ e')
    (h : ∀ j : J, ∃ hj : e.of.obj j = e'.of.obj j, ε.iso.hom.app j = eqToHom hj) :
    ∃ h' : e = e', ε = eqToHom h' := by
  have hF : e.of = e'.of :=
    Functor.ext_of_iso ε.iso (fun j => (h j).choose) (fun j => (h j).choose_spec)
  obtain ⟨F⟩ := e
  obtain ⟨F'⟩ := e'
  obtain rfl : F = F' := hF
  refine ⟨rfl, Core.hom_ext (NatTrans.ext (funext fun j => ?_))⟩
  obtain ⟨hj, ej⟩ := h j
  rw [ej]
  rfl

end Core

/-! ### Source and target of the arrows -/

section Ends

/-- The functor from the groupoid of arrows of `C` to the groupoid of objects of `C` sending
an arrow to its vertex `j`. -/
abbrev arrowEnd (j : Fin 2) : Core (Fin 2 ⥤ C) ⥤ Core (Fin 1 ⥤ C) :=
  (restrictChain C (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).core

/-- Isomorphisms out of the source and out of the target of an arrow of `C` are the components
of an isomorphism from that arrow to an arrow between their targets, the conjugate arrow. -/
theorem exists_lift_arrowEnd (e : Core (Fin 2 ⥤ C)) (b₁ b₂ : Core (Fin 1 ⥤ C))
    (β₁ : (arrowEnd C 0).obj e ⟶ b₁) (β₂ : (arrowEnd C 1).obj e ⟶ b₂) :
    ∃ (e' : Core (Fin 2 ⥤ C)) (ε : e ⟶ e') (h₁ : (arrowEnd C 0).obj e' = b₁)
      (h₂ : (arrowEnd C 1).obj e' = b₂),
      (arrowEnd C 0).map ε = β₁ ≫ eqToHom h₁.symm ∧
        (arrowEnd C 1).map ε = β₂ ≫ eqToHom h₂.symm := by
  let F : ComposableArrows C 1 := e.of
  let a₀ : F.left ≅ b₁.of.obj 0 := β₁.iso.app 0
  let a₁ : F.right ≅ b₂.of.obj 0 := β₂.iso.app 0
  let G : ComposableArrows C 1 := ComposableArrows.mk₁ (a₀.inv ≫ F.hom ≫ a₁.hom)
  have h₁' : (restrictChain C (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).obj G = b₁.of :=
    ComposableArrows.ext₀ rfl
  have h₂' : (restrictChain C (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).obj G = b₂.of :=
    ComposableArrows.ext₀ rfl
  have h₁ : (arrowEnd C 0).obj (Core.mk G) = b₁ := congrArg Core.mk h₁'
  have h₂ : (arrowEnd C 1).obj (Core.mk G) = b₂ := congrArg Core.mk h₂'
  have w : F.hom ≫ a₁.hom = a₀.hom ≫ G.hom := by
    change F.hom ≫ a₁.hom = a₀.hom ≫ a₀.inv ≫ F.hom ≫ a₁.hom
    rw [Iso.hom_inv_id_assoc]
  refine ⟨Core.mk G, ⟨ComposableArrows.isoMk₁ a₀ a₁ w⟩, h₁, h₂, ?_, ?_⟩
  · refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app, core_eqToHom_iso_hom,
      eqToHom_app]
    exact (Category.comp_id _).symm
  · refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app, core_eqToHom_iso_hom,
      eqToHom_app]
    exact (Category.comp_id _).symm

/-- An isomorphism of arrows of `C` whose components at the source and at the target are
identities is an identity. -/
theorem exists_eq_eqToHom_of_arrowEnd_map {e e' : Core (Fin 2 ⥤ C)} (ε : e ⟶ e')
    (h₁ : (arrowEnd C 0).obj e = (arrowEnd C 0).obj e')
    (h₂ : (arrowEnd C 1).obj e = (arrowEnd C 1).obj e')
    (hε₁ : (arrowEnd C 0).map ε = eqToHom h₁) (hε₂ : (arrowEnd C 1).map ε = eqToHom h₂) :
    ∃ h : e = e', ε = eqToHom h := by
  refine core_exists_eq_eqToHom ε (fun j => ?_)
  have key : ∀ (i : Fin 2) (h : (arrowEnd C i).obj e = (arrowEnd C i).obj e'),
      (arrowEnd C i).map ε = eqToHom h →
        ∃ hi : e.of.obj i = e'.of.obj i, ε.iso.hom.app i = eqToHom hi := by
    intro i h hε
    have h' := congrArg (fun φ => φ.iso.hom.app (0 : Fin 1)) hε
    simp only [core_eqToHom_iso_hom, eqToHom_app] at h'
    exact ⟨_, h'⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by
    rcases j with ⟨_ | _ | j, hj⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  · exact key 0 h₁ hε₁
  · exact key 1 h₂ hε₂

/-- The map from the space of arrows of the classification diagram of a category to the product
of two copies of its space of objects, sending an arrow to its source and its target, is a Kan
fibration. -/
theorem fibration_lift_isoNerve_map_const :
    Fibration (lift ((isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) :=
  fibration_lift_nerveMap_of_exists_lift (arrowEnd C 0) (arrowEnd C 1) (exists_lift_arrowEnd C)

end Ends

/-! ### The nerve inside the classification diagram -/

/-- The natural map from the nerve of a category `C`, regarded as a simplicial space with
discrete levels, to the classification diagram of `C`: a chain of `n` arrows of `C` is a vertex
of the level `n`, the nerve of the groupoid of such chains. -/
def isoNerveIncl : nerve C ⋙ discrete ⟶ isoNerve C where
  app n :=
    { app := fun k => ↾fun (F : Fin (n.unop.len + 1) ⥤ C) =>
        ((Functor.const (Fin (k.unop.len + 1))).obj (Core.mk F) :
          Fin (k.unop.len + 1) ⥤ Core (Fin (n.unop.len + 1) ⥤ C))
      naturality := fun _ _ _ => rfl }
  naturality := fun n m θ => by
    ext k F
    let F' : Fin (n.unop.len + 1) ⥤ C := F
    change (Functor.const (Fin (k.unop.len + 1))).obj (Core.mk ((restrictChain C θ.unop).obj F')) =
      (Functor.const (Fin (k.unop.len + 1))).obj (Core.mk F') ⋙ (restrictChain C θ.unop).core
    exact (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp)).symm

/-- The arrows of `C` with given source and target are the fibre of the space of arrows of the
classification diagram over the corresponding pair of objects: for a map `ι` from a type `S`
that is a bijection onto the arrows of `C` from `x` to `y`, the discrete simplicial set on `S`
is the pullback of the point `(x, y)` along the map sending an arrow of the classification
diagram to its source and target. -/
theorem isPullback_isoNerveIncl_app_one (x y : (nerve C) _⦋0⦌) {S : Type (max u v)}
    (ι : S → (nerve C) _⦋1⦌) (hι : Function.Injective ι)
    (hS : ∀ e : (nerve C) _⦋1⦌, (∃ s, ι s = e) ↔
      (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = x ∧
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = y)
    (q : discrete.obj S ⟶ Δ[0]) :
    IsPullback (discrete.map (↾ι) ≫ (isoNerveIncl C).app (op ⦋1⦌)) q
      (lift ((isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((isoNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (SSet.const (((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) x))
        (SSet.const (((isoNerveIncl C).app (op ⦋0⦌)).app (op ⦋0⦌) y))) := by
  refine isPullback_discrete_nerve _ q (arrowEnd C 0) (arrowEnd C 1) _ _
    (fun e e' ε h₁ h₂ hε₁ hε₂ => exists_eq_eqToHom_of_arrowEnd_map C ε h₁ h₂ hε₁ hε₂) ?_ ?_ ?_
  · intro s s' h
    exact hι (congrArg (fun G : Fin 1 ⥤ Core (Fin 2 ⥤ C) => (G.obj 0).of) h)
  · intro s
    obtain ⟨h₁, h₂⟩ := (hS (ι s)).1 ⟨s, rfl⟩
    exact ⟨ComposableArrows.ext₀ (congrArg Core.mk h₁), ComposableArrows.ext₀ (congrArg Core.mk h₂)⟩
  · intro w hw₁ hw₂
    obtain ⟨s, hs⟩ := (hS (w.obj 0).of).2
      ⟨congrArg (fun G : Fin 1 ⥤ Core (Fin 1 ⥤ C) => (G.obj 0).of) hw₁,
        congrArg (fun G : Fin 1 ⥤ Core (Fin 1 ⥤ C) => (G.obj 0).of) hw₂⟩
    exact ⟨s, ComposableArrows.ext₀ (congrArg Core.mk hs)⟩

/-! ### Groupoids -/

section Groupoid

variable (G : Type u) [Groupoid.{v} G]

/-- The functor from a groupoid `G` to the groupoid of chains of `n` arrows of `G` and their
isomorphisms that sends an object to the constant chain on it. -/
abbrev constChain (n : ℕ) : G ⥤ Core (Fin (n + 1) ⥤ G) :=
  Core.functorToCore (Functor.const (Fin (n + 1)))

/-- The map from the constant simplicial space on the nerve of a groupoid `G` to the
classification diagram of `G`: at the level `n` it composes a chain of arrows of `G` with the
functor sending an object to the constant chain of `n` arrows on it. -/
def isoNerveConst : (SimplicialObject.const SSet.{max u v}).obj (nerve G) ⟶ isoNerve G where
  app n :=
    { app := fun k => ↾fun (X : Fin (k.unop.len + 1) ⥤ G) => X ⋙ constChain G n.unop.len
      naturality := fun _ _ _ => rfl }
  naturality := fun _ _ _ => rfl

/-- The functor from the groupoid of chains of no arrows of a groupoid `G` to `G` sending such
a chain to its only object. -/
def chainZeroObj : Core (Fin (0 + 1) ⥤ G) ⥤ G where
  obj F := F.of.obj 0
  map ε := ε.iso.hom.app 0

/-- A chain of no arrows is the constant chain on its only object. -/
theorem chainZeroObj_comp_constChain : chainZeroObj G ⋙ constChain G 0 = 𝟭 _ := by
  have hobj : ∀ F : Core (Fin (0 + 1) ⥤ G), (chainZeroObj G ⋙ constChain G 0).obj F = F :=
    fun F => congrArg Core.mk
      (ComposableArrows.ext₀ (F := (Functor.const (Fin (0 + 1))).obj (F.of.obj 0)) (G := F.of) rfl)
  refine CategoryTheory.Functor.ext hobj
    (fun F F' ε => Core.hom_ext (NatTrans.ext (funext fun j => ?_)))
  obtain rfl : j = 0 := Fin.ext (by have := j.isLt; omega)
  have e₁ := core_eqToHom_iso_hom_app (hobj F) 0
  have e₂ := core_eqToHom_iso_hom_app (hobj F').symm 0
  change ε.iso.hom.app 0 =
    (eqToHom (hobj F)).iso.hom.app 0 ≫ ε.iso.hom.app 0 ≫ (eqToHom (hobj F').symm).iso.hom.app 0
  rw [e₁, e₂]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The constant simplicial space on the nerve of a groupoid maps to its classification diagram
by a weak homotopy equivalence at every level: at the level `0` the map is an isomorphism, and
the degeneracy maps of the classification diagram of a groupoid are weak homotopy
equivalences. -/
theorem isWeakEquivalence_isoNerveConst_app (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((isoNerveConst G).app n) := by
  have h₀ : IsIso ((isoNerveConst G).app (op ⦋0⦌)) :=
    ⟨{ app := fun k => ↾fun (Y : Fin (k.unop.len + 1) ⥤ Core (Fin (0 + 1) ⥤ G)) =>
         Y ⋙ chainZeroObj G
       naturality := fun _ _ _ => rfl }, rfl, by
      ext k Y
      exact congrArg (fun Φ => (Y : Fin (k.unop.len + 1) ⥤ Core (Fin (0 + 1) ⥤ G)) ⋙ Φ)
        (chainZeroObj_comp_constChain G)⟩
  have h₁ := (isoNerveConst G).naturality (n.unop.const ⦋0⦌ 0).op
  rw [show ((SimplicialObject.const SSet.{max u v}).obj (nerve G)).map (n.unop.const ⦋0⦌ 0).op =
    𝟙 _ from rfl, Category.id_comp] at h₁
  rw [h₁]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_isoNerve_map G _)

end Groupoid

end HigherCat
