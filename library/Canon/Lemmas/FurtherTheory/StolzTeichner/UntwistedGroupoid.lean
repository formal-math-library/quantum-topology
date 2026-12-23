import Canon.Lemmas.FurtherTheory.StolzTeichner.Untwisted

/-!
# The groupoid of untwisted field theories

The isomorphisms of untwisted field theories are the natural isomorphisms of symmetric monoidal
functors on the bordisms.  The groupoid of the field theories of the constant twist is isomorphic to
that of the untwisted ones.

## Main definitions

* `FurtherTheory.UntwistedTheory.Iso`: the isomorphisms of untwisted field theories.
* `FurtherTheory.untwistFunctor`: the functor from the field theories of the constant twist to the
  untwisted ones, which is bijective on objects and on isomorphisms.
-/

open TopologicalSpace Set
open scoped CategoryTheory Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open ModuleSheaf Bordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

namespace UntwistedTheory

/-- An isomorphism of untwisted field theories: isomorphisms of the families of all collars that are
natural in the collars and the bordisms and respect products and units. -/
structure Iso (Φ Ψ : UntwistedTheory.{u} I X) where
  /-- The isomorphism at each collar. -/
  hom : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S),
    ModuleSheaf.Hom (.id S) (Φ.obj A) (Ψ.obj A)
  /-- Its inverse. -/
  inv : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S),
    ModuleSheaf.Hom (.id S) (Ψ.obj A) (Φ.obj A)
  inv_hom : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) U (x : (Φ.obj A).sections U),
    (inv A).app U ((hom A).app U x) = x
  hom_inv : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) U (x : (Ψ.obj A).sections U),
    (hom A).app U ((inv A).app U x) = x
  hom_map : ∀ {S' S : CSManifold.{u}} {f : CSManifold.Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Map f (refl A') (refl A)) U x,
      (hom A').app _ ((Φ.map φ).app U x) = (Ψ.map φ).app U ((hom A).app U x)
  hom_hom : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} (B : Bordism.Over A₀ A₁)
    U x, (hom A₁).app U ((Φ.hom B).app U x) = (Ψ.hom B).app U ((hom A₀).app U x)
  hom_union : ∀ {S : CSManifold.{u}} {A C D : Collar.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) U x y, (hom D).app U ((Φ.union w).app U x y) =
      (Ψ.union w).app U ((hom A).app U x) ((hom C).app U y)
  hom_unit : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) (h : IsEmpty A.1.core.space),
    (hom A).app ⊤ (Φ.unit A h) = Ψ.unit A h

/-- The groupoid of untwisted field theories. -/
instance : CategoryTheory.Category (UntwistedTheory.{u} I X) where
  Hom := Iso
  id _ :=
    { hom := fun _ => .id _
      inv := fun _ => .id _
      inv_hom := fun _ _ _ => rfl
      hom_inv := fun _ _ _ => rfl
      hom_map := fun _ _ _ => rfl
      hom_hom := fun _ _ _ => rfl
      hom_union := fun _ _ _ _ => rfl
      hom_unit := fun _ _ => rfl }
  comp e e' :=
    { hom := fun A => (e'.hom A).comp (e.hom A)
      inv := fun A => (e.inv A).comp (e'.inv A)
      inv_hom := fun A U x => (congrArg _ (e'.inv_hom A U _)).trans (e.inv_hom A U x)
      hom_inv := fun A U x => (congrArg _ (e.hom_inv A U _)).trans (e'.hom_inv A U x)
      hom_map := fun φ U x => (congrArg _ (e.hom_map φ U x)).trans (e'.hom_map φ U _)
      hom_hom := fun B U x => (congrArg _ (e.hom_hom B U x)).trans (e'.hom_hom B U _)
      hom_union := fun w U x y => (congrArg _ (e.hom_union w U x y)).trans (e'.hom_union w U _ _)
      hom_unit := fun A h => (congrArg _ (e.hom_unit A h)).trans (e'.hom_unit A h) }

end UntwistedTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- The functor that takes a field theory of the constant twist to the untwisted one, with the same
maps as isomorphisms. -/
def untwistFunctor (g : C^∞⟮I, X; K, Z⟯) :
    FieldTheory (constantTwist.{u} K Z) I X g ⥤ UntwistedTheory.{u} I X where
  obj := FieldTheory.untwist
  map {Φ Ψ} e :=
    { hom := e.hom
      inv := e.inv
      inv_hom := e.inv_hom
      hom_inv := e.hom_inv
      hom_map := e.hom_map
      hom_hom := fun {S _ A₁} B U x => by
        refine (congrArg ((e.hom A₁).app U) (Φ.evolution_apply B x)).trans ?_
        exact (e.hom_act B U (1 : S.functions U) x).trans (Ψ.evolution_apply B _).symm
      hom_union := e.hom_union
      hom_unit := e.hom_unit }

/-- The functor is bijective on objects. -/
theorem bijective_untwistFunctor_obj (g : C^∞⟮I, X; K, Z⟯) :
    Function.Bijective (untwistFunctor.{u} (I := I) (X := X) g).obj :=
  (untwistedEquiv g).bijective

/-- The functor is bijective on isomorphisms. -/
theorem bijective_untwistFunctor_map (g : C^∞⟮I, X; K, Z⟯)
    (Φ Ψ : FieldTheory (constantTwist.{u} K Z) I X g) : Function.Bijective
      ((untwistFunctor g).map :
        (Φ ⟶ Ψ) → ((untwistFunctor g).obj Φ ⟶ (untwistFunctor g).obj Ψ)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun e =>
    { hom := e.hom
      inv := e.inv
      inv_hom := e.inv_hom
      hom_inv := e.hom_inv
      hom_map := e.hom_map
      hom_act := fun {S _ A₁} B U x y => ?_
      hom_union := e.hom_union
      hom_unit := e.hom_unit }, fun _ => rfl, fun _ => rfl⟩
  rw [← Φ.smul_evolution B x, ← Ψ.smul_evolution B x]
  exact ((e.hom A₁).app_smul U (x : S.functions U) _).trans (congrArg _ (e.hom_hom B U y))

end FurtherTheory

end
