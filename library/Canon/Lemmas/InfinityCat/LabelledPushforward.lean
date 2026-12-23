import Canon.Lemmas.HigherCat.LabelledDiagram

/-!
# Pushforwards of families with labelled equalities are strictly functorial

A morphism of families onto the pushforward of its source is unique over its pointed map, so
two functors of families that receive such morphisms from a third, over the same pointed maps,
are equal.  In particular the pushforward functors between the fibres compose strictly and
commute with the maps of labels.

## Main definitions and results

* `InfinityCat.LabFam.functor_ext_of_pushTransformations`: two functors that receive push
  morphisms over the same pointed maps are equal.
* `InfinityCat.LabFam.pushFunctor_comp`, `InfinityCat.LabFam.pushFunctor_id`.
* `InfinityCat.LabFam.mapFibre_comp_pushFunctor`
* `InfinityCat.LabFam.fibreNerve`: the nerves of the fibres, as a functor of the pointed finite
  set and of the simplex along which the labels are differences.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace LabFam

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B]

/-- An identity is a morphism onto the pushforward of its source. -/
theorem IsPushHom.id (X : LabFam A) : IsPushHom (𝟙 X) :=
  ⟨fun b => congrFun (SumFam.push_some X.mem) b, rfl⟩

/-- Morphisms onto pushforwards compose. -/
theorem IsPushHom.comp {X Y Z : LabFam A} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsPushHom f)
    (hg : IsPushHom g) : IsPushHom (f ≫ g) := by
  refine ⟨fun c => ?_, funext fun c => ?_⟩
  · change SumFam.push (fun a => (f.map a).bind g.map) X.mem c = Z.mem c
    rw [SumFam.push_bind, show SumFam.push f.map X.mem = Y.mem from funext hf.1]
    exact hg.1 c
  · change (if CanLabel (fun a => (f.map a).bind g.map) X.mem Z.mem c then
      g.lab c + SumFam.push g.map f.lab c else 0) = 0
    rw [hf.2, hg.2, push_zero, Pi.zero_apply, add_zero]
    exact ite_self _

/-- A map of labels keeps morphisms onto pushforwards. -/
theorem IsPushHom.mapLab {X Y : LabFam A} {f : X ⟶ Y} (hf : IsPushHom f) (φ : A →+ B) :
    IsPushHom ((LabFam.mapLab φ).map f) :=
  ⟨hf.1, funext fun b => (congrArg φ (congrFun hf.2 b)).trans φ.map_zero⟩

/-- Two functors of families are equal if they receive morphisms onto pushforwards from one
functor, over the same pointed maps, and have the same composite to pointed finite sets. -/
theorem functor_ext_of_pushTransformations {C : Type} [Category.{0} C] {P F G : C ⥤ LabFam A}
    (σ : P ⟶ F) (τ : P ⟶ G) (hσ : ∀ c, IsPushHom (σ.app c)) (hτ : ∀ c, IsPushHom (τ.app c))
    (hidx : F ⋙ index A = G ⋙ index A) (hmap : ∀ c, HEq (σ.app c).map (τ.app c).map) :
    F = G := by
  have hobj : ∀ c, F.obj c = G.obj c ∧ HEq (σ.app c) (τ.app c) := fun c =>
    (hσ c).eq_and_heq (hτ c) rfl (congrArg ULift.down (Functor.congr_obj hidx c)) (hmap c)
  refine CategoryTheory.Functor.hext (fun c => (hobj c).1) fun c d f => ?_
  exact (hσ c).square_heq rfl (hobj c).1 rfl (hobj d).1 (hobj c).2 HEq.rfl (hobj d).2
    (σ.naturality f).symm (τ.naturality f).symm
    (congr_arg_heq (fun K : C ⥤ FinPtd.{0} => K.map f) hidx)

/-- Two functors to the families of `n` numbers are equal if they agree among all families. -/
theorem functor_ext_fibreIncl {C : Type} [Category.{0} C] {n : ℕ} {F G : C ⥤ Fibre A n}
    (h : F ⋙ fibreIncl n = G ⋙ fibreIncl n) : F = G := by
  have hobj : ∀ c, F.obj c = G.obj c := fun c =>
    fibreIncl_obj_injective n (Functor.congr_obj h c)
  refine CategoryTheory.Functor.ext hobj fun c d f => (fibreIncl n).map_injective ?_
  rw [(fibreIncl n).map_comp, (fibreIncl n).map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- The pushforward along an identity is the identity. -/
theorem pushFunctor_id (n : ℕ) :
    pushFunctor (A := A) (𝟙 (FinPtd.of.{0} n)) = 𝟭 (Fibre A n) := by
  refine functor_ext_fibreIncl ?_
  exact functor_ext_of_pushTransformations (pushTransformation _) (𝟙 (fibreIncl n))
    (fun _ => ⟨fun _ => rfl, rfl⟩) (fun _ => IsPushHom.id _)
    ((Functor.assoc _ _ _).trans ((congrArg (_ ⋙ ·) (fibreIncl_comp_index n)).trans
      (fibreIncl_comp_index n).symm)) fun _ => HEq.rfl

/-- Pushforwards compose strictly. -/
theorem pushFunctor_comp {a b c : ℕ} (α : FinPtd.of.{0} a ⟶ FinPtd.of b)
    (β : FinPtd.of.{0} b ⟶ FinPtd.of c) :
    pushFunctor (A := A) (α ≫ β) = pushFunctor α ⋙ pushFunctor β := by
  refine functor_ext_fibreIncl ?_
  exact functor_ext_of_pushTransformations (pushTransformation _)
    (pushTransformation α ≫ Functor.whiskerLeft (pushFunctor α) (pushTransformation β))
    (fun _ => ⟨fun _ => rfl, rfl⟩)
    (fun _ => IsPushHom.comp ⟨fun _ => rfl, rfl⟩ ⟨fun _ => rfl, rfl⟩)
    (congrArg (_ ⋙ ·) (fibreIncl_comp_index c)) fun _ => HEq.rfl

/-- A map of labels on the fibres commutes with pushforward. -/
theorem mapFibre_comp_pushFunctor (φ : A →+ B) {a b : ℕ} (α : FinPtd.of.{0} a ⟶ FinPtd.of b) :
    pushFunctor α ⋙ mapFibre φ b = mapFibre φ a ⋙ pushFunctor α := by
  refine functor_ext_fibreIncl ?_
  exact functor_ext_of_pushTransformations
    (Functor.whiskerRight (pushTransformation α) (mapLab φ))
    (Functor.whiskerLeft (mapFibre φ a) (pushTransformation α))
    (fun _ => IsPushHom.mapLab ⟨fun _ => rfl, rfl⟩ φ) (fun _ => ⟨fun _ => rfl, rfl⟩)
    ((congrArg ((pushFunctor α ⋙ mapFibre φ b) ⋙ ·) (fibreIncl_comp_index b)).trans
      (congrArg ((mapFibre φ a ⋙ pushFunctor α) ⋙ ·) (fibreIncl_comp_index b)).symm)
    fun _ => HEq.rfl

/-- The nerves of the categories of families of numbers labelled by differences along a
simplex, as a functor of the number of members, by pushforward, and of the simplex, by
restriction. -/
noncomputable def fibreNerve : SimplexCategoryᵒᵖ ⥤ FinPtd.{0} ⥤ SSet.{0} where
  obj l :=
    { obj := fun a => nerve (Fibre (Differences l.unop) a.card)
      map := fun {a b} α => nerveMap (pushFunctor (m := a.card) (k := b.card) α)
      map_id := fun a => (congrArg nerveMap (pushFunctor_id a.card)).trans rfl
      map_comp := fun {a b c} α β =>
        (congrArg nerveMap (pushFunctor_comp (a := a.card) (b := b.card) (c := c.card) α β)).trans
          rfl }
  map φ :=
    { app := fun a => nerveMap (mapFibre (Differences.restrict φ.unop) a.card)
      naturality := fun a b α =>
        congrArg nerveMap (mapFibre_comp_pushFunctor (Differences.restrict φ.unop)
          (a := a.card) (b := b.card) α) }
  map_id _ := rfl
  map_comp _ _ := rfl

end LabFam

end InfinityCat
