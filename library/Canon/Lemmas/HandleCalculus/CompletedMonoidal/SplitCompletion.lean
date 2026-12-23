/-
An idempotent completion of a linear category into which it embeds without renaming its objects.
-/
import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.DeligneProduct.SumDense
import Canon.Lemmas.TensorCat.RetractExtension
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.FunctorCategories

/-!
# The idempotent completion with the objects of the category among its own

`HandleCalculus.CompletedTensor.SplitCompletion A` is equivalent to the idempotent completion of
`A`; its objects are those of `A` together with those of `Karoubi A`.  An additive functor `F` to a
category with split idempotents extends to `SplitCompletion.lift F`, whose value at an object of
`A` is the value of `F` itself, so that `SplitCompletion.embedding A ⋙ SplitCompletion.lift F = F`.

* `SplitCompletion.isLinearDense_embedding`: the objects of `A` are dense for linear functors.
* `SplitCompletion.isBilinearCurried_of_embedding`: bilinearity can be tested on them.
-/

universe w v v' u u₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents TensorCat

namespace HandleCalculus.CompletedTensor

/-- An object of `A` or of `Karoubi A`, as an object of `Karoubi A`. -/
def karoubiObj (A : Type u) [Category.{v} A] : A ⊕ Karoubi A → Karoubi A :=
  Sum.elim (toKaroubi A).obj id

/-- The objects of `A` and of `Karoubi A`, with the morphisms of `Karoubi A`. -/
abbrev SplitCompletion (A : Type u) [Category.{v} A] :=
  InducedCategory (Karoubi A) (karoubiObj A)

namespace SplitCompletion

variable {A : Type u} [Category.{v} A]

/-- The object of `Karoubi A` under an object. -/
abbrev toKar (X : SplitCompletion A) : Karoubi A :=
  karoubiObj A X

variable (A)

/-- An object of `A` as an object of the completion. -/
def embedding : A ⥤ SplitCompletion A where
  obj := Sum.inl
  map f := InducedCategory.homMk ((toKaroubi A).map f)
  map_id X := InducedCategory.hom_ext ((toKaroubi A).map_id X)
  map_comp f g := InducedCategory.hom_ext ((toKaroubi A).map_comp f g)

instance embedding_full : (embedding A).Full where
  map_surjective f := ⟨f.hom.f, InducedCategory.hom_ext (Karoubi.hom_ext _ _ rfl)⟩

instance embedding_faithful : (embedding A).Faithful where
  map_injective h := congrArg (fun t => t.hom.f) h

instance essSurj_inducedFunctor :
    (inducedFunctor (karoubiObj A)).EssSurj where
  mem_essImage P := ⟨Sum.inr P, ⟨Iso.refl _⟩⟩

instance isEquivalence_inducedFunctor :
    (inducedFunctor (karoubiObj A)).IsEquivalence where

instance isIdempotentComplete : IsIdempotentComplete (SplitCompletion A) :=
  (isIdempotentComplete_iff_of_equivalence
    (inducedFunctor (karoubiObj A)).asEquivalence).2 inferInstance

variable {A} in
/-- Every object is a direct summand of one of `A`. -/
theorem exists_retract (Z : SplitCompletion A) :
    ∃ (i : Z ⟶ (embedding A).obj (toKar Z).X) (r : (embedding A).obj (toKar Z).X ⟶ Z),
      i ≫ r = 𝟙 Z :=
  ⟨InducedCategory.homMk (Karoubi.decompId_i _), InducedCategory.homMk (Karoubi.decompId_p _),
    InducedCategory.hom_ext (Karoubi.decompId _).symm⟩

variable [Preadditive A]

instance embedding_additive : (embedding A).Additive where
  map_add := InducedCategory.hom_ext (Karoubi.hom_ext _ _ rfl)

instance hasFiniteBiproducts [HasFiniteBiproducts A] :
    HasFiniteBiproducts (SplitCompletion A) :=
  TensorCat.hasFiniteBiproducts_of_equivalence
    (inducedFunctor (karoubiObj A)).asEquivalence.symm

instance isCauchyComplete [HasFiniteBiproducts A] : IsCauchyComplete (SplitCompletion A) where

variable {A} {k : Type w} [CommRing k] [Linear k A]

instance linear : Linear k (SplitCompletion A) :=
  letI := Karoubi.linear k (C := A)
  Linear.inducedCategory _

instance embedding_linear : (embedding A).Linear k where
  map_smul _ _ := InducedCategory.hom_ext (Karoubi.hom_ext _ _ rfl)

section Lift

variable {E : Type u₂} [Category.{v'} E] [IsIdempotentComplete E] (F : A ⥤ E)

/-- The values of the extension: at an object of `A` the value of the functor, at an object of
`Karoubi A` a chosen image of its idempotent. -/
noncomputable def liftObj : SplitCompletion A → E
  | Sum.inl a => F.obj a
  | Sum.inr P => splitObj F P

/-- The inclusion of the value of the extension into the value of the functor. -/
noncomputable def liftInto : ∀ X : SplitCompletion A, liftObj F X ⟶ F.obj (toKar X).X
  | Sum.inl a => 𝟙 (F.obj a)
  | Sum.inr P => splitInto F P

/-- The projection of the value of the functor onto the value of the extension. -/
noncomputable def liftOnto : ∀ X : SplitCompletion A, F.obj (toKar X).X ⟶ liftObj F X
  | Sum.inl a => 𝟙 (F.obj a)
  | Sum.inr P => splitOnto F P

omit [Preadditive A] in
@[reassoc]
theorem liftInto_liftOnto : ∀ X, liftInto F X ≫ liftOnto F X = 𝟙 (liftObj F X)
  | Sum.inl _ => Category.id_comp _
  | Sum.inr P => splitInto_splitOnto F P

omit [Preadditive A] in
@[reassoc]
theorem liftOnto_liftInto : ∀ X, liftOnto F X ≫ liftInto F X = F.map (toKar X).p
  | Sum.inl a => (Category.id_comp _).trans (F.map_id a).symm
  | Sum.inr P => splitOnto_splitInto F P

/-- The extension of a functor to the completion, equal to the functor on the objects of `A`. -/
noncomputable def lift : SplitCompletion A ⥤ E where
  obj := liftObj F
  map {X Y} f := liftInto F X ≫ F.map f.hom.f ≫ liftOnto F Y
  map_id X := by
    rw [InducedCategory.id_hom, Karoubi.id_f, ← liftOnto_liftInto F X, Category.assoc,
      liftInto_liftOnto, Category.comp_id, liftInto_liftOnto]
  map_comp {X Y Z} f g := by
    simp only [Category.assoc, liftOnto_liftInto_assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, InducedCategory.comp_hom, Karoubi.comp_f,
      Karoubi.comp_p]

omit [Preadditive A] in
/-- The extension restricts to the functor itself. -/
theorem embedding_comp_lift : embedding A ⋙ lift F = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (Category.id_comp _).trans (Category.comp_id _)

variable [Preadditive E] [F.Additive]

instance lift_additive : (lift F).Additive where
  map_add {X Y f g} := by
    change liftInto F X ≫ F.map (f.hom.f + g.hom.f) ≫ liftOnto F Y = _
    rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl

instance lift_linear [Linear k E] [F.Linear k] : (lift F).Linear k where
  map_smul {X Y} f r := by
    change liftInto F X ≫ F.map (r • f.hom.f) ≫ liftOnto F Y = _
    rw [F.map_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

end Lift

end SplitCompletion

namespace SplitCompletion

/-- The objects of `A` are dense for linear functors. -/
theorem isLinearDense_embedding (k : Type w) [Field k] (A : Type max u v) [Category.{v} A]
    [Preadditive A] [Linear k A] : IsLinearDense k (embedding A) := by
  intro B _ _ _ F G _ _ _ _
  refine bijective_whiskerLeft_of_retract (embedding A) F G (fun Z => ?_) fun τ a b φ => ?_
  · obtain ⟨i, r, h⟩ := exists_retract Z
    exact ⟨1, fun _ => (toKar Z).X, fun _ => i, fun _ => r, by simpa using h⟩
  · obtain ⟨f, rfl⟩ := (embedding A).map_surjective φ
    exact τ.naturality f

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₂} [Category.{v'} E] [Preadditive E] [Linear k E]

/-- A linear functor on the completion with values in functors is bilinear as soon as its values
at the objects of `A` are linear functors. -/
theorem isBilinearCurried_of_embedding (G : SplitCompletion A ⥤ D ⥤ E) [G.Additive] [G.Linear k]
    (h : IsBilinearCurried k (embedding A ⋙ G)) : IsBilinearCurried k G := by
  have hret : ∀ (Z : SplitCompletion A) {y y' : D}, ∃ (p : Z ⟶ (embedding A).obj (toKar Z).X)
      (s : (embedding A).obj (toKar Z).X ⟶ Z), ∀ g : y ⟶ y', (G.obj Z).map g =
        (G.map p).app y ≫ ((embedding A ⋙ G).obj (toKar Z).X).map g ≫ (G.map s).app y' := by
    intro Z y y'
    obtain ⟨p, s, hps⟩ := exists_retract Z
    refine ⟨p, s, fun g => ?_⟩
    have hid : (G.map p).app y' ≫ (G.map s).app y' = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← G.map_comp, hps, G.map_id]
      rfl
    rw [← Category.comp_id ((G.obj Z).map g), ← hid]
    exact NatTrans.naturality_assoc _ _ _
  refine ⟨fun f f' y => by rw [G.map_add]; rfl, fun a f y => by rw [G.map_smul]; rfl,
    fun Z y y' g g' => ?_, fun Z y y' a g => ?_⟩
  · obtain ⟨p, s, e⟩ := hret Z (y := y) (y' := y')
    rw [e, e, e, IsBilinearCurried.add_right (k := k) (B := embedding A ⋙ G),
      Preadditive.add_comp, Preadditive.comp_add]
  · obtain ⟨p, s, e⟩ := hret Z (y := y) (y' := y')
    rw [e, e, IsBilinearCurried.smul_right (k := k) (B := embedding A ⋙ G), Linear.smul_comp,
      Linear.comp_smul]

end SplitCompletion

end HandleCalculus.CompletedTensor
