/-
A small model of the spectrum of a symmetric multifusion category on which the parity acts freely.
-/
import Canon.HigherFusion.FusionTwo.Classification.Spec
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteEssentiallySmall
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contracts
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-!
# Free models of the spectrum

The parity of super vector spaces acts on the groupoid `Spec E` of super fibre functors of a
symmetric multifusion category `E`, but it is not free: it may be the identity of a fibre functor.
The groupoid is essentially small, and its product with the category of finite non-empty sets with a
free involution and injective maps is a model of it on which the parity acts freely.

## Main definitions

* `FurtherProofs.MultifusionClassification.FreeModel`: free models of the spectrum.
* `FurtherProofs.MultifusionClassification.FreeSet`: the finite non-empty sets with a free
  involution.

## Main results

* `FurtherProofs.MultifusionClassification.essentiallySmall_superFiberFunctor`: the spectrum is
  essentially small.
* `FurtherProofs.MultifusionClassification.exists_freeModel_mono`: **free models exist**, also
  with monic morphisms.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k]

/-- A small category over `Spec E` that is a model of it on which the parity acts freely. -/
structure FreeModel (E : Type (u + 1)) [Category.{u} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [SymmetricCategory E] where
  /-- The objects. -/
  Obj : Type u
  /-- The morphisms. -/
  [category : SmallCategory Obj]
  /-- The parity. -/
  parity : IdInvolution Obj
  /-- The parity is free. -/
  comp_parity_ne {p q : Obj} (f : p ⟶ q) : f ≫ parity.app q ≠ f
  /-- The functor to the spectrum. -/
  fiber : Obj ⥤ SuperFiberFunctor k E
  /-- It is equivariant. -/
  fiber_parity (p : Obj) : fiber.map (parity.app p) =
    SuperFiberFunctor.parityAction.app (fiber.obj p)
  /-- Its fibres are contractible. -/
  contracts (t : SuperFiberFunctor k E) : Contracts (CostructuredArrow fiber t)

instance {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E) : SmallCategory P.Obj :=
  P.category

/-- Functors between essentially small categories. -/
private theorem essentiallySmall_functor (C D : Type*) [Category C] [Category D]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} D] : EssentiallySmall.{u} (C ⥤ D) :=
  (essentiallySmall_congr
    ((equivSmallModel.{u} C).congrLeft.trans (equivSmallModel.{u} D).congrRight)).2 inferInstance

/-- The spectrum of a multifusion category is essentially small. -/
theorem essentiallySmall_superFiberFunctor (E : Type (u + 1)) [Category.{u} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E] :
    EssentiallySmall.{u} (SuperFiberFunctor k E) := by
  have h1 : EssentiallySmall.{u} E := essentiallySmall_of_isFiniteAbelian k E
  have h2 : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have h3 : EssentiallySmall.{u} (SuperVec k).1 := essentiallySmall_of_isFiniteAbelian k _
  have h4 := essentiallySmall_functor.{u} E (SuperVec k).1
  have h5 : EssentiallySmall.{u} (E × E) := (essentiallySmall_congr
    ((equivSmallModel.{u} E).prod (equivSmallModel.{u} E))).2 inferInstance
  have h6 := essentiallySmall_functor.{u} (E × E) (SuperVec k).1
  let K := (equivSmallModel.{u} (E ⥤ (SuperVec k).1)).inverse
  let T := Σ n, ((K.obj n).prod (K.obj n) ⋙ tensor (SuperVec k).1 ⟶ tensor E ⋙ K.obj n) ×
    (𝟙_ (SuperVec k).1 ⟶ (K.obj n).obj (𝟙_ E))
  have h7 : Small.{u} T := inferInstance
  have h8 (F : SuperFiberFunctor k E) : ∃ (τ : T) (α : F.functor ≅ K.obj τ.1),
      Functor.LaxMonoidal.ε F.functor ≫ α.hom.app (𝟙_ E) = τ.2.2 ∧ ∀ X Y,
        Functor.LaxMonoidal.μ F.functor X Y ≫ α.hom.app (X ⊗ Y) =
          (α.hom.app X ⊗ₘ α.hom.app Y) ≫ τ.2.1.app (X, Y) := by
    let α := (equivSmallModel.{u} (E ⥤ (SuperVec k).1)).unitIso.app F.functor
    refine ⟨⟨_, Functor.whiskerRight (NatTrans.prod α.inv α.inv) (tensor _) ≫
      (Functor.Monoidal.μNatIso F.functor).hom ≫ Functor.whiskerLeft (tensor E) α.hom,
      Functor.LaxMonoidal.ε F.functor ≫ α.hom.app (𝟙_ E)⟩, α, rfl, fun X Y => ?_⟩
    simp
  choose Φ hΦ using h8
  have h9 {F G : SuperFiberFunctor k E} (h : Φ F = Φ G) : Nonempty (F ≅ G) := by
    obtain ⟨α, hα, hα'⟩ := hΦ F
    obtain ⟨β, hβ, hβ'⟩ := h ▸ hΦ G
    have h10 : NatTrans.IsMonoidal (α ≪≫ β.symm).hom :=
      { unit := by
          simp [reassoc_of% hα, ← hβ]
        tensor := fun X Y => by
          rw [← cancel_mono (β.hom.app (X ⊗ Y))]
          simp [hα', hβ'] }
    exact ⟨(Groupoid.isoEquivHom F G).symm ⟨α ≪≫ β.symm⟩⟩
  refine (essentiallySmall_iff _).2 ⟨?_, ?_⟩
  · exact small_of_injective (f := fun s => Φ ((fromSkeleton _).obj s)) fun s t h => by
      rw [← toSkeleton_fromSkeleton_obj s, ← toSkeleton_fromSkeleton_obj t]
      exact toSkeleton_eq_toSkeleton_iff.2 (h9 h)
  · exact ⟨fun F G => small_of_injective (f := fun f => f.iso.hom) fun f g h =>
      SuperFiberFunctor.Hom.ext (Iso.ext h)⟩

/-! ### Finite free sets -/

/-- The finite non-empty sets with a free involution. -/
structure FreeSet where
  /-- The number of orbits but one. -/
  last : ℕ

namespace FreeSet

/-- A set with `n + 1` orbits. -/
def Elements : ℕ → Type
  | 0 => Bool
  | n + 1 => Elements n ⊕ Bool

/-- The involution. -/
def turn : (n : ℕ) → Elements n → Elements n
  | 0 => not
  | n + 1 => Sum.map (turn n) not

private theorem turn_turn : (n : ℕ) → (x : Elements n) → turn n (turn n x) = x
  | 0, x => Bool.not_not x
  | n + 1, .inl x => congrArg Sum.inl (turn_turn n x)
  | _ + 1, .inr x => congrArg Sum.inr (Bool.not_not x)

private theorem turn_ne : (n : ℕ) → (x : Elements n) → turn n x ≠ x
  | 0, x => Bool.not_ne_self x
  | n + 1, .inl x => fun h => turn_ne n x (Sum.inl_injective h)
  | _ + 1, .inr x => fun h => Bool.not_ne_self x (Sum.inr_injective h)

private def element : (n : ℕ) → Elements n
  | 0 => true
  | _ + 1 => .inr true

/-- The morphisms are the injective equivariant maps. -/
instance : Category FreeSet where
  Hom S T := {f : Elements S.last → Elements T.last //
    Function.Injective f ∧ ∀ x, f (turn _ x) = turn _ (f x)}
  id S := ⟨id, Function.injective_id, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.1.comp f.2.1, fun x => (congrArg g.1 (f.2.2 x)).trans (g.2.2 _)⟩

/-- The involutions of the sets. -/
def parity : IdInvolution FreeSet where
  app S := ⟨turn S.last, Function.Involutive.injective (turn_turn S.last), fun _ => rfl⟩
  naturality f := Subtype.ext (funext fun x => (f.2.2 x).symm)
  square S := Subtype.ext (funext (turn_turn S.last))

/-- The involution is free. -/
theorem comp_parity_ne {S T : FreeSet} (f : S ⟶ T) : f ≫ parity.app T ≠ f := fun h =>
  turn_ne T.last (f.1 (element S.last)) (congrFun (congrArg Subtype.val h) (element S.last))

/-- All morphisms are monic. -/
theorem mono {S T : FreeSet} (f : S ⟶ T) : Mono f where
  right_cancellation _ _ e := Subtype.ext (funext fun x =>
    f.2.1 (congrFun (congrArg Subtype.val e) x))

/-- One more orbit. -/
def extend : FreeSet ⥤ FreeSet where
  obj S := ⟨S.last + 1⟩
  map f := ⟨Sum.map f.1 id, f.2.1.sumMap Function.injective_id, fun
    | .inl x => congrArg Sum.inl (f.2.2 x)
    | .inr _ => rfl⟩
  map_id _ := Subtype.ext Sum.map_id_id
  map_comp _ _ := Subtype.ext (funext fun
    | .inl _ => rfl
    | .inr _ => rfl)

/-- The old orbits. -/
def old : 𝟭 FreeSet ⟶ extend where
  app S := ⟨Sum.inl, Sum.inl_injective, fun _ => rfl⟩

/-- The new orbit. -/
def new : (Functor.const FreeSet).obj ⟨0⟩ ⟶ extend where
  app S := ⟨Sum.inr, Sum.inr_injective, fun _ => rfl⟩

end FreeSet

/-! ### The model -/

/-- The product of a model of a groupoid with the finite free sets has contractible fibres. -/
theorem contracts_costructuredArrow {S P : Type*} [Groupoid S] [Category P] (G : P ⥤ S)
    [G.IsEquivalence] (t : S) :
    Contracts (CostructuredArrow (CategoryTheory.Prod.fst P FreeSet ⋙ G) t) := by
  let F := CategoryTheory.Prod.fst P FreeSet ⋙ G
  let r : CostructuredArrow F t := .mk (Y := (G.objPreimage t, ⟨0⟩)) (G.objObjPreimageIso t).hom
  let T : CostructuredArrow F t ⥤ CostructuredArrow F t :=
    { obj := fun x => .mk (Y := (x.left.1, FreeSet.extend.obj x.left.2)) x.hom
      map := fun f => CostructuredArrow.homMk (f.left.1, FreeSet.extend.map f.left.2)
        (CostructuredArrow.w f)
      map_id := fun x => CostructuredArrow.hom_ext _ _
        (Prod.ext rfl (FreeSet.extend.map_id x.left.2))
      map_comp := fun f g => CostructuredArrow.hom_ext _ _
        (Prod.ext rfl (FreeSet.extend.map_comp f.left.2 g.left.2)) }
  let α : 𝟭 _ ⟶ T :=
    { app := fun x => CostructuredArrow.homMk (𝟙 x.left.1, FreeSet.old.app x.left.2)
        ((congrArg (· ≫ x.hom) (G.map_id x.left.1)).trans (Category.id_comp x.hom))
      naturality := fun x y f => CostructuredArrow.hom_ext _ _ (Prod.ext
        ((Category.comp_id f.left.1).trans (Category.id_comp f.left.1).symm)
          (FreeSet.old.naturality f.left.2)) }
  let β : (Functor.const _).obj r ⟶ T :=
    { app := fun x => CostructuredArrow.homMk (G.preimage ((G.objObjPreimageIso t).hom ≫
        Groupoid.inv x.hom), FreeSet.new.app x.left.2) (by
          change G.map (G.preimage _) ≫ x.hom = (G.objObjPreimageIso t).hom
          simp)
      naturality := fun x y f => CostructuredArrow.hom_ext _ _ (Prod.ext (G.map_injective (by
        have h : G.map f.left.1 ≫ y.hom = x.hom := CostructuredArrow.w f
        change G.map (𝟙 _ ≫ G.preimage _) = G.map (G.preimage _ ≫ f.left.1)
        rw [Category.id_comp, G.map_comp, G.map_preimage, G.map_preimage, ← h]
        simp)) (FreeSet.new.naturality f.left.2)) }
  exact ⟨r, (Zigzag.of_hom α).trans (Zigzag.of_inv β)⟩

variable (E : Type (u + 1)) [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [IsMultifusion k E]

/-- **There is a free model** with monic morphisms. -/
theorem exists_freeModel_mono : ∃ P : FreeModel k E, ∀ ⦃p q : P.Obj⦄ (f : p ⟶ q), Mono f := by
  have h1 := essentiallySmall_superFiberFunctor k E
  let G := (equivSmallModel.{u} (SuperFiberFunctor k E)).inverse
  have h2 (p) : G.map (G.preimage (SuperFiberFunctor.parityAction.app (G.obj p))) =
    SuperFiberFunctor.parityAction.app (G.obj p) := G.map_preimage _
  let τ : IdInvolution (SmallModel.{u} (SuperFiberFunctor k E)) :=
    { app := fun p => G.preimage (SuperFiberFunctor.parityAction.app (G.obj p))
      naturality := fun {p q} f => G.map_injective (by
        rw [G.map_comp, G.map_comp, h2, h2, SuperFiberFunctor.parityAction.naturality])
      square := fun p => G.map_injective (by
        rw [G.map_comp, h2, SuperFiberFunctor.parityAction.square, G.map_id]) }
  refine ⟨{
    Obj := SmallModel.{u} (SuperFiberFunctor k E) × FreeSet
    parity := ⟨fun p => (τ.app p.1, FreeSet.parity.app p.2), ?_, ?_⟩
    comp_parity_ne := fun f h => FreeSet.comp_parity_ne f.2 (congrArg Prod.snd h)
    fiber := CategoryTheory.Prod.fst _ _ ⋙ G
    fiber_parity := fun p => h2 p.1
    contracts := contracts_costructuredArrow G }, fun p q f => ?_⟩
  · intro p q f
    exact Prod.ext (τ.naturality f.1) (FreeSet.parity.naturality f.2)
  · exact fun p => Prod.ext (τ.square p.1) (FreeSet.parity.square p.2)
  · have h3 : Mono f.1 := G.mono_of_mono_map inferInstance
    have h4 := FreeSet.mono f.2
    exact ⟨fun g h e => Prod.ext ((cancel_mono f.1).1 (congrArg Prod.fst e))
      ((cancel_mono f.2).1 (congrArg Prod.snd e))⟩

end FurtherProofs.MultifusionClassification
