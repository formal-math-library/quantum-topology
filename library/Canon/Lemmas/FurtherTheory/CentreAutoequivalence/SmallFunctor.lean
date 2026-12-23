/-
Functors of finite bimodule categories, read on the copies in one universe.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.SmallCopy
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.TensorCat.BimoduleEquivalent

/-!
# Bimodule functors between copies in one universe

* `FurtherTheory.smallFunctor F`, `FurtherTheory.ofSmallFunctor G`: a functor of finite bimodule
  categories read on their copies, and a functor of the copies read on the bimodule categories.
* `FurtherTheory.isEquivalent_smallBimodCat_iff`: finite bimodule categories are equivalent exactly
  when their copies are.
* `FurtherTheory.smallEnd M`: the monoidal equivalence from the bimodule endofunctors of `M` to
  those of its copy.
-/

noncomputable section

universe w v u

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open TensorCat.FiniteModules (leftLinearOfLineator rightLinearOfLineator)

attribute [local instance] SmallCopy.linear

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- A bimodule functor, read on the copies. -/
def smallFunctor (F : M ⟶ N) : smallBimodCat M ⟶ smallBimodCat N where
  toFunctor := AsSmall.down ⋙ F.toFunctor ⋙ AsSmall.up
  leftLinear := leftLinearOfLineator (C := (smallTensorCat C).carrier) _
    (fun c m => AsSmall.up.mapIso (Functor.LeftLinear.μₗIso F.toFunctor c.1 m.1))
    (fun f m => congrArg ULift.up (μₗ_naturality_left F.toFunctor f.1 m.1))
    (fun c _ _ g => congrArg ULift.up (μₗ_naturality_right F.toFunctor c.1 g.1))
    (fun c c' m => congrArg ULift.up (μₗ_associativity F.toFunctor c.1 c'.1 m.1))
    (fun m => congrArg ULift.up (μₗ_unitality F.toFunctor (C := C.carrier) m.1))
  rightLinear := rightLinearOfLineator (C := (smallTensorCat D).carrier) _
    (fun m d => AsSmall.up.mapIso (Functor.RightLinear.μᵣIso F.toFunctor m.1 d.1))
    (fun m _ _ f => congrArg ULift.up (μᵣ_naturality_right F.toFunctor m.1 f.1))
    (fun g d => congrArg ULift.up (μᵣ_naturality_left F.toFunctor g.1 d.1))
    (fun m d d' => congrArg ULift.up (μᵣ_associativity F.toFunctor m.1 d.1 d'.1))
    (fun m => congrArg ULift.up (μᵣ_unitality F.toFunctor (C := D.carrier) m.1))
  isRightExactLinear :=
    isRightExactLinear_comp AsSmall.down.{v, u, 0} F.isRightExactLinear AsSmall.up.{v, u, 0}
  middle c m d := congrArg ULift.up (F.middle c.1 m.1 d.1)

/-- A bimodule functor of the copies, read on the bimodule categories. -/
def ofSmallFunctor (G : smallBimodCat M ⟶ smallBimodCat N) : M ⟶ N where
  toFunctor := AsSmall.up ⋙
    (show AsSmall.{0} M.carrier ⥤ AsSmall.{0} N.carrier from G.toFunctor) ⋙ AsSmall.down
  leftLinear := leftLinearOfLineator (C := C.carrier) _
    (fun c m => AsSmall.down.mapIso
      (Functor.LeftLinear.μₗIso G.toFunctor ((smallUp C).obj c) ⟨m⟩))
    (fun f m => congrArg ULift.down (μₗ_naturality_left G.toFunctor ((smallUp C).map f) ⟨m⟩))
    (fun c _ _ g => congrArg ULift.down
      (μₗ_naturality_right G.toFunctor ((smallUp C).obj c) (AsSmall.up.map g)))
    (fun c c' m => congrArg ULift.down
      (μₗ_associativity G.toFunctor ((smallUp C).obj c) ((smallUp C).obj c') ⟨m⟩))
    (fun m => congrArg ULift.down
      (μₗ_unitality G.toFunctor (C := (smallTensorCat C).carrier) ⟨m⟩))
  rightLinear := rightLinearOfLineator (C := D.carrier) _
    (fun m d => AsSmall.down.mapIso
      (Functor.RightLinear.μᵣIso G.toFunctor ⟨m⟩ ((smallUp D).obj d)))
    (fun m _ _ f => congrArg ULift.down (μᵣ_naturality_right G.toFunctor ⟨m⟩ ((smallUp D).map f)))
    (fun g d => congrArg ULift.down
      (μᵣ_naturality_left G.toFunctor (AsSmall.up.map g) ((smallUp D).obj d)))
    (fun m d d' => congrArg ULift.down
      (μᵣ_associativity G.toFunctor ⟨m⟩ ((smallUp D).obj d) ((smallUp D).obj d')))
    (fun m => congrArg ULift.down
      (μᵣ_unitality G.toFunctor (C := (smallTensorCat D).carrier) ⟨m⟩))
  isRightExactLinear :=
    have h : IsRightExactLinear k (show AsSmall.{0} M.carrier ⥤ AsSmall.{0} N.carrier from
      G.toFunctor) := G.isRightExactLinear
    isRightExactLinear_comp AsSmall.up h AsSmall.down
  middle c m d := congrArg ULift.down (G.middle ((smallUp C).obj c) ⟨m⟩ ((smallUp D).obj d))

/-- Finite bimodule categories are equivalent exactly when their copies are. -/
theorem isEquivalent_smallBimodCat_iff :
    (smallBimodCat M).IsEquivalent (smallBimodCat N) ↔ M.IsEquivalent N :=
  ⟨fun ⟨G, hG⟩ =>
      have : (show AsSmall.{0} M.carrier ⥤ AsSmall.{0} N.carrier from G.toFunctor).IsEquivalence :=
        hG
      ⟨ofSmallFunctor G, inferInstanceAs (AsSmall.up ⋙ (show AsSmall.{0} M.carrier ⥤
        AsSmall.{0} N.carrier from G.toFunctor) ⋙ AsSmall.down).IsEquivalence⟩,
    fun ⟨F, _⟩ => ⟨smallFunctor F, inferInstanceAs
      (AsSmall.down.{v, u, 0} ⋙ F.toFunctor ⋙ AsSmall.up.{v, u, 0}).IsEquivalence⟩⟩

/-- A transformation of bimodule functors, read on the copies. -/
def smallTransformation {F G : M ⟶ N} (η : F ⟶ G) : smallFunctor F ⟶ smallFunctor G :=
  ⟨{ app := fun m => AsSmall.up.map (η.1.app m.1)
     naturality := fun _ _ f => congrArg ULift.up (η.1.naturality f.1) },
    fun c m => congrArg ULift.up (η.2.1 c.1 m.1), fun m d => congrArg ULift.up (η.2.2 m.1 d.1)⟩

variable (M)

/-- The bimodule endofunctors of a bimodule category, read on its copy. -/
def smallEnd : EndMonoidal M ⥤ EndMonoidal (smallBimodCat M) where
  obj F := smallFunctor F
  map η := smallTransformation η
  map_id _ := BimoduleFunctor.hom_ext (by ext m; rfl)
  map_comp _ _ := BimoduleFunctor.hom_ext (by ext m; rfl)

instance : (smallEnd M).Faithful :=
  ⟨fun h => BimoduleFunctor.hom_ext (by
    ext m
    exact congrArg (fun t => ULift.down (t.1.app ⟨m⟩)) h)⟩

instance : (smallEnd M).Full :=
  ⟨fun θ =>
    ⟨⟨{ app := fun m => ULift.down (θ.1.app ⟨m⟩)
        naturality := fun m m' f =>
          congrArg ULift.down (θ.1.naturality (X := ⟨m⟩) (Y := ⟨m'⟩) ⟨f⟩) },
      fun c m => congrArg ULift.down (θ.2.1 ((smallUp _).obj c) ⟨m⟩),
      fun m d => congrArg ULift.down (θ.2.2 ⟨m⟩ ((smallUp _).obj d))⟩,
      BimoduleFunctor.hom_ext (by ext m; rfl)⟩⟩

instance : (smallEnd M).EssSurj :=
  ⟨fun G => ⟨ofSmallFunctor G, ⟨FinBimodCat.isoMk₂ (fun m => Iso.refl (G.toFunctor.obj m))
    (fun g => (Category.comp_id (G.toFunctor.map g)).trans
      (Category.id_comp (G.toFunctor.map g)).symm)
    (fun c m => by
      change δₗ G.toFunctor c m ≫ c ⊴ₗ 𝟙 (G.toFunctor.obj m) = 𝟙 _ ≫ δₗ G.toFunctor c m
      simp)
    (fun m d => by
      change δᵣ G.toFunctor m d ≫ 𝟙 (G.toFunctor.obj m) ⊵ᵣ d = 𝟙 _ ≫ δᵣ G.toFunctor m d
      simp)⟩⟩⟩

instance : (smallEnd M).IsEquivalence := { }

/-- The comparison of composites on the copy, with identity components. -/
def smallEndTensorIso (F G : EndMonoidal M) :
    (smallEnd M).obj F ⊗ (smallEnd M).obj G ≅ (smallEnd M).obj (F ⊗ G) :=
  FinBimodCat.isoMk₂ (fun m => Iso.refl (((smallEnd M).obj (F ⊗ G)).toFunctor.obj m))
    (fun g => (Category.comp_id _).trans
      (Category.id_comp (((smallEnd M).obj (F ⊗ G)).toFunctor.map g)).symm)
    (fun c m => by
      change δₗ ((smallEnd M).obj (F ⊗ G)).toFunctor c m ≫
          c ⊴ₗ 𝟙 (((smallEnd M).obj (F ⊗ G)).toFunctor.obj m) =
        𝟙 _ ≫ δₗ ((smallEnd M).obj (F ⊗ G)).toFunctor c m
      simp)
    (fun m d => by
      change δᵣ ((smallEnd M).obj (F ⊗ G)).toFunctor m d ≫
          𝟙 (((smallEnd M).obj (F ⊗ G)).toFunctor.obj m) ⊵ᵣ d =
        𝟙 _ ≫ δᵣ ((smallEnd M).obj (F ⊗ G)).toFunctor m d
      simp)

/-- The comparison of identities on the copy, with identity components. -/
def smallEndUnitIso :
    𝟙_ (EndMonoidal (smallBimodCat M)) ≅ (smallEnd M).obj (𝟙_ (EndMonoidal M)) :=
  FinBimodCat.isoMk₂ (fun m => Iso.refl m)
    (fun g => (Category.comp_id g).trans (Category.id_comp g).symm)
    (fun c m => by
      change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ 𝟙 m = 𝟙 _ ≫ 𝟙 (c ⊙ₗ m)
      simp)
    (fun m d => by
      change 𝟙 (m ⊙ᵣ d) ≫ 𝟙 m ⊵ᵣ d = 𝟙 _ ≫ 𝟙 (m ⊙ᵣ d)
      simp)

/-- Reading bimodule endofunctors on the copy is monoidal. -/
instance : (smallEnd M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := smallEndUnitIso M
      μIso := fun F G => smallEndTensorIso M F G
      μIso_hom_natural_left := fun η G => BimoduleFunctor.hom_ext (by
        ext m
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun F η => BimoduleFunctor.hom_ext (by
        ext m
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun F G H => BimoduleFunctor.hom_ext (by
        ext m
        change ((smallEnd M).obj H).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp)
      left_unitality := fun F => BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 _ = ((smallEnd M).obj F).toFunctor.map (𝟙 m) ≫ 𝟙 _ ≫ 𝟙 _
        simp)
      right_unitality := fun F => BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 (((smallEnd M).obj F).toFunctor.obj m) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp) }

end FurtherTheory
