/-
The Deligne–Kelly tensor product is determined by its universal property for groupoids of
functors.
-/
import Canon.CategoryTheory.Linear.LinearTensor
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.PrTensor.DeligneKelly
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# The universal property of the Deligne–Kelly product for groupoids of functors

`PrTensor.IsDeligneKellyProduct` asks a functor of two variables `T : M × N → P` to be universal for
the categories of functors with all natural transformations as morphisms. Definition 2.8 of
Brochier, Jordan and Snyder asks for less: there `T` is a linear functor out of the linear tensor
product `M ⊗ N`, and only the groupoids of functors, with the natural isomorphisms as morphisms,
have to be equivalent. This file proves that the two agree.

* `FurtherNotions.DeligneKelly.isDeligneKellyProduct_iff_core`: the equivalences of categories may be
  replaced by equivalences of groupoids. A natural transformation of functors with values in `L` is
  a functor with values in the arrows of `L`, which form a locally presentable category, so that the
  universal property for groupoids with target the arrows of `L` gives back the transformations.
* `FurtherNotions.DeligneKelly.isEquivalence_restrictLinearTensor`: the linear functors `M ⊗ N ⥤ L` that
  are cocontinuous in each variable are the functors `M × N → L` that are cocontinuous and linear in
  each variable.
* `FurtherNotions.DeligneKelly.IsGroupoidUniversal`: the universal property of Definition 2.8.
* `FurtherNotions.DeligneKelly.isDeligneKellyProduct_iff_exists_isGroupoidUniversal`: a functor of two
  variables is a Deligne–Kelly product exactly when it is the restriction to pure tensors of a
  linear functor on `M ⊗ N` with the universal property of Definition 2.8.
-/

namespace FurtherNotions.DeligneKelly

open CategoryTheory CategoryTheory.Limits PrTensor

universe u v v' w w'

section Core

variable {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D] {F : C ⥤ D}

/-- A functor that is an equivalence on the groupoids of isomorphisms is an equivalence as soon as
every morphism between its values is isomorphic to a value and two parallel morphisms with equal
values are isomorphic by isomorphisms that it sends to identities. -/
theorem isEquivalence_of_core (hF : F.core.IsEquivalence)
    (hfull : ∀ {X Y : C} (α : F.obj X ⟶ F.obj Y), ∃ (X' Y' : C) (κ : X' ⟶ Y')
      (e₀ : F.obj X' ≅ F.obj X) (e₁ : F.obj Y' ≅ F.obj Y), e₀.hom ≫ α = F.map κ ≫ e₁.hom)
    (hfaithful : ∀ {X Y : C} (β β' : X ⟶ Y), F.map β = F.map β' → ∃ (a : X ≅ X) (b : Y ≅ Y),
      F.mapIso a = Iso.refl _ ∧ F.mapIso b = Iso.refl _ ∧ β ≫ b.hom = a.hom ≫ β') :
    F.IsEquivalence := by
  have hiso {X Y : C} (e : F.obj X ≅ F.obj Y) : ∃ a : X ≅ Y, F.mapIso a = e := by
    obtain ⟨a, ha⟩ := F.core.map_surjective (show F.core.obj ⟨X⟩ ⟶ F.core.obj ⟨Y⟩ from ⟨e⟩)
    exact ⟨a.iso, Iso.ext congr($(ha).iso.hom)⟩
  have hrefl {X : C} (a : X ≅ X) (h : F.mapIso a = Iso.refl _) : a = Iso.refl _ := by
    have h' : F.core.map (⟨a⟩ : (⟨X⟩ : Core C) ⟶ ⟨X⟩) = F.core.map (𝟙 (⟨X⟩ : Core C)) :=
      Core.hom_ext congr($(h.trans (F.mapIso_refl X).symm).hom)
    exact congrArg CoreHom.iso (F.core.map_injective h')
  refine ⟨⟨fun {X Y β β'} h => ?_⟩, ⟨fun {X Y} α => ?_⟩, ⟨fun Y => ?_⟩⟩
  · obtain ⟨a, b, ha, hb, h⟩ := hfaithful β β' h
    simpa [hrefl a ha, hrefl b hb] using h
  · obtain ⟨X', Y', κ, e₀, e₁, h⟩ := hfull α
    obtain ⟨a, rfl⟩ := hiso e₀
    obtain ⟨b, rfl⟩ := hiso e₁
    exact ⟨a.inv ≫ κ ≫ b.hom, by
      rw [F.map_comp, F.map_comp]
      exact (F.mapIso a).inv_comp_eq.2 h.symm⟩
  · exact ⟨(F.core.objPreimage ⟨Y⟩).of, ⟨(F.core.objObjPreimageIso ⟨Y⟩).hom.iso⟩⟩

end Core

section Presentable

/-- The arrows of a locally presentable category form a locally presentable category. -/
theorem isLocallyPresentable_composableArrows (L : Type (u + 1)) [Category.{u} L]
    [IsLocallyPresentable.{u} L] : IsLocallyPresentable.{u} (ComposableArrows L 1) := by
  have : HasPullbacks L := hasLimitsOfShape_iff_isLeftAdjoint_const.2
    (Functor.isLeftAdjoint_of_isLocallyPresentable _)
  exact ((opOpEquivalence (ULiftHom.{u} (ULift.{u} (Fin 2)))).trans
    (ULiftHomULiftCategory.equiv.{u, u} (Fin 2)).symm).congrLeft (E := L) |>.isLocallyPresentable

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A functor to the category of arrows is cocontinuous linear if its two ends are. -/
theorem isCocontinuousLinear_of_evaluation {K : C ⥤ ComposableArrows L 1}
    (h : ∀ i, IsCocontinuousLinear k (K ⋙ (evaluation (Fin 2) L).obj i)) :
    IsCocontinuousLinear k K := by
  refine ⟨⟨fun {X Y f g} => NatTrans.ext (funext fun i => (h i).1.map_add)⟩,
    ⟨fun {X Y} f r => NatTrans.ext (funext fun i => (h i).2.1.map_smul f r)⟩, ⟨fun {J} _ => ?_⟩⟩
  refine preservesColimitsOfShape_of_evaluation K J fun i => ?_
  have := (h i).2.2
  infer_instance

/-- Each end of arrows is a cocontinuous linear functor. -/
theorem isCocontinuousLinear_evaluation [HasColimitsOfSize.{u, u} L] (i : Fin 2) :
    IsCocontinuousLinear k ((evaluation (Fin 2) L).obj i) :=
  ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩

end Presentable

section Transformations

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {T : M ⥤ N ⥤ P}

/-- A transformation between cocontinuous linear functors is a cocontinuous linear functor to
arrows. -/
theorem isCocontinuousLinear_flip_mk₁ [HasColimitsOfSize.{u, u} L] {G H : P ⥤ L} (β : G ⟶ H)
    (hG : IsCocontinuousLinear k G) (hH : IsCocontinuousLinear k H) :
    IsCocontinuousLinear k (ComposableArrows.mk₁ β).flip :=
  isCocontinuousLinear_of_evaluation fun i => by
    fin_cases i
    · exact hG
    · exact hH

/-- A transformation between functors that are cocontinuous and linear in each variable is a
functor to arrows that is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_flip_mk₁ [HasColimitsOfSize.{u, u} L] {F F' : M ⥤ N ⥤ L}
    (α : F ⟶ F') (hF : IsCocontinuousBilinear k F) (hF' : IsCocontinuousBilinear k F') :
    IsCocontinuousBilinear k ((ComposableArrows.mk₁ α).flip ⋙ flipFunctor _ _ _) :=
  ⟨fun m => isCocontinuousLinear_of_evaluation fun i => by
    fin_cases i
    · exact hF.1 m
    · exact hF'.1 m, fun n => isCocontinuousLinear_of_evaluation fun i => by
    fin_cases i
    · exact hF.2 n
    · exact hF'.2 n⟩

/-- If composition with `T` is an equivalence of groupoids for every target, then it is an
equivalence of categories for every target: a transformation of functors to `L` is a functor to the
arrows of `L`. -/
theorem isEquivalence_postcompBilinear_of_core (hT : IsCocontinuousBilinear k T)
    (h : ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
      [IsLocallyPresentable.{u} L], (postcompBilinear k L T hT).core.IsEquivalence)
    (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] : (postcompBilinear k L T hT).IsEquivalence := by
  have := isLocallyPresentable_composableArrows L
  have : HasColimitsOfSize.{u, u} L := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} L
    infer_instance
  have h' := h (ComposableArrows L 1)
  let Φ := postcompBilinear k (ComposableArrows L 1) T hT
  let ev (i : Fin 2) : (M ⥤ N ⥤ ComposableArrows L 1) ⥤ (M ⥤ N ⥤ L) :=
    (Functor.whiskeringRight M _ _).obj
      ((Functor.whiskeringRight N _ _).obj ((evaluation (Fin 2) L).obj i))
  let step : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)
  refine isEquivalence_of_core (h L) (fun {G H} α => ?_) (fun {G H} β β' hβ => ?_)
  · let A : (cocontinuousBilinear k M N (ComposableArrows L 1)).FullSubcategory :=
      ⟨(ComposableArrows.mk₁ α.hom).flip ⋙ flipFunctor _ _ _,
        isCocontinuousBilinear_flip_mk₁ α.hom ((postcompBilinear k L T hT).obj G).property
          ((postcompBilinear k L T hT).obj H).property⟩
    let K := (Φ.core.objPreimage ⟨A⟩).of
    let e : Φ.obj K ≅ A := (Φ.core.objObjPreimageIso ⟨A⟩).hom.iso
    let X (i : Fin 2) : (cocontinuousLinear k P L).FullSubcategory :=
      ⟨K.obj ⋙ (evaluation _ L).obj i, by
        obtain ⟨h₁, h₂, h₃⟩ := K.property
        obtain ⟨h₁', h₂', h₃'⟩ := isCocontinuousLinear_evaluation (k := k) (L := L) i
        exact ⟨inferInstance, inferInstance, inferInstance⟩⟩
    refine ⟨X 0, X 1, ObjectProperty.homMk (Functor.whiskerLeft K.obj ((evaluation _ L).map step)),
      ObjectProperty.isoMk _ ((ev 0).mapIso ((ObjectProperty.ι _).mapIso e)),
      ObjectProperty.isoMk _ ((ev 1).mapIso ((ObjectProperty.ι _).mapIso e)), ?_⟩
    ext m n
    exact ((e.hom.hom.app m).app n).naturality step |>.symm
  · let K : (cocontinuousLinear k P (ComposableArrows L 1)).FullSubcategory :=
      ⟨(ComposableArrows.mk₁ β.hom).flip, isCocontinuousLinear_flip_mk₁ β.hom G.property H.property⟩
    let K' : (cocontinuousLinear k P (ComposableArrows L 1)).FullSubcategory :=
      ⟨(ComposableArrows.mk₁ β'.hom).flip,
        isCocontinuousLinear_flip_mk₁ β'.hom G.property H.property⟩
    have hmn (m : M) (n : N) : β.hom.app ((T.obj m).obj n) = β'.hom.app ((T.obj m).obj n) :=
      congr((($hβ).hom.app m).app n)
    have hid {x y : L} (f : x ⟶ y) : f ≫ 𝟙 y = 𝟙 x ≫ f :=
      (Category.comp_id f).trans (Category.id_comp f).symm
    let e : Φ.obj K ≅ Φ.obj K' := ObjectProperty.isoMk _ (NatIso.ofComponents (fun m =>
      NatIso.ofComponents (fun n => ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _)
        ((Category.comp_id _).trans ((hmn m n).trans (Category.id_comp _).symm)))
        fun f => ComposableArrows.hom_ext₁ (hid _) (hid _))
        fun f => NatTrans.ext (funext fun n => ComposableArrows.hom_ext₁ (hid _) (hid _)))
    obtain ⟨a, ha⟩ := Φ.core.map_surjective (show Φ.core.obj ⟨K⟩ ⟶ Φ.core.obj ⟨K'⟩ from ⟨e⟩)
    let a' (i : Fin 2) :=
      ((Functor.whiskeringRight P _ _).obj ((evaluation (Fin 2) L).obj i)).mapIso
        ((ObjectProperty.ι _).mapIso a.iso)
    have ha' (m : M) (n : N) : a.iso.hom.hom.app ((T.obj m).obj n) = (e.hom.hom.app m).app n :=
      congr(($(ha).iso.hom.hom.app m).app n)
    refine ⟨ObjectProperty.isoMk _ (a' 0), ObjectProperty.isoMk _ (a' 1), ?_, ?_, ?_⟩
    · ext m n
      exact congr($(ha' m n).app 0)
    · ext m n
      exact congr($(ha' m n).app 1)
    · ext p
      exact (a.iso.hom.hom.app p).naturality step

/-- **The Deligne–Kelly product is determined by groupoids of functors**: in the universal property
of `T : M × N → P`, the equivalence of the category of cocontinuous linear functors `P ⥤ L` with
the category of functors `M × N → L` that are cocontinuous and linear in each variable may be
replaced by the equivalence of the groupoids that have the same objects and the natural
isomorphisms as morphisms. -/
theorem isDeligneKellyProduct_iff_core (T : M ⥤ N ⥤ P) :
    IsDeligneKellyProduct k T ↔ IsLocallyPresentable.{u} P ∧ ∃ hT : IsCocontinuousBilinear k T,
      ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
        [IsLocallyPresentable.{u} L], (postcompBilinear k L T hT).core.IsEquivalence :=
  ⟨fun h => ⟨h.isLocallyPresentable, h.isCocontinuousBilinear, fun L _ _ _ _ =>
    have := h.isEquivalence L
    (postcompBilinear k L T h.isCocontinuousBilinear).asEquivalence.core.isEquivalence_functor⟩,
  fun ⟨hP, hT, h⟩ => ⟨hP, hT, fun L _ _ _ _ => isEquivalence_postcompBilinear_of_core hT h L⟩⟩

end Transformations

section LinearTensor

open scoped TensorProduct

variable (k : Type u) [Field k]
  (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M]
  (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N]
  (P : Type (u + 1)) [Category.{u} P] [Preadditive P] [Linear k P]
  (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]

/-- The functor of two variables `(m, n) ↦ (m, n)` from two linear categories to their linear
tensor product, `f ⊗ g` on morphisms. -/
def linearTensorPair : M ⥤ N ⥤ LinearTensor k M N where
  obj m :=
    { obj := fun n => ⟨m, n⟩
      map := fun g => 𝟙 m ⊗ₜ[k] g
      map_id := fun _ => rfl
      map_comp := fun {n n' n''} g g' => by
        change _ = LinearTensor.compₗ ⟨m, n⟩ ⟨m, n'⟩ ⟨m, n''⟩ _ _
        simp [LinearTensor.compₗ] }
  map {m m'} f :=
    { app := fun n => f ⊗ₜ[k] 𝟙 n
      naturality := fun {n n'} g => by
        change LinearTensor.compₗ ⟨m, n⟩ ⟨m, n'⟩ ⟨m', n'⟩ _ _ =
          LinearTensor.compₗ ⟨m, n⟩ ⟨m', n⟩ ⟨m', n'⟩ _ _
        simp [LinearTensor.compₗ] }
  map_id _ := rfl
  map_comp {m m' m''} f f' := by
    ext n
    change _ = LinearTensor.compₗ ⟨m, n⟩ ⟨m', n⟩ ⟨m'', n⟩ _ _
    simp [LinearTensor.compₗ]

/-- The `k`-linear functors `M ⊗ N ⥤ L` that preserve small colimits in each variable, the other
variable being fixed. -/
def cocontinuousLinearTensor : ObjectProperty (LinearTensor k M N ⥤ L) := fun S =>
  (S.Additive ∧ S.Linear k) ∧
    (∀ m : M, PreservesColimitsOfSize.{u, u} ((linearTensorPair k M N).obj m ⋙ S)) ∧
      ∀ n : N, PreservesColimitsOfSize.{u, u} ((linearTensorPair k M N).flip.obj n ⋙ S)

variable {k M N P L}

/-- The restriction to pure tensors of a linear functor `M ⊗ N ⥤ L` that is cocontinuous in each
variable is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_restrict {S : LinearTensor k M N ⥤ L}
    (hS : cocontinuousLinearTensor k M N L S) :
    IsCocontinuousBilinear k
      (linearTensorPair k M N ⋙ (Functor.whiskeringRight N _ L).obj S) := by
  obtain ⟨⟨_, _⟩, h₁, h₂⟩ := hS
  refine ⟨fun m => ⟨⟨fun {n n' g g'} => ?_⟩, ⟨fun {n n'} g r => ?_⟩, h₁ m⟩,
    fun n => ⟨⟨fun {m m' f f'} => ?_⟩, ⟨fun {m m'} f r => ?_⟩, h₂ n⟩⟩
  · exact (congrArg S.map (TensorProduct.tmul_add (𝟙 m) g g')).trans S.map_add
  · exact (congrArg S.map (TensorProduct.tmul_smul r (𝟙 m) g)).trans (S.map_smul r _)
  · exact (congrArg S.map (TensorProduct.add_tmul f f' (𝟙 n))).trans S.map_add
  · exact (congrArg S.map (TensorProduct.smul_tmul' r f (𝟙 n)).symm).trans (S.map_smul r _)

variable (k M N L) in
/-- Restriction to pure tensors, from the linear functors `M ⊗ N ⥤ L` that are cocontinuous in each
variable to the functors `M × N → L` that are cocontinuous and linear in each variable. -/
def restrictLinearTensor :
    (cocontinuousLinearTensor k M N L).FullSubcategory ⥤
      (cocontinuousBilinear k M N L).FullSubcategory :=
  (cocontinuousBilinear k M N L).lift
    ((cocontinuousLinearTensor k M N L).ι ⋙ Functor.whiskeringRight N _ L ⋙
      (Functor.whiskeringLeft M _ _).obj (linearTensorPair k M N))
    fun S => isCocontinuousBilinear_restrict S.property

/-- The linear map on the morphisms of `M ⊗ N` given by a bilinear functor `F`: it sends `f ⊗ g` to
`F (f, g)`. -/
noncomputable def extendHom {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F)
    (p q : LinearTensor k M N) :
    (p ⟶ q) →ₗ[k] ((F.obj p.fst).obj p.snd ⟶ (F.obj q.fst).obj q.snd) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun f g => (F.map f).app p.snd ≫ (F.obj q.fst).map g)
    (fun f f' g => by
      have := (hF.2 p.snd).1
      exact (congrArg (· ≫ _) (F.flip.obj p.snd).map_add).trans (Preadditive.add_comp _ _ _ _ _ _))
    (fun r f g => by
      have := (hF.2 p.snd).2.1
      exact (congrArg (· ≫ _) ((F.flip.obj p.snd).map_smul r f)).trans
        (Linear.smul_comp _ _ _ _ _ _))
    (fun f g g' => by
      have := (hF.1 q.fst).1
      rw [Functor.map_add, Preadditive.comp_add])
    (fun r f g => by
      have := (hF.1 q.fst).2.1
      rw [Functor.map_smul, Linear.comp_smul]))

/-- The linear map given by `F` sends `f ⊗ g` to `F (f, g)`. -/
theorem extendHom_tmul {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F)
    {p q : LinearTensor k M N} (f : p.fst ⟶ q.fst) (g : p.snd ⟶ q.snd) :
    extendHom hF p q (f ⊗ₜ[k] g) = (F.map f).app p.snd ≫ (F.obj q.fst).map g :=
  rfl

/-- The extension to `M ⊗ N` of a functor that is linear in each variable. -/
noncomputable def extendLinearTensor {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) :
    LinearTensor k M N ⥤ L where
  obj p := (F.obj p.fst).obj p.snd
  map {p q} t := extendHom hF p q t
  map_id p := by
    change (F.map (𝟙 p.fst)).app p.snd ≫ (F.obj p.fst).map (𝟙 p.snd) = 𝟙 _
    simp
  map_comp {p q r} s t := by
    change extendHom hF p r (LinearTensor.compₗ p q r s t) = _
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp [hs, hs']
    | tmul f g =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp [ht, ht']
      | tmul f' g' =>
        have : LinearTensor.compₗ p q r (f ⊗ₜ g) (f' ⊗ₜ g') = (f ≫ f') ⊗ₜ[k] (g ≫ g') := by
          simp [LinearTensor.compₗ]
        rw [this, extendHom_tmul, extendHom_tmul, extendHom_tmul]
        simp

/-- The extension restricts to the given functor on pure tensors. -/
noncomputable def extendLinearTensorIso {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) :
    linearTensorPair k M N ⋙ (Functor.whiskeringRight N _ L).obj (extendLinearTensor hF) ≅ F :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => Iso.refl _) fun {n n'} g => by
    change extendHom hF ⟨m, n⟩ ⟨m, n'⟩ (𝟙 m ⊗ₜ g) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [extendHom_tmul]
    simp) fun {m m'} f => by
    ext n
    change extendHom hF ⟨m, n⟩ ⟨m', n⟩ (f ⊗ₜ 𝟙 n) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [extendHom_tmul]
    simp

/-- The extension of a functor that is cocontinuous and linear in each variable is linear, and
cocontinuous in each variable. -/
theorem cocontinuousLinearTensor_extend {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) :
    cocontinuousLinearTensor k M N L (extendLinearTensor hF) := by
  refine ⟨⟨⟨fun {p q s t} => (extendHom hF p q).map_add s t⟩,
    ⟨fun {p q} s r => (extendHom hF p q).map_smul r s⟩⟩, fun m => ?_, fun n => ?_⟩
  · have := (hF.1 m).2.2
    exact preservesColimits_of_natIso ((extendLinearTensorIso hF).app m).symm
  · have : PreservesColimitsOfSize.{u, u} (((flipFunctor M N L).obj F).obj n) := (hF.2 n).2.2
    exact preservesColimits_of_natIso
      (((flipFunctor M N L).mapIso (extendLinearTensorIso hF)).app n).symm

omit [Linear k L] in
/-- A family of morphisms between the values of two linear functors on `M ⊗ N` is natural as soon as
it is natural in each variable. -/
theorem naturality_of_pure {S S' : LinearTensor k M N ⥤ L} [S.Additive] [S'.Additive]
    (a : ∀ p, S.obj p ⟶ S'.obj p)
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N), S.map (((linearTensorPair k M N).map f).app n) ≫
      a ⟨m', n⟩ = a ⟨m, n⟩ ≫ S'.map (((linearTensorPair k M N).map f).app n))
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), S.map (((linearTensorPair k M N).obj m).map g) ≫
      a ⟨m, n'⟩ = a ⟨m, n⟩ ≫ S'.map (((linearTensorPair k M N).obj m).map g))
    {p q : LinearTensor k M N} (t : p ⟶ q) : S.map t ≫ a q = a p ≫ S'.map t := by
  have h (f : p.fst ⟶ q.fst) (g : p.snd ⟶ q.snd) (t : p ⟶ q) (ht : t = f ⊗ₜ[k] g) :
      S.map t ≫ a q = a p ≫ S'.map t := by
    let r : LinearTensor k M N := ⟨q.fst, p.snd⟩
    let s : p ⟶ r := f ⊗ₜ 𝟙 p.snd
    let s' : r ⟶ q := 𝟙 q.fst ⊗ₜ g
    have hs : t = s ≫ s' := by
      rw [ht]
      change _ = LinearTensor.compₗ p r q (f ⊗ₜ 𝟙 p.snd) (𝟙 q.fst ⊗ₜ g)
      simp [LinearTensor.compₗ, r]
    have h₁' : S.map s ≫ a r = a p ≫ S'.map s := h₁ f p.snd
    have h₂' : S.map s' ≫ a q = a r ≫ S'.map s' := h₂ q.fst g
    rw [hs, S.map_comp, S'.map_comp, Category.assoc, h₂', reassoc_of% h₁']
  have hadd (s t : p ⟶ q) (hs : S.map s ≫ a q = a p ≫ S'.map s)
      (ht : S.map t ≫ a q = a p ≫ S'.map t) : S.map (s + t) ≫ a q = a p ≫ S'.map (s + t) := by
    rw [S.map_add, S'.map_add, Preadditive.add_comp, Preadditive.comp_add, hs, ht]
  exact TensorProduct.induction_on t (h 0 0 _ (TensorProduct.zero_tmul _ _).symm)
    (fun f g => h f g _ rfl) hadd

/-- **The universal property of the linear tensor product**: restriction to pure tensors is an
equivalence from the linear functors `M ⊗ N ⥤ L` that are cocontinuous in each variable to the
functors `M × N → L` that are cocontinuous and linear in each variable. -/
theorem isEquivalence_restrictLinearTensor : (restrictLinearTensor k M N L).IsEquivalence := by
  refine ⟨⟨fun {S S' α β} h => ?_⟩, ⟨fun {S S'} α => ?_⟩, ⟨fun F => ?_⟩⟩
  · ext ⟨m, n⟩
    exact congr(($(h).hom.app m).app n)
  · have := S.property.1.1
    have := S'.property.1.1
    exact ⟨ObjectProperty.homMk
      { app := fun p => (α.hom.app p.fst).app p.snd
        naturality := fun p q t => naturality_of_pure (S := S.obj) (S' := S'.obj)
          (fun p => (α.hom.app p.fst).app p.snd)
          (fun f n => congr($(α.hom.naturality f).app n))
          (fun m {_ _} g => (α.hom.app m).naturality g) t }, rfl⟩
  · exact ⟨⟨extendLinearTensor F.property, cocontinuousLinearTensor_extend F.property⟩,
      ⟨ObjectProperty.isoMk _ (extendLinearTensorIso F.property)⟩⟩

/-- Composition with a linear functor `S : M ⊗ N ⥤ P` that is cocontinuous in each variable, from
the cocontinuous linear functors `P ⥤ L` to the linear functors `M ⊗ N ⥤ L` that are cocontinuous in
each variable. -/
def precompLinearTensor (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    (S : LinearTensor k M N ⥤ P) (hS : cocontinuousLinearTensor k M N P S) :
    (cocontinuousLinear k P L).FullSubcategory ⥤
      (cocontinuousLinearTensor k M N L).FullSubcategory :=
  (cocontinuousLinearTensor k M N L).lift
    ((cocontinuousLinear k P L).ι ⋙ (Functor.whiskeringLeft _ _ L).obj S) fun G => by
      obtain ⟨⟨_, _⟩, h₁, h₂⟩ := hS
      obtain ⟨h₃, h₄, h₅⟩ := G.property
      refine ⟨⟨inferInstanceAs (S ⋙ G.obj).Additive, inferInstanceAs ((S ⋙ G.obj).Linear k)⟩,
        fun m => ?_, fun n => ?_⟩
      · have := h₁ m
        exact inferInstanceAs
          (PreservesColimitsOfSize.{u, u} (((linearTensorPair k M N).obj m ⋙ S) ⋙ G.obj))
      · have := h₂ n
        exact inferInstanceAs
          (PreservesColimitsOfSize.{u, u} (((linearTensorPair k M N).flip.obj n ⋙ S) ⋙ G.obj))

/-- The universal property of Definition 2.8 of Brochier, Jordan and Snyder, for a functor `S` from
the linear tensor product `M ⊗ N` to a category `P`: the category `P` is locally presentable, `S`
is linear, and cocontinuous in each variable, and for every locally presentable linear category `L`
composition with `S` is an equivalence of groupoids, from the cocontinuous linear functors `P ⥤ L`
to the linear functors `M ⊗ N ⥤ L` that are cocontinuous in each variable, both with the natural
isomorphisms as morphisms. -/
structure IsGroupoidUniversal (S : LinearTensor k M N ⥤ P) : Prop where
  /-- The target is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{u} P
  /-- The functor is linear, and cocontinuous in each variable. -/
  cocontinuous : cocontinuousLinearTensor k M N P S
  /-- Composition with the functor is an equivalence of groupoids. -/
  isEquivalence (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] : (precompLinearTensor L S cocontinuous).core.IsEquivalence

/-- **The two universal properties of the Deligne–Kelly product agree**: a functor of two variables
`T : M × N → P` is universal for the categories of functors and all natural transformations exactly
when it is, on pure tensors, a linear functor `M ⊗ N ⥤ P` that is universal for the groupoids of
functors and natural isomorphisms. -/
theorem isDeligneKellyProduct_iff_exists_isGroupoidUniversal (T : M ⥤ N ⥤ P) :
    IsDeligneKellyProduct k T ↔ ∃ S : LinearTensor k M N ⥤ P, IsGroupoidUniversal S ∧
      Nonempty (linearTensorPair k M N ⋙ (Functor.whiskeringRight N _ P).obj S ≅ T) := by
  refine ⟨fun h => ?_, fun ⟨S, hS, ⟨e⟩⟩ => ?_⟩
  · let S := extendLinearTensor h.isCocontinuousBilinear
    let e := extendLinearTensorIso h.isCocontinuousBilinear
    have hS := cocontinuousLinearTensor_extend h.isCocontinuousBilinear
    refine ⟨S, ⟨h.isLocallyPresentable, hS, fun L _ _ _ _ => ?_⟩, ⟨e⟩⟩
    have := (h.of_iso e.symm).isEquivalence L
    have := isEquivalence_restrictLinearTensor (k := k) (M := M) (N := N) (L := L)
    have : (precompLinearTensor L S hS ⋙ restrictLinearTensor k M N L).IsEquivalence :=
      (h.of_iso e.symm).isEquivalence L
    have := Functor.isEquivalence_of_comp_right (precompLinearTensor L S hS)
      (restrictLinearTensor k M N L)
    exact (precompLinearTensor L S hS).asEquivalence.core.isEquivalence_functor
  · refine IsDeligneKellyProduct.of_iso e ((isDeligneKellyProduct_iff_core _).2
      ⟨hS.isLocallyPresentable, isCocontinuousBilinear_restrict hS.cocontinuous,
        fun L _ _ _ _ => ?_⟩)
    have := hS.isEquivalence L
    have := isEquivalence_restrictLinearTensor (k := k) (M := M) (N := N) (L := L)
    have : (restrictLinearTensor k M N L).core.IsEquivalence :=
      (restrictLinearTensor k M N L).asEquivalence.core.isEquivalence_functor
    exact inferInstanceAs ((precompLinearTensor L S hS.cocontinuous).core ⋙
      (restrictLinearTensor k M N L).core).IsEquivalence

end LinearTensor

end FurtherNotions.DeligneKelly
