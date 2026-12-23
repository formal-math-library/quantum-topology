import Canon.Lemmas.FurtherTheory.InfinityCat.MateUniversalArrow
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Free functors and left adjoints

A functor `z : K ⟶ X` with an arrow `η : x ⟶ z k` is free on `x` at `k` if `η` is a universal arrow
for evaluation at `k`.  Left adjoints `X ⟶ Y` carry free functors to free functors.  A square of
adjunctions whose second right adjoint is evaluation at `k` has an invertible mate if its functors
are free.

## Main definitions

* `FurtherTheory.valueQCat`: evaluation at an object.
* `FurtherTheory.IsFreeAlong`: free functors.

## Main results

* `FurtherTheory.IsFreeAlong.map`: left adjoints keep free functors.
* `FurtherTheory.IsFreeAlong.of_adjunction`: the unit of an adjunction gives free functors.
* `FurtherTheory.isIso_mate_of_isFreeAlong`: the square of adjunctions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open Truncated.HomotopyCategory (mk homMk)

namespace CategoryTheory.Adjunction

variable {X Y Z W : Type*} [Category* X] [Category* Y] [Category* Z] [Category* W]
  {φ : X ⥤ Y} {ψ : Y ⥤ X} {φ' : Z ⥤ W} {ψ' : W ⥤ Z} {e : Z ⥤ X} {e' : W ⥤ Y}

/-- Left adjoints push universal arrows to universal arrows. -/
theorem isUniversalArrowTo_map (adj : φ ⊣ ψ) (adj' : φ' ⊣ ψ') (s : φ' ⋙ e' ≅ e ⋙ φ)
    (t : ψ' ⋙ e ≅ e' ⋙ ψ)
    (h : ∀ z, e.map (adj'.unit.app z) ≫ t.hom.app (φ'.obj z) ≫ ψ.map (s.hom.app z) =
      adj.unit.app (e.obj z))
    {x : X} {z : Z} {η : x ⟶ e.obj z} (hη : e.IsUniversalArrowTo η) :
    e'.IsUniversalArrowTo (φ.map η ≫ s.inv.app z) := by
  rw [← Functor.IsUniversalArrowTo.comp_iff (adj.isUniversalArrowTo_unit x)]
  have h₁ := (Functor.IsUniversalArrowTo.comp_iff hη _).2 (adj'.isUniversalArrowTo_unit z)
  have h₂ := (Functor.IsUniversalArrowTo.comp_iso_iff t _).2 h₁
  have h₃ : adj.unit.app x ≫ ψ.map (φ.map η ≫ s.inv.app z) =
      (η ≫ e.map (adj'.unit.app z)) ≫ t.hom.app (φ'.obj z) := by
    have hn := adj.unit.naturality η
    dsimp at hn
    rw [Functor.map_comp, ← reassoc_of% hn, ← h z]
    simp [← Functor.map_comp]
  exact h₃ ▸ h₂

end CategoryTheory.Adjunction

namespace FurtherTheory

/-- The value of a transformation of functors of composition. -/
theorem postcompTransformation_comp_evalAt {X Y S K : SSet.{u}} (h : X ⊗ S ⟶ Y) (k : K _⦋0⦌) :
    postcompTransformation K h ≫ SSet.evalAt Y k = SSet.evalAt X k ▷ S ≫ h := by
  rw [postcompTransformation, SSet.curry_comp_evalAt]
  rfl

/-- The value of a component. -/
theorem evalAt_app_component {X Y K : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (k : K _⦋0⦌)
    (v : ((ihom K).obj X) _⦋0⦌) :
    (SSet.evalAt Y k).app _ (SSet.yonedaEquiv
      (lift (SSet.const v) (𝟙 Δ[1]) ≫ postcompTransformation K h)) =
      SSet.yonedaEquiv (lift (SSet.const ((SSet.evalAt X k).app _ v)) (𝟙 Δ[1]) ≫ h) := by
  refine (HoCat.component_comp_map (postcompTransformation K h) (SSet.evalAt Y k) v).symm.trans ?_
  rw [postcompTransformation_comp_evalAt]
  exact HoCat.component_whiskerRight h (SSet.evalAt X k) v

/-- A commutative square of functors gives one of homotopy categories. -/
noncomputable def squareIso {A B C D : SSet.QCat.{u}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
    {g' : C ⟶ D} (h : f ≫ g = f' ≫ g') :
    HoCat.functor f ⋙ HoCat.functor g ≅ HoCat.functor f' ⋙ HoCat.functor g' :=
  NatIso.ofComponents (fun z => eqToIso (congrArg (fun φ => (HoCat.functor φ).obj z) h))
    fun {z z'} m => by
      have e : ∀ {φ φ' : A ⟶ D} (h : φ = φ'), (HoCat.functor φ).map m ≫
          eqToHom (congrArg (fun φ => (HoCat.functor φ).obj z') h) =
          eqToHom (congrArg (fun φ => (HoCat.functor φ).obj z) h) ≫ (HoCat.functor φ').map m := by
        rintro φ _ rfl
        simp
      exact (congrArg (· ≫ _) (TwoCells.functor_comp_map f g m).symm).trans
        ((e h).trans (congrArg (_ ≫ ·) (TwoCells.functor_comp_map f' g' m)))

variable {X Y : SSet.QCat.{u}} {K : SSet.{u}}

/-- The value of functors at an object. -/
noncomputable abbrev valueQCat (X : SSet.QCat.{u}) (k : K _⦋0⦌) : funQCat K X ⟶ X :=
  ObjectProperty.homMk (SSet.evalAt X.obj k)

/-- **Left adjoints carry free functors to free functors.** -/
theorem isUniversalArrowTo_valueQCat {Φ : X ⟶ Y} {Ψ : Y ⟶ X} (adj : InfinityCat.Adjunction Φ Ψ)
    (k : K _⦋0⦌) {x : ((truncation 2).obj X.obj).HomotopyCategory}
    {z : ((truncation 2).obj (funQCat K X).obj).HomotopyCategory}
    {η : x ⟶ (HoCat.functor (valueQCat X k)).obj z}
    (hη : (HoCat.functor (valueQCat X k)).IsUniversalArrowTo η) :
    (HoCat.functor (valueQCat Y k)).IsUniversalArrowTo
      (N := (HoCat.functor (funQCatMap K Φ)).obj z) ((HoCat.functor Φ).map η) := by
  have := CategoryTheory.Adjunction.isUniversalArrowTo_map adj.homotopyCategoryAdjunction
    (adj.funQCat K).homotopyCategoryAdjunction (e := HoCat.functor (valueQCat X k))
    (e' := HoCat.functor (valueQCat Y k)) (squareIso rfl) (squareIso rfl) (fun z => ?_) hη
  · exact (congrArg (fun t => (HoCat.functor (valueQCat Y k)).IsUniversalArrowTo
      (N := (HoCat.functor (funQCatMap K Φ)).obj z) t) (Category.comp_id _)).mp this
  · obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective z
    let u := (HoCat.functor (valueQCat X k)).map
      ((Adjunction.funQCat K adj).homotopyCategoryAdjunction.unit.app
        (Truncated.HomotopyCategory.mk v))
    refine Eq.trans (b := u) ((congrArg (u ≫ ·) ((Category.id_comp _).trans
      ((HoCat.functor Ψ).map_id _))).trans (Category.comp_id _)) ?_
    exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
      (Truncated.Edge.ext (evalAt_app_component adj.unit k v))

/-- Naturally equivalent functors carry the same functors to free functors. -/
theorem isUniversalArrowTo_valueQCat_congr {F G : X ⟶ Y} (h : AreNaturallyEquivalent F.hom G.hom)
    (k : K _⦋0⦌) {x : ((truncation 2).obj X.obj).HomotopyCategory}
    {z : ((truncation 2).obj (funQCat K X).obj).HomotopyCategory}
    (η : x ⟶ (HoCat.functor (valueQCat X k)).obj z) :
    (HoCat.functor (valueQCat Y k)).IsUniversalArrowTo
        (N := (HoCat.functor (funQCatMap K F)).obj z) ((HoCat.functor F).map η) ↔
      (HoCat.functor (valueQCat Y k)).IsUniversalArrowTo
        (N := (HoCat.functor (funQCatMap K G)).obj z) ((HoCat.functor G).map η) := by
  have := Y.property
  have := (funQCat K Y).property
  obtain ⟨h, h₀, h₁, hi⟩ := h
  have hK₀ := ι₀_postcompTransformation K h₀
  have hK₁ := ι₁_postcompTransformation K h₁
  obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective z
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  have hx : IsIso (HoCat.component h h₀ h₁ x) :=
    (MapEdge.isInvertibleTransformation_iff_at h h₀ h₁ x).1 (hi x)
  have hv : IsIso (HoCat.component (f := funQCatMap K F) (g := funQCatMap K G) _ hK₀ hK₁ v) :=
    (MapEdge.isInvertibleTransformation_iff_at _ hK₀ hK₁ v).1
      (isInvertibleTransformation_postcompTransformation K h₀ h₁ hi v)
  refine (Functor.IsUniversalArrowTo.postcomp_iff (G := HoCat.functor (valueQCat Y k))
    (HoCat.component (f := funQCatMap K F) (g := funQCatMap K G) _ hK₀ hK₁ v)
      ((HoCat.functor F).map η)).symm.trans ((iff_of_eq ?_).trans
        (Functor.IsUniversalArrowTo.precomp_iff (HoCat.component h h₀ h₁ x) _))
  refine congrArg (fun t => (HoCat.functor (valueQCat Y k)).IsUniversalArrowTo
    (N := (HoCat.functor (funQCatMap K G)).obj (Truncated.HomotopyCategory.mk v)) t)
    (Eq.trans (congrArg ((HoCat.functor F).map η ≫ ·) ?_)
      ((TwoCells.homotopyNatTrans h h₀ h₁).naturality η))
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext (evalAt_app_component h k v))

variable {Z : SSet.QCat.{u}}

/-- The functor `z : K ⟶ X` is *free along* `e` at `k` if `e` is a universal arrow to its value at
`k`, in the homotopy category. -/
def IsFreeAlong (X : SSet.QCat.{u}) (k : K _⦋0⦌) (z : ((ihom K).obj X.obj) _⦋0⦌)
    (e : X.obj _⦋1⦌) : Prop :=
  ∃ (x : X.obj _⦋0⦌) (η : SSet.Edge x ((SSet.evalAt X.obj k).app _ z)), η.edge = e ∧
    (HoCat.functor (valueQCat X k)).IsUniversalArrowTo
      (N := mk (V := (truncation 2).obj (funQCat K X).obj) z) (homMk η.toTruncated)

namespace IsFreeAlong

variable {k : K _⦋0⦌} {z : ((ihom K).obj X.obj) _⦋0⦌} {e : X.obj _⦋1⦌}

/-- **Left adjoints carry free functors to free functors.** -/
theorem map {Φ : X ⟶ Y} {Ψ : Y ⟶ X} (adj : InfinityCat.Adjunction Φ Ψ) (h : IsFreeAlong X k z e) :
    IsFreeAlong Y k (((ihom K).map Φ.hom).app _ z) (Φ.hom.app _ e) := by
  obtain ⟨x, η, rfl, h⟩ := h
  exact ⟨_, η.map Φ.hom, rfl, isUniversalArrowTo_valueQCat adj k h⟩

/-- Naturally equivalent functors carry the same functors to free functors. -/
theorem map_congr {F G : X ⟶ Y} (hFG : AreNaturallyEquivalent F.hom G.hom)
    (he : X.obj.δ 0 e = (SSet.evalAt X.obj k).app _ z)
    (h : IsFreeAlong Y k (((ihom K).map G.hom).app _ z) (G.hom.app _ e)) :
    IsFreeAlong Y k (((ihom K).map F.hom).app _ z) (F.hom.app _ e) := by
  let η : SSet.Edge (X.obj.δ 1 e) ((SSet.evalAt X.obj k).app _ z) := SSet.Edge.mk e rfl he
  refine ⟨_, η.map F.hom, rfl, (isUniversalArrowTo_valueQCat_congr (z := mk z) hFG k
    (homMk η.toTruncated)).2 ?_⟩
  obtain ⟨y, η', hη, h⟩ := h
  obtain rfl : y = G.hom.app _ (X.obj.δ 1 e) :=
    η'.src_eq.symm.trans ((congrArg _ hη).trans (η.map G.hom).src_eq)
  obtain rfl : η' = η.map G.hom := SSet.Edge.ext hη
  exact h

/-- The unit of an adjunction gives free functors if its source is the infinity-category of
functors. -/
theorem of_adjunction {f : X ⟶ Z} {g : Z ⟶ X} (adj : InfinityCat.Adjunction f g)
    {c : Z.obj ⟶ (ihom K).obj X.obj} (hc : InfinityCat.IsEquivalence c)
    (hcg : c ≫ SSet.evalAt X.obj k = g.hom) (x : X.obj _⦋0⦌) :
    IsFreeAlong X k (c.app _ (f.hom.app _ x))
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ adj.unit)) := by
  have := (funQCat K X).property
  have := Z.property
  let c' : Z ⟶ funQCat K X := ObjectProperty.homMk c
  obtain rfl : g = c' ≫ valueQCat X k := ObjectProperty.hom_ext _ hcg.symm
  have : (HoCat.functor c').IsEquivalence := isEquivalence_hoFunctor_map hc
  let s : HoCat.functor (c' ≫ valueQCat X k) ⋙ 𝟭 _ ≅
      HoCat.functor c' ⋙ HoCat.functor (valueQCat X k) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun m => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact TwoCells.functor_comp_map c' (valueQCat X k) m
  have h := (Functor.IsUniversalArrowTo.map_equivalence_iff s _).2
    (adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit (mk x))
  refine ⟨x, TwoCells.componentEdge adj.unit adj.ι₀_unit adj.ι₁_unit x, rfl, ?_⟩
  exact (congrArg (fun t => (HoCat.functor (valueQCat X k)).IsUniversalArrowTo
    (N := (HoCat.functor c').obj (mk (f.hom.app _ x))) t) (Category.comp_id _)).mp h

end IsFreeAlong

section

attribute [local instance] TwoCells.homCategoryQCat

variable {X₀ : SSet.QCat.{u}} {i : X₀ ⟶ X} {ε : X ⟶ X₀} {P₀ : X₀ ⟶ Y} {P : X ⟶ funQCat K Y}
  {k : K _⦋0⦌} {L : Y ⟶ funQCat K Y}

/-- The mate of a square of adjunctions is invertible at the objects with free functors. -/
theorem isIso_mate_app_of_isFreeAlong (adjX : InfinityCat.Adjunction i ε)
    (adj : InfinityCat.Adjunction L (valueQCat Y k)) (hP : ε ≫ P₀ = P ≫ valueQCat Y k)
    (v : X₀.obj _⦋0⦌) (h : IsFreeAlong Y k (P.hom.app _ (i.hom.app _ v))
      (P₀.hom.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ adjX.unit)))) :
    IsIso ((TwoCells.toHo.map ((Bicategory.mateEquiv adjX.twoCellAdjunction
      adj.twoCellAdjunction).symm (eqToHom hP))).app (mk v)) := by
  refine (isIso_mateEquiv_symm_app_iff adjX adj (eqToHom hP) v).2 ?_
  obtain ⟨y, η, he, hη⟩ := h
  let a := (TwoCells.componentEdge adjX.unit adjX.ι₀_unit adjX.ι₁_unit v).map P₀.hom
  obtain rfl : y = P₀.hom.app _ v := η.src_eq.symm.trans ((congrArg _ he).trans a.src_eq)
  have key : ∀ {z : Y.obj _⦋0⦌} (b : SSet.Edge (P₀.hom.app _ v) z) (_ : b.edge = a.edge)
      (hz : P₀.hom.app _ (ε.hom.app _ (i.hom.app _ v)) = z),
      homMk b.toTruncated = homMk a.toTruncated ≫ eqToHom (congrArg mk hz) := by
    rintro _ b hb rfl
    obtain rfl := SSet.Edge.ext hb
    exact (Category.comp_id _).symm
  have e := key η he (congrArg (fun φ : X ⟶ Y => φ.hom.app _ (i.hom.app _ v)) hP)
  exact (congrArg (fun t => (HoCat.functor (valueQCat Y k)).IsUniversalArrowTo
    (N := (HoCat.functor P).obj (mk (i.hom.app _ v))) t) (e.trans (congrArg
      (homMk a.toTruncated ≫ ·)
        (TwoCells.toHo_eqToHom_app hP (mk (i.hom.app _ v))).symm))).mp hη

/-- **A square of adjunctions with free functors.**  The mate is invertible if every object has an
arrow to one with free functors that `P₀` and `P` invert. -/
theorem isIso_mate_of_isFreeAlong (adjX : InfinityCat.Adjunction i ε)
    (adj : InfinityCat.Adjunction L (valueQCat Y k)) (hP : ε ≫ P₀ = P ≫ valueQCat Y k)
    (h : ∀ v, ∃ (v₀ : X₀.obj _⦋0⦌) (a : SSet.Edge v v₀), IsInvertibleEdge (a.map P₀.hom) ∧
      IsInvertibleEdge (a.map (i ≫ P).hom) ∧ IsFreeAlong Y k (P.hom.app _ (i.hom.app _ v₀))
        (P₀.hom.app _ (SSet.yonedaEquiv (lift (SSet.const v₀) (𝟙 Δ[1]) ≫ adjX.unit)))) :
    IsIso ((Bicategory.mateEquiv adjX.twoCellAdjunction adj.twoCellAdjunction).symm
      (eqToHom hP)) := by
  refine (TwoCells.isIso_iff_forall_app _).2 fun (v : X₀.obj _⦋0⦌) => ?_
  obtain ⟨v₀, a, h₀, h₁, h₂⟩ := h v
  have e₂ := isIso_mate_app_of_isFreeAlong adjX adj hP v₀ h₂
  have hn := (TwoCells.toHo.map ((Bicategory.mateEquiv adjX.twoCellAdjunction
    adj.twoCellAdjunction).symm (eqToHom hP))).naturality (homMk a.toTruncated)
  have := (funQCat K Y).property
  have := Y.property
  have e₀ : IsIso ((TwoCells.toHo.obj (P₀ ≫ L)).map (homMk a.toTruncated)) :=
    (isInvertibleEdge_iff_isIso_class (a.map (P₀ ≫ L).hom)).1 (h₀.map L.hom)
  have e₁ : IsIso ((TwoCells.toHo.obj (i ≫ P)).map (homMk a.toTruncated)) :=
    (isInvertibleEdge_iff_isIso_class _).1 h₁
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ e₁ (hn ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ e₀ e₂)

end

end FurtherTheory
