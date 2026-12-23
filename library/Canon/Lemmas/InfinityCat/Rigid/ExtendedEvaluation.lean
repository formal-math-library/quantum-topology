import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.Lemmas.CategoryTheory.Monoidal.LinearExtensionSquare
import Canon.Lemmas.InfinityCat.Operators.DiagramRestriction
import Canon.Lemmas.InfinityCat.Operators.RestrictionComparisons
import Canon.Lemmas.InfinityCat.TensorAdjunction

/-!
# An evaluation extended to a tensor square

Let `m` be a cocontinuous symmetric monoidal functor from `B` to `A`, let `B` receive an exterior
product `P` from two copies of `A` that is a tensor product, and let `v : a' ⊗ G ⟶ 𝟙` be an
evaluation, `a'` being the image of `a ⊠ 1`.  The functor `(x, y) ↦ x ⊗ G y` extends to a functor
`H` on `B`, the evaluation to a transformation `L : a' ⊗ H ⟶ m`, and `H` commutes with tensoring
by `a ⊠ 1` compatibly with `L`, as both sides agree on exterior products.

See more: Gaitsgory–Rozenblyum, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.Operators.exists_linear_lifts_exterior`: the extension.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

/-- Bijectivity of a functor on morphisms only depends on the objects up to isomorphism. -/
theorem bijective_map_of_iso {W D : Type*} [Category W] [Category D] (F : W ⥤ D) {x x' y y' : W}
    (i : x ≅ x') (j : y ≅ y') (h : Function.Bijective fun f : x' ⟶ y' => F.map f) :
    Function.Bijective fun f : x ⟶ y => F.map f := by
  refine ⟨fun f g e => ?_, fun f => ?_⟩
  · have e' : F.map f = F.map g := e
    have := h.1 (a₁ := i.inv ≫ f ≫ j.hom) (a₂ := i.inv ≫ g ≫ j.hom)
      (by simp only [Functor.map_comp, e'])
    simpa using this
  · obtain ⟨g, hg : F.map g = _⟩ := h.2 (F.map i.inv ≫ f ≫ F.map j.hom)
    exact ⟨i.hom ≫ g ≫ j.inv, by simp [hg]⟩

variable {A B : SymmetricMonoidalInfinityCategory.{u}}

/-- The components of an isomorphism of functors are identifications. -/
private def IsIdentification {W D : Type*} [Category W] [Category D] {F G : W ⥤ D} (i : F ≅ G) :
    Prop :=
  ∀ x, ∃ e, i.hom.app x = eqToHom e

/-- The components of the isomorphism of a commutative square are identifications. -/
private theorem isIdentification_squareIso {E E' E'' E₁ : Type*} [Category E] [Category E']
    [Category E''] [Category E₁] {P : E ⥤ FinPtd.{u}} {P' : E' ⥤ FinPtd.{u}}
    {P'' : E'' ⥤ FinPtd.{u}} {P₁ : E₁ ⥤ FinPtd.{u}} (hP : IsOperatorCategory P)
    (hP' : IsOperatorCategory P') (hP'' : IsOperatorCategory P'') (hP₁ : IsOperatorCategory P₁)
    {R : OperatorMap P P'} {R' : OperatorMap P' P''} {S : OperatorMap P P₁}
    {S' : OperatorMap P₁ P''} (h : R.comp R' = S.comp S') :
    IsIdentification (squareIso (hP := hP) (hP' := hP') (hP'' := hP'') (hP₁ := hP₁) h) :=
  squareIso_app h

/-- Postcomposition commutes with restriction, up to identifications. -/
private theorem isIdentification_postPreIso {f : B.total ⟶ A.total}
    (hf : IsSymmetricMonoidalFunctor B A f) {K L : SSet.{u}} (a : L ⟶ K) :
    IsIdentification (postPreIso hf a) :=
  isIdentification_squareIso _ _ _ _ (pointwisePre_comp_post hf a).symm

/-- The exterior product of two maps as a tuple. -/
theorem tensorHom_eq_lift {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) = lift (fst X Y ≫ f) (snd X Y ≫ g) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- Tensoring a diagram with a constant composes it with tensoring by the object. -/
theorem nonempty_const_tensor_iso {T : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet A}
    (hT : A.IsTensorProduct T) {K : SSet.{u}} (x : (underlying A.proj : SSet.{u}) _⦋0⦌)
    (q : K ⟶ underlyingSSet A) {X Y : DiagramColours A K}
    (hX : X = diagramColour (SSet.const x)) (hY : Y = diagramColour q) :
    Nonempty (X ⊗ Y ≅ diagramColour (q ≫ lift (SSet.const x) (𝟙 _) ≫ T)) := by
  subst hX hY
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso hT (SSet.const x) q
  exact ⟨i ≪≫ eqToIso (congrArg diagramColour
    (by rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]))⟩

/-- Restriction carries the object of a map to that of an equal composite. -/
theorem preFunctor_obj_of_eq {K L : SSet.{u}} (r : L ⟶ K) {p : K ⟶ underlyingSSet A}
    {q : L ⟶ underlyingSSet A} (e : r ≫ p = q) :
    (preFunctor r).obj (diagramColour p) = diagramColour q :=
  (colour_pre r p).trans (congrArg diagramColour e)

/-- Postcomposition carries the object of a map to that of an equal composite. -/
theorem postFunctor_obj_of_eq {f : B.total ⟶ A.total} (hf : IsSymmetricMonoidalFunctor B A f)
    {K : SSet.{u}} {p : K ⟶ underlyingSSet B} {q : K ⟶ underlyingSSet A}
    (e : p ≫ (underlyingFunctor hf).hom = q) :
    (postFunctor hf K).obj (diagramColour p) = diagramColour q :=
  (colour_post hf p).trans (congrArg diagramColour e)

/-- Translating by `a` and then applying a symmetric monoidal functor is tensoring the functor
with the image of `a`. -/
theorem nonempty_translate_iso {T : underlyingSSet B ⊗ underlyingSSet B ⟶ underlyingSSet B}
    (hT : B.IsTensorProduct T) {f : B.total ⟶ A.total} (hf : IsSymmetricMonoidalFunctor B A f)
    (x : (underlying B.proj : SSet.{u}) _⦋0⦌) :
    Nonempty (diagramColour ((lift (SSet.const x) (𝟙 _) ≫ T) ≫ (underlyingFunctor hf).hom) ≅
      diagramColour (SSet.const ((underlyingFunctor hf).hom.app _ x)) ⊗
        diagramColour (underlyingFunctor hf).hom) := by
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso hT (SSet.const x) (𝟙 (underlyingSSet B))
  exact ⟨eqToIso (postFunctor_obj_of_eq hf rfl).symm ≪≫
    (postFunctor hf (underlyingSSet B)).mapIso i.symm ≪≫
      (Functor.Monoidal.μIso (postFunctor hf (underlyingSSet B)) _ _).symm ≪≫
        (eqToIso (postFunctor_obj_of_eq hf (SSet.const_comp x _)) ⊗ᵢ
          eqToIso (postFunctor_obj_of_eq hf (Category.id_comp _)))⟩

/-- The translation of a first factor, restricted to a product. -/
theorem nonempty_restrict_translate_iso {T : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet A}
    (hT : A.IsTensorProduct T) {f : A.total ⟶ B.total} (hf : IsSymmetricMonoidalFunctor A B f)
    (a : (underlying A.proj : SSet.{u}) _⦋0⦌) {L : SSet.{u}} (r : L ⟶ underlyingSSet A)
    (s : L ⟶ L) (hs : s ≫ r = r ≫ lift (SSet.const a) (𝟙 _) ≫ T) :
    Nonempty ((preFunctor s).obj (diagramColour (r ≫ (underlyingFunctor hf).hom)) ≅
      diagramColour (SSet.const ((underlyingFunctor hf).hom.app _ a)) ⊗
        diagramColour (r ≫ (underlyingFunctor hf).hom)) := by
  obtain ⟨i⟩ := nonempty_translate_iso hT hf a
  let F := (underlyingFunctor hf).hom
  let e₁ : (preFunctor s).obj (diagramColour (r ≫ F)) ≅
      (preFunctor r).obj (diagramColour ((lift (SSet.const a) (𝟙 _) ≫ T) ≫ F)) :=
    eqToIso ((preFunctor_obj_of_eq s
      (by rw [reassoc_of% hs, Category.assoc])).trans (preFunctor_obj_of_eq r rfl).symm)
  let e₂ : (preFunctor r).obj (diagramColour (SSet.const (F.app _ a))) ≅
      diagramColour (SSet.const (F.app _ a)) :=
    eqToIso (preFunctor_obj_of_eq r (SSet.comp_const _ _))
  let e₃ : (preFunctor r).obj (diagramColour F) ≅ diagramColour (r ≫ F) :=
    eqToIso (preFunctor_obj_of_eq r rfl)
  exact ⟨e₁ ≪≫ (preFunctor r).mapIso i ≪≫
    (Functor.Monoidal.μIso (preFunctor r) _ _).symm ≪≫ (e₂ ⊗ᵢ e₃)⟩

/-- The functor `(x, y) ↦ x ⊗ G y` extends along an exterior product. -/
theorem exists_exterior_extension (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    {TA : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet A} (hTA : A.IsTensorProduct TA)
    {P : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet B}
    (hP : IsStableTensorProduct.{w} P) (G : underlyingSSet A ⟶ underlyingSSet A)
    (hG : SSet.PreservesSmallColimits.{w} G) :
    ∃ φ : underlyingQCat B ⟶ underlyingQCat A, SSet.PreservesSmallColimits.{w} φ.hom ∧
      Nonempty ((preFunctor P).obj (diagramColour φ.hom) ≅
        diagramColour (fst (underlyingSSet A) (underlyingSSet A)) ⊗
          (preFunctor (snd (underlyingSSet A) (underlyingSSet A))).obj (diagramColour G)) := by
  obtain ⟨⟨⟨qA, hAp⟩, hTAc⟩, hAs⟩ := hA
  have hTAc := hTAc TA hTA
  let U := underlyingSSet A
  obtain ⟨φ, hφ, eφ⟩ := IsStableTensorProduct.exists_extension (T := underlyingQCat B)
    (E := underlyingQCat A) hP hAp hAs (H := lift (fst U U) (snd U U ≫ G) ≫ TA) (by
      refine ⟨fun y => ?_, fun x => ?_⟩
      · have e : lift (𝟙 U) (SSet.const y) ≫ lift (fst U U) (snd U U ≫ G) ≫ TA =
            lift (𝟙 U) (SSet.const (G.app _ y)) ≫ TA := by
          rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, SSet.const_comp]
        rw [e]
        exact hTAc.1 _
      · have e : lift (SSet.const x) (𝟙 U) ≫ lift (fst U U) (snd U U ≫ G) ≫ TA =
            G ≫ lift (SSet.const x) (𝟙 U) ≫ TA := by
          rw [← Category.assoc, ← Category.assoc G, comp_lift, comp_lift, lift_fst, lift_snd_assoc,
            comp_const, Category.id_comp, Category.comp_id]
        rw [e]
        exact PresentableObj.preservesSmallColimits_comp hG (hTAc.2 x))
  obtain ⟨tH⟩ := nonempty_diagramColour_tensor_iso hTA (fst U U) (snd U U ≫ G)
  obtain ⟨eH⟩ := nonempty_diagramColour_iso_iff.2 eφ
  exact ⟨φ, hφ, ⟨eqToIso (preFunctor_obj_of_eq P rfl) ≪≫ eH ≪≫ tH.symm ≪≫
    (Iso.refl _ ⊗ᵢ eqToIso (preFunctor_obj_of_eq (snd U U) rfl).symm)⟩⟩

/-- Restriction along an exterior product is bijective where the extensions need it. -/
theorem bijective_exterior_restriction (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    {TA : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet A} (hTA : A.IsTensorProduct TA)
    {P : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet B}
    (hP : IsStableTensorProduct.{w} P) {φ : underlyingQCat B ⟶ underlyingQCat A}
    (hφ : SSet.PreservesSmallColimits.{w} φ.hom) {Fm : underlyingSSet B ⟶ underlyingSSet A}
    (hFm : SSet.PreservesSmallColimits.{w} Fm) {t : underlyingSSet B ⟶ underlyingSSet B}
    (ht : SSet.PreservesSmallColimits.{w} t) (a' : (underlying A.proj : SSet.{u}) _⦋0⦌)
    {aW M : DiagramColours A (underlyingSSet B)} (haW : aW = diagramColour (SSet.const a'))
    (hM : M = diagramColour Fm) :
    (Function.Surjective fun n : aW ⊗ diagramColour φ.hom ⟶ M => (preFunctor P).map n) ∧
      (Function.Surjective fun n : (preFunctor t).obj (diagramColour φ.hom) ⟶
          aW ⊗ diagramColour φ.hom => (preFunctor P).map n) ∧
      Function.Injective fun n : aW ⊗ (preFunctor t).obj (diagramColour φ.hom) ⟶ aW ⊗ M =>
        (preFunctor P).map n := by
  obtain ⟨⟨⟨qA, hAp⟩, hTAc⟩, hAs⟩ := hA
  let La : underlyingSSet A ⟶ underlyingSSet A := lift (SSet.const a') (𝟙 _) ≫ TA
  have hLa : SSet.PreservesSmallColimits.{w} La := (hTAc TA hTA).2 a'
  let β : TwoCells.timesQCat (underlyingQCat A) (underlyingQCat A) ⟶ underlyingQCat B :=
    ObjectProperty.homMk P
  have hb : ∀ {f g : underlyingQCat B ⟶ underlyingQCat A},
      SSet.PreservesSmallColimits.{w} f.hom → SSet.PreservesSmallColimits.{w} g.hom →
      Function.Bijective fun n : diagramColour (C := A) f.hom ⟶ diagramColour g.hom =>
        (preFunctor P).map n :=
    fun hf hg => bijective_preFunctor_map β
      (IsStableTensorProduct.bijective_whiskerLeft (P := β) hP hAp hAs hf hg)
  obtain ⟨iH⟩ := nonempty_const_tensor_iso hTA a' φ.hom haW rfl
  obtain ⟨iT⟩ := nonempty_const_tensor_iso hTA a' (t ≫ φ.hom) haW (preFunctor_obj_of_eq t rfl)
  obtain ⟨iM⟩ := nonempty_const_tensor_iso hTA a' Fm haW hM
  have hHL : SSet.PreservesSmallColimits.{w} (φ.hom ≫ La) :=
    PresentableObj.preservesSmallColimits_comp hφ hLa
  have hTH : SSet.PreservesSmallColimits.{w} (t ≫ φ.hom) :=
    PresentableObj.preservesSmallColimits_comp ht hφ
  exact ⟨(bijective_map_of_iso _ iH (eqToIso hM)
      (hb (f := ObjectProperty.homMk (φ.hom ≫ La)) (g := ObjectProperty.homMk Fm) hHL hFm)).2,
    (bijective_map_of_iso _ (eqToIso (preFunctor_obj_of_eq t rfl)) iH
      (hb (f := ObjectProperty.homMk (t ≫ φ.hom)) (g := ObjectProperty.homMk (φ.hom ≫ La))
        hTH hHL)).2,
    (bijective_map_of_iso _ iT iM
      (hb (f := ObjectProperty.homMk ((t ≫ φ.hom) ≫ La))
        (g := ObjectProperty.homMk (Fm ≫ La))
        (PresentableObj.preservesSmallColimits_comp hTH hLa)
        (PresentableObj.preservesSmallColimits_comp hFm hLa))).1⟩

/-- **The extension of an evaluation and its linearity.**  The two lifts come with what
evaluation needs to know of the comparisons: which of them are identifications. -/
theorem exists_linear_lifts_exterior (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    {TA : underlyingSSet A ⊗ underlyingSSet A ⟶ underlyingSSet A} (hTA : A.IsTensorProduct TA)
    {TB : underlyingSSet B ⊗ underlyingSSet B ⟶ underlyingSSet B} (hTB : B.IsTensorProduct TB)
    (hTBc : PreservesColimitsInEachVariable.{w} TB)
    {i₀ : A.total ⟶ B.total} (hi₀ : IsSymmetricMonoidalFunctor A B i₀)
    (F₁ : underlyingSSet A ⟶ underlyingSSet B) {m : B.total ⟶ A.total}
    (hm : IsSymmetricMonoidalFunctor B A m)
    (hmc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hm).hom)
    (e₀ : AreNaturallyEquivalent ((underlyingFunctor hi₀).hom ≫ (underlyingFunctor hm).hom)
      (𝟙 _))
    (e₁ : AreNaturallyEquivalent (F₁ ≫ (underlyingFunctor hm).hom) (𝟙 _))
    (hP : IsStableTensorProduct.{w} (((underlyingFunctor hi₀).hom ⊗ₘ F₁) ≫ TB))
    (a : (underlying A.proj : SSet.{u}) _⦋0⦌) (G : underlyingSSet A ⟶ underlyingSSet A)
    (hG : SSet.PreservesSmallColimits.{w} G)
    (v : diagramColour (SSet.const ((underlyingFunctor hm).hom.app _
        ((underlyingFunctor hi₀).hom.app _ a))) ⊗ diagramColour G ⟶ diagramColour (𝟙 _)) :
    let U := underlyingSSet A
    let V := underlyingSSet B
    let P := ((underlyingFunctor hi₀).hom ⊗ₘ F₁) ≫ TB
    let x₀ := (underlyingFunctor hi₀).hom.app _ a
    let t := lift (SSet.const x₀) (𝟙 V) ≫ TB
    let aW := (postFunctor hm V).obj (diagramColour (SSet.const x₀))
    let M := (postFunctor hm V).obj (diagramColour (𝟙 V))
    let ak := (postFunctor hm (U ⊗ U)).obj (diagramColour (SSet.const x₀))
    let N := (postFunctor hm (U ⊗ U)).obj (diagramColour (fst U U ≫ (underlyingFunctor hi₀).hom))
    let M₁ := (postFunctor hm (U ⊗ U)).obj (diagramColour (snd U U ≫ F₁))
    let Gk := (preFunctor (C := A) (snd U U)).obj (diagramColour G)
    ∃ (H : DiagramColours A V) (ψ₀ : diagramColour t ≅
        diagramColour (SSet.const x₀) ⊗ diagramColour (𝟙 V))
      (ct : (preFunctor t).obj aW ≅ aW)
      (τ : (preFunctor t).obj M ⟶ (postFunctor hm V).obj (diagramColour t))
      (c : (preFunctor P).obj aW ≅ ak) (φH : (preFunctor P).obj H ≅ N ⊗ Gk)
      (φM : (preFunctor P).obj M ≅ N ⊗ M₁) (ev : ak ⊗ Gk ⟶ M₁) (L : aW ⊗ H ⟶ M)
      (l : (preFunctor t).obj H ⟶ aW ⊗ H),
      (∃ e, ct.hom = eqToHom e) ∧ (∃ e, τ = eqToHom e) ∧ (∃ e, c.hom = eqToHom e) ∧
      (∃ (qx : ak ≅ (preFunctor (C := A) (snd U U)).obj
          (diagramColour (SSet.const ((underlyingFunctor hm).hom.app _ x₀))))
        (η : diagramColour (𝟙 U) ≅ diagramColour (F₁ ≫ (underlyingFunctor hm).hom))
        (qz : (preFunctor (C := A) (snd U U)).obj
          (diagramColour (F₁ ≫ (underlyingFunctor hm).hom)) ≅ M₁),
        ev = (qx.hom ⊗ₘ 𝟙 Gk) ≫ μ (preFunctor (snd U U)) _ _ ≫
          (preFunctor (snd U U)).map (v ≫ η.hom) ≫ qz.hom) ∧
      μ (preFunctor P) aW H ≫ (preFunctor P).map L ≫ φM.hom = (c.hom ⊗ₘ φH.hom) ≫
          (α_ ak N Gk).inv ≫ (β_ ak N).hom ▷ Gk ≫ (α_ N ak Gk).hom ≫ N ◁ ev ∧
      aW ◁ l ≫ (α_ aW aW H).inv ≫ (β_ aW aW).hom ▷ H ≫ (α_ aW aW H).hom ≫ aW ◁ L =
        ct.inv ▷ (preFunctor t).obj H ≫ μ (preFunctor t) aW H ≫ (preFunctor t).map L ≫ τ ≫
          (postFunctor hm V).map ψ₀.hom ≫ δ (postFunctor hm V) _ _ := by
  intro U V P x₀ t aW M ak N M₁ Gk
  let F₀ := (underlyingFunctor hi₀).hom
  let Fm := (underlyingFunctor hm).hom
  let a' := Fm.app _ x₀
  let s : U ⊗ U ⟶ U ⊗ U := (lift (SSet.const a) (𝟙 U) ≫ TA) ▷ U
  have hsfst : s ≫ fst U U = fst U U ≫ lift (SSet.const a) (𝟙 U) ≫ TA := whiskerRight_fst _ _
  have hssnd : s ≫ snd U U = snd U U := whiskerRight_snd _ _
  have hPfst : P = lift (fst U U ≫ F₀) (snd U U ≫ F₁) ≫ TB :=
    congrArg (· ≫ TB) (tensorHom_eq_lift _ _)
  obtain ⟨φ, hφ, ⟨eH⟩⟩ := exists_exterior_extension hA hTA hP G hG
  obtain ⟨ζ₀⟩ := nonempty_restrict_translate_iso hTA hi₀ a (fst U U) s hsfst
  let X : DiagramColours B V := diagramColour (𝟙 V)
  let x : DiagramColours B V := diagramColour (SSet.const x₀)
  let Y : DiagramColours B V := diagramColour t
  let xk : DiagramColours B (U ⊗ U) := diagramColour (SSet.const x₀)
  let J₀ : DiagramColours B (U ⊗ U) := diagramColour (fst U U ≫ F₀)
  let J₁ : DiagramColours B (U ⊗ U) := diagramColour (snd U U ≫ F₁)
  obtain ⟨tV⟩ := nonempty_diagramColour_tensor_iso hTB (SSet.const x₀) (𝟙 V)
  obtain ⟨tP⟩ := nonempty_diagramColour_tensor_iso hTB (fst U U ≫ F₀) (snd U U ≫ F₁)
  let ψ₀ : Y ≅ x ⊗ X := tV.symm
  let cB : (preFunctor P).obj x ≅ xk := eqToIso (preFunctor_obj_of_eq P (SSet.comp_const _ _))
  let π : (preFunctor P).obj X ≅ J₀ ⊗ J₁ :=
    eqToIso (preFunctor_obj_of_eq P ((Category.comp_id P).trans hPfst)) ≪≫ tP.symm
  let j₁ : (preFunctor s).obj J₁ ≅ J₁ :=
    eqToIso (preFunctor_obj_of_eq s ((reassoc_of% hssnd) F₁))
  obtain ⟨ω, hω⟩ := exists_decomposed_comparison (preFunctor P) (preFunctor s) ψ₀ cB π ζ₀ j₁
  have hdom : (preFunctor P).obj Y = diagramColour (P ≫ t) := preFunctor_obj_of_eq P rfl
  have hcod : (preFunctor s).obj ((preFunctor P).obj X) = diagramColour (s ≫ P) :=
    (congrArg (preFunctor s).obj (preFunctor_obj_of_eq P (Category.comp_id P))).trans
      (preFunctor_obj_of_eq s rfl)
  obtain ⟨h, h₀, h₁, hh⟩ := exists_diagramHom (eqToHom hdom.symm ≫ ω ≫ eqToHom hcod)
  have d₀ : ι₀ ≫ h ≫ Fm = (P ≫ t) ≫ Fm := (reassoc_of% h₀) Fm
  have d₁ : ι₁ ≫ h ≫ Fm = (s ≫ P) ≫ Fm := (reassoc_of% h₁) Fm
  have hM : M = diagramColour Fm := postFunctor_obj_of_eq hm (Category.id_comp _)
  have haW : aW = diagramColour (SSet.const a') := postFunctor_obj_of_eq hm (SSet.const_comp _ _)
  have hτ : (preFunctor t).obj M = (postFunctor hm V).obj Y :=
    ((congrArg (preFunctor t).obj hM).trans (preFunctor_obj_of_eq t rfl)).trans
      (postFunctor_obj_of_eq hm rfl).symm
  have hct : (preFunctor t).obj aW = aW :=
    ((congrArg (preFunctor t).obj haW).trans
      (preFunctor_obj_of_eq t (SSet.comp_const _ _))).trans haW.symm
  obtain ⟨η⟩ := nonempty_diagramColour_iso_iff.2 e₁.symm
  have hqx : ak = (preFunctor (snd U U)).obj (diagramColour (SSet.const a')) :=
    (postFunctor_obj_of_eq hm (SSet.const_comp _ _)).trans
      (preFunctor_obj_of_eq (snd U U) (SSet.comp_const _ _)).symm
  have hqz : (preFunctor (snd U U)).obj (diagramColour (F₁ ≫ Fm)) = M₁ :=
    (preFunctor_obj_of_eq (snd U U) rfl).trans
      (postFunctor_obj_of_eq hm (Category.assoc _ _ _)).symm
  obtain ⟨eN⟩ := nonempty_diagramColour_iso_iff.2 (e₀.symm.comp_left (fst U U))
  let φH : (preFunctor P).obj (diagramColour φ.hom) ≅ N ⊗ Gk :=
    eH ≪≫ ((eqToIso (congrArg diagramColour (Category.comp_id _).symm) ≪≫ eN ≪≫
          eqToIso (postFunctor_obj_of_eq hm (Category.assoc _ _ _)).symm) ⊗ᵢ Iso.refl _)
  obtain ⟨surjL, surjl, inj⟩ := bijective_exterior_restriction hA hTA hP hφ hmc (hTBc.2 x₀) a'
    haW hM
  have hωd := exists_sandwich_map (postFunctor hm (U ⊗ U)) (eq_sandwich_of_eq hdom hcod hh)
    (map_post_diagramHom (K := U ⊗ U) hm h h₀ h₁ d₀ d₁)
  obtain ⟨c, φM, ev, L, l, hc, hev, hL, hl⟩ := exists_linear_lifts_of_square
    (postFunctor hm V) (postFunctor hm (U ⊗ U)) (preFunctor (C := B) (K := V) (L := U ⊗ U) P)
    (preFunctor (C := A) (K := V) (L := U ⊗ U) P)
    (preFunctor (C := B) (K := U ⊗ U) (L := U ⊗ U) s)
    (preFunctor (C := A) (K := U ⊗ U) (L := U ⊗ U) s) (preFunctor (C := A) (K := V) (L := V) t)
    (preFunctor (C := A) (K := U) (L := U ⊗ U) (snd U U)) (postPreIso hm P)
    (isIdentification_postPreIso hm P) (postPreIso hm s) (isIdentification_postPreIso hm s)
    (preCompIso (C := A) s (snd U U) (snd U U) hssnd) (triangleIso_app _)
    (preSquareTrans (C := A) (L := U ⊗ U) (V := V) (t := t) (P := P) (s := s) h h₀ h₁) ψ₀ cB ⟨preFunctor_obj_of_eq P (SSet.comp_const _ _), rfl⟩
    π ζ₀ j₁ ⟨preFunctor_obj_of_eq s ((reassoc_of% hssnd) F₁), rfl⟩ ω hω
    (diagramHom (h ≫ Fm) d₀ d₁)
    hωd (preSquareTrans_app (C := A) (L := U ⊗ U) (V := V) (t := t) (P := P) (s := s) h h₀ h₁ Fm d₀ d₁ hM)
    (preSquareTrans_app_const (C := A) (L := U ⊗ U) (V := V) (t := t) (P := P) (s := s) h h₀ h₁ a' haW)
    (eqToIso hct) ⟨hct, rfl⟩ (eqToHom hτ) ⟨hτ, rfl⟩ (v ≫ η.hom) (eqToIso hqx) ⟨hqx, rfl⟩
    (eqToIso hqz) ⟨hqz, rfl⟩ φH surjL surjl inj
  exact ⟨_, ψ₀, eqToIso hct, eqToHom hτ, c, φH, φM, ev, L, l, ⟨hct, rfl⟩, ⟨hτ, rfl⟩, hc,
    ⟨eqToIso hqx, η, eqToIso hqz, hev⟩, hL, hl⟩

end Operators

end InfinityCat
