import Canon.Lemmas.FurtherTheory.Bicategory.MateWhisker
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.FurtherTheory.InfinityCat.FunctorClasses
import Canon.Lemmas.FurtherTheory.InfinityCat.RestrictionTwoCells
import Canon.Lemmas.InfinityCat.CocontinuousPrecomposition
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# Universal functors and squares of adjunctions

Let `P₀ : X₀ ⟶ C` be universal among the functors of a class: restriction along `P₀` is an
equivalence from the functors `C ⟶ E` that preserve small colimits to this class.  Let
`i : X₀ ⟶ X` and `L : C ⟶ T` have right adjoints `ε` and `R`, and let `P : X ⟶ T` commute with the
left adjoints and with the right adjoints.  If `E` is stable, then `P` is universal as soon as
functors that vanish on the images of `i` and `L` vanish.

## Main results

* `FurtherTheory.isEquivalence_of_adjoint_squares`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (pre)
open CobordismGeneral.Localisation

noncomputable section

namespace FurtherTheory

/-- A full subcategory has the isomorphisms of the whole. -/
theorem nonempty_iso_fullSubcomplex {Z : SSet.{u}} [Quasicategory Z] {S : Set (Z _⦋0⦌)}
    {a b : (InfinityCat.fullSubcomplex Z S : SSet.{u}) _⦋0⦌} (h : Z.VertexIso a.1 b.1) :
    Nonempty (hoObj a ≅ hoObj b) := by
  obtain ⟨e⟩ := h
  let G := (hoFunctor.map (InfinityCat.fullSubcomplex Z S).ι).toFunctor
  have : G.Full := ⟨fun {X Y} => (bijective_map_ι_fullSubcomplex X.as.as Y.as.as).2⟩
  have : G.Faithful := ⟨fun {X Y} => @(bijective_map_ι_fullSubcomplex X.as.as Y.as.as).1⟩
  exact ⟨G.preimageIso (X := hoObj a) (Y := hoObj b) e⟩

/-- Restriction between classes of functors, on objects. -/
theorem homOfVertex_restriction {X Y E : SSet.{u}} {a : Y ⟶ X} {S : Set (((ihom X).obj E) _⦋0⦌)}
    {S' : Set (((ihom Y).obj E) _⦋0⦌)}
    {G : (InfinityCat.fullSubcomplex _ S : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ S'}
    (hG : G ≫ (InfinityCat.fullSubcomplex _ S').ι =
      (InfinityCat.fullSubcomplex _ S).ι ≫ (pre a).app E)
    (v : (InfinityCat.fullSubcomplex _ S : SSet.{u}) _⦋0⦌) :
    homOfVertex (G.app _ v).1 = a ≫ homOfVertex v.1 := by
  have h : (G.app _ v).1 = ((pre a).app E).app _ v.1 :=
    congrArg (fun φ => φ.app (op ⦋0⦌) v) hG
  rw [h]
  exact homOfVertex_pre_app_vertex a v.1

section

variable {X₀ X C T E : SSet.{u}} [Quasicategory X] [Quasicategory E] {P₀ : X₀ ⟶ C} {P : X ⟶ T}
  {R : T ⟶ C} {ε : X ⟶ X₀} {SC : Set (((ihom C).obj E) _⦋0⦌)} {ST : Set (((ihom T).obj E) _⦋0⦌)}
  {Q₀ : Set (((ihom X₀).obj E) _⦋0⦌)} {Q : Set (((ihom X).obj E) _⦋0⦌)}

/-- Restrictions along `ε` are restrictions along `P`. -/
theorem exists_iso_of_areNaturallyEquivalent (h : AreNaturallyEquivalent (P ≫ R) (ε ≫ P₀))
    {F₀ : (InfinityCat.fullSubcomplex _ SC : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ Q₀}
    (hF₀ : F₀ ≫ (InfinityCat.fullSubcomplex _ Q₀).ι =
      (InfinityCat.fullSubcomplex _ SC).ι ≫ (pre P₀).app E) (hF₀e : InfinityCat.IsEquivalence F₀)
    {F : (InfinityCat.fullSubcomplex _ ST : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ Q}
    (hF : F ≫ (InfinityCat.fullSubcomplex _ Q).ι =
      (InfinityCat.fullSubcomplex _ ST).ι ≫ (pre P).app E)
    {r : (InfinityCat.fullSubcomplex _ SC : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ ST}
    (hr : r ≫ (InfinityCat.fullSubcomplex _ ST).ι =
      (InfinityCat.fullSubcomplex _ SC).ι ≫ (pre R).app E)
    {e : (InfinityCat.fullSubcomplex _ Q₀ : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ Q}
    (he : e ≫ (InfinityCat.fullSubcomplex _ Q).ι =
      (InfinityCat.fullSubcomplex _ Q₀).ι ≫ (pre ε).app E)
    (x : (InfinityCat.fullSubcomplex _ Q₀ : SSet.{u}) _⦋0⦌) :
    ∃ z, Nonempty (hoObj (F.app _ (r.app _ z)) ≅ hoObj (e.app _ x)) := by
  obtain ⟨_, _, G, -, hG⟩ := hF₀e
  let z := G.app _ x
  obtain ⟨e₁⟩ : (InfinityCat.fullSubcomplex _ Q₀ : SSet.{u}).VertexIso (F₀.app _ z) x :=
    vertexIso_app_of_areNaturallyEquivalent hG x
  have e₂ := (natEquiv_iff_vertexIso _ _).1
    (natEquiv_of_areNaturallyEquivalent (h.comp_right (homOfVertex z.1)))
  rw [Category.assoc, Category.assoc, ← homOfVertex_restriction hr, ← homOfVertex_restriction hF,
    ← homOfVertex_restriction hF₀, ← homOfVertex_restriction he, diagramVertex_homOfVertex_eq,
    diagramVertex_homOfVertex_eq] at e₂
  obtain ⟨e₃⟩ := nonempty_iso_fullSubcomplex e₂
  exact ⟨z, ⟨e₃ ≪≫ (hoFunctor.map e).toFunctor.mapIso e₁⟩⟩

end

attribute [local instance] TwoCells.homCategoryQCat

variable {X₀ X C T E : SSet.QCat.{u}} {i : X₀ ⟶ X} {ε : X ⟶ X₀} {L : C ⟶ T} {R : T ⟶ C}
  {P₀ : X₀ ⟶ C} {P : X ⟶ T} {Q₀ : Set (((ihom X₀.obj).obj E.obj) _⦋0⦌)}
  {Q : Set (((ihom X.obj).obj E.obj) _⦋0⦌)}

/-- **Universal functors from squares of adjunctions.** -/
theorem isEquivalence_of_adjoint_squares [UnivLE.{w, u}] (hE : IsStableCategory E.obj)
    (hEc : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E.obj)
    (adjX : InfinityCat.Adjunction i ε) (adj : InfinityCat.Adjunction L R)
    (hL : SSet.PreservesSmallColimits.{w} L.hom) (hR : SSet.PreservesSmallColimits.{w} R.hom)
    (β : P₀ ≫ L ⟶ i ≫ P) [IsIso β]
    [hβ : IsIso (Bicategory.mateEquiv adjX.twoCellAdjunction adj.twoCellAdjunction β)]
    (hQ₀ : IsClosedUnderSmallColimits.{w} _ Q₀) (hQ : IsClosedUnderSmallColimits.{w} _ Q)
    (hQ₀Φ : ∀ Φ : E.obj ⟶ E.obj, SSet.PreservesSmallColimits.{w} Φ → ∀ x ∈ Q₀,
      diagramVertex (homOfVertex x ≫ Φ) ∈ Q₀)
    (hQΦ : ∀ Φ : E.obj ⟶ E.obj, SSet.PreservesSmallColimits.{w} Φ → ∀ x ∈ Q,
      diagramVertex (homOfVertex x ≫ Φ) ∈ Q)
    (hi : ∀ x ∈ Q, (funQCatPre E i).hom.app _ x ∈ Q₀)
    (hε : ∀ x ∈ Q₀, (funQCatPre E ε).hom.app _ x ∈ Q)
    {F₀ : (cocontinuousFunctors.{w} C.obj E.obj : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ Q₀}
    (hF₀ : F₀ ≫ (InfinityCat.fullSubcomplex _ Q₀).ι =
      (cocontinuousFunctors.{w} C.obj E.obj).ι ≫ (pre P₀.hom).app E.obj)
    (hF₀e : InfinityCat.IsEquivalence F₀)
    {F : (cocontinuousFunctors.{w} T.obj E.obj : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ Q}
    (hF : F ≫ (InfinityCat.fullSubcomplex _ Q).ι =
      (cocontinuousFunctors.{w} T.obj E.obj).ι ≫ (pre P.hom).app E.obj)
    (hL₀ : ∀ g : T.obj ⟶ E.obj, SSet.PreservesSmallColimits.{w} g →
      (∀ c, IsZeroVertex E.obj (g.app _ (L.hom.app _ c))) → ∀ t, IsZeroVertex E.obj (g.app _ t))
    (hi₀ : ∀ x ∈ Q, (∀ v, IsZeroVertex E.obj ((homOfVertex x).app _ (i.hom.app _ v))) →
      ∀ v, IsZeroVertex E.obj ((homOfVertex x).app _ v)) :
    InfinityCat.IsEquivalence F := by
  have : Quasicategory E.obj := E.property
  have : Quasicategory X₀.obj := X₀.property
  have : Quasicategory X.obj := X.property
  have : Quasicategory C.obj := C.property
  have : Quasicategory T.obj := T.property
  have hcC := isClosedUnderSmallColimits_cocontinuousMaps.{w} (X := C.obj) hEc
  have hcT := isClosedUnderSmallColimits_cocontinuousMaps.{w} (X := T.obj) hEc
  have hsC : IsStableCategory (cocontinuousQCat.{w} C E).obj :=
    isStableCategory_fullSubcomplex_functors hE hcC fun _ hΦ _ =>
      diagramVertex_comp_mem_cocontinuousMaps hΦ
  have hsT : IsStableCategory (cocontinuousQCat.{w} T E).obj :=
    isStableCategory_fullSubcomplex_functors hE hcT fun _ hΦ _ =>
      diagramVertex_comp_mem_cocontinuousMaps hΦ
  have hsQ₀ : IsStableCategory (fullQCat (funQCat X₀.obj E) Q₀).obj :=
    isStableCategory_fullSubcomplex_functors hE hQ₀ hQ₀Φ
  have hsQ : IsStableCategory (fullQCat (funQCat X.obj E) Q).obj :=
    isStableCategory_fullSubcomplex_functors hE hQ hQΦ
  have hTc : SSet.IsCocomplete.{w} (cocontinuousQCat.{w} T E).obj :=
    have := hsT.quasicategory
    isCocomplete_of_hasColimitsOfShape (hasColimitsOfShape_fullSubcomplex_functors hEc hcT)
  have hQc : SSet.IsCocomplete.{w} (fullQCat (funQCat X.obj E) Q).obj :=
    have := hsQ.quasicategory
    isCocomplete_of_hasColimitsOfShape (hasColimitsOfShape_fullSubcomplex_functors hEc hQ)
  have hLι : (cocontinuousPrecomp E hL).hom ≫ (InfinityCat.fullSubcomplex _ _).ι =
    (InfinityCat.fullSubcomplex _ _).ι ≫ (pre L.hom).app E.obj := rfl
  have hiι : (fullQCatMap (funQCatPre E i) hi).hom ≫ (InfinityCat.fullSubcomplex _ _).ι =
    (InfinityCat.fullSubcomplex _ _).ι ≫ (pre i.hom).app E.obj := rfl
  obtain ⟨a⟩ := adj.nonempty_cocontinuousPrecomp hL hR E
  refine isEquivalence_of_rightAdjoints (hC := hsT) (hC₀ := hsC) (hD := hsQ) (hD₀ := hsQ₀)
    (C := cocontinuousQCat.{w} T E) (C₀ := cocontinuousQCat.{w} C E)
    (D := fullQCat (funQCat X.obj E) Q) (D₀ := fullQCat (funQCat X₀.obj E) Q₀) hTc hQc
    (preservesSmallColimits_of_comp_ι_eq hEc hcT hQ P.hom hF) a
    (preservesSmallColimits_of_comp_ι_eq hEc hcT hcC L.hom hLι) (fun x hx => ?_)
    ((adjX.precompFunctors E).restrict hε hi)
    (preservesSmallColimits_of_comp_ι_eq hEc hQ hQ₀ i.hom hiι) (fun x hx => ?_) (fun x y => ?_)
    fun x => ?_
  · refine (isZeroVertex_functors_iff hE hcT).2
      (hL₀ _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) fun c => ?_)
    exact (congrArg (fun φ : C.obj ⟶ E.obj => IsZeroVertex E.obj (φ.app _ c))
      (homOfVertex_restriction hLι x)).mp ((isZeroVertex_functors_iff hE hcC).1 hx c)
  · refine (isZeroVertex_functors_iff hE hQ).2
      (hi₀ _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) fun c => ?_)
    exact (congrArg (fun φ : X₀.obj ⟶ E.obj => IsZeroVertex E.obj (φ.app _ c))
      (homOfVertex_restriction hiι x)).mp ((isZeroVertex_functors_iff hE hQ₀).1 hx c)
  · obtain ⟨x, rfl⟩ : ∃ x', hoObj x' = x := ⟨x.as.as, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y', hoObj y' = y := ⟨y.as.as, rfl⟩
    let f : C ⟶ E := ObjectProperty.homMk (homOfVertex x.1)
    let g : T ⟶ E := ObjectProperty.homMk (homOfVertex y.1)
    have hf : x.1 = TwoCells.vertex f := (diagramVertex_homOfVertex_eq x.1).symm
    have hg : y.1 = TwoCells.vertex g := (diagramVertex_homOfVertex_eq y.1).symm
    refine TwoCells.bijective_map_restriction P hF (f := R ≫ f) (g := g)
      ((congrArg (((pre R.hom).app E.obj).app _) hf).trans (TwoCells.pre_app_vertex R f)) hg
      (Bicategory.bijective_whiskerLeft_of_isIso_mate adjX.twoCellAdjunction adj.twoCellAdjunction β
        (TwoCells.bijective_whiskerLeft_of_isEquivalence P₀ F₀ hF₀ hF₀e ?_ ?_))
    · exact hf ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
    · have h := funQCatPre_mem E hL y.1 ((vertex_mem_fullSubcomplex_iff _).1 y.2)
      rwa [hg] at h
  · obtain ⟨x, rfl⟩ : ∃ x', hoObj x' = x := ⟨x.as.as, rfl⟩
    have e := areNaturallyEquivalent_of_isIso
      (Bicategory.mateEquiv adjX.twoCellAdjunction adj.twoCellAdjunction β) (hm := hβ)
    obtain ⟨z, hz⟩ := exists_iso_of_areNaturallyEquivalent e.symm hF₀ hF₀e hF
      (r := (cocontinuousPrecomp E hR).hom) rfl (e := (fullQCatMap (funQCatPre E ε) hε).hom) rfl x
    exact ⟨hoObj ((cocontinuousPrecomp E hR).hom.app _ z), hz⟩

end FurtherTheory
