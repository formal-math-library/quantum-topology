import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsSpectral.SL.KernelTransform
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PushforwardSwap

/-!
# Left adjoints of pullback commute with pushforward, in strict squares

A strict pullback square along a left fibration maps to the fibre product by paths by a pointwise
equivalence, so along such a square over perfect Artin stacks the left adjoints of pullback
commute with pushforward, for products of prestacks as well.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.nonempty_pushforward_swap`: the commutation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

namespace LanglandsSpectral

/-- Commutation of left and right adjoints passes along equivalences of the square. -/
theorem nonempty_swap_transport {A A₀ B M M₀ Q : Type*} [Category* A] [Category* A₀] [Category* B]
    [Category* M] [Category* M₀] [Category* Q] {I : A₀ ⥤ A} [I.IsEquivalence] {K : M₀ ⥤ M}
    [K.IsEquivalence] {p₀ : A₀ ⥤ M₀} {p' : A ⥤ M} (hp : p₀ ⋙ K ≅ I ⋙ p') {push₀ : M₀ ⥤ A₀}
    (adj₀ : push₀ ⊣ p₀) {push' : M ⥤ A} (adj' : push' ⊣ p') {q₀ : Q ⥤ A₀} {q : Q ⥤ A}
    (hq : q₀ ⋙ I ≅ q) {R₀ : A₀ ⥤ Q} (adjq₀ : q₀ ⊣ R₀) {R : A ⥤ Q} (adjq : q ⊣ R) {r₀ : B ⥤ M₀}
    {r : B ⥤ M} (hr : r₀ ⋙ K ≅ r) {R₀' : M₀ ⥤ B} (adjr₀ : r₀ ⊣ R₀') {R' : M ⥤ B} (adjr : r ⊣ R')
    {push : B ⥤ Q} (swap : R₀' ⋙ push ≅ push₀ ⋙ R₀) : Nonempty (R' ⋙ push ≅ push' ⋙ R) := by
  let EK := K.asEquivalence
  let EI := I.asEquivalence
  let i₁ : R' ≅ EK.inverse ⋙ R₀' :=
    adjr.rightAdjointUniq ((adjr₀.comp EK.toAdjunction).ofNatIsoLeft hr)
  let i₂ : R ≅ EI.inverse ⋙ R₀ :=
    adjq.rightAdjointUniq ((adjq₀.comp EI.toAdjunction).ofNatIsoLeft hq)
  let a : EK.inverse ⋙ push₀ ⋙ I ⊣ p' :=
    ((EK.symm.toAdjunction.comp adj₀).comp EI.toAdjunction).ofNatIsoRight
      (Functor.isoWhiskerLeft _ hp ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight EI.counitIso _ ≪≫ Functor.leftUnitor _)
  let i₃ : push' ≅ EK.inverse ⋙ push₀ ⋙ I := adj'.leftAdjointUniq a
  exact ⟨Functor.isoWhiskerRight i₁ push ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ swap ≪≫ Functor.isoWhiskerLeft EK.inverse (Functor.isoWhiskerLeft push₀
      ((Functor.leftUnitor R₀).symm ≪≫ Functor.isoWhiskerRight EI.unitIso R₀ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft I i₂.symm) ≪≫
      (Functor.associator _ _ _).symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight i₃.symm R⟩

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Z T : Prestack k}

/-- Pullback on colours is an equivalence when it is one on homotopy categories. -/
theorem isEquivalence_colourPullback (φ : X ⟶ Y)
    [(sheafPullback φ).IsEquivalence] : (colourPullback hq φ).IsEquivalence := by
  have hX := isEquivalence_underlyingToColours (qcohMonoidal hq X)
  have hY := isEquivalence_underlyingToColours (qcohMonoidal hq Y)
  have : (HoCat.functor (qcatPullback hq φ)).IsEquivalence := ‹(sheafPullback φ).IsEquivalence›
  have : (underlyingToColours (qcohMonoidal hq Y) ⋙ colourPullback hq φ).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback hq φ)).symm
  exact Functor.isEquivalence_of_comp_left (underlyingToColours (qcohMonoidal hq Y)) _

/-- **Left adjoints of pullback commute with pushforward**, in a strict pullback square. -/
theorem nonempty_pushforward_swap (f : X ⟶ Y) (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) (π : Z ⟶ Y) (hπl : SSet.leftFibrations π.hom.left)
    (hπ : IsUniversallyLeftAdjointable π) (a : T ⟶ Z) (b : T ⟶ X)
    (h : IsPullback a.hom.left b.hom.left π.hom.left f.hom.left)
    {R} (adjR : colourPullback hq f ⊣ R) {R'} (adjR' : colourPullback hq a ⊣ R')
    {push} (adjp : push ⊣ colourPullback hq π) {push'} (adjb : push' ⊣ colourPullback hq b) :
    Nonempty (R' ⋙ push ≅ push' ⋙ R) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have w : a ≫ π = b ≫ f := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  let κ := fibreProduct.lift a b w
  let ι := pathReplacement.incl f
  have := (isPointwiseEquivalence_lift_left hπl h w).isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_incl f
  have := isEquivalence_colourPullback hq κ
  have := isEquivalence_colourPullback hq ι
  have e : κ ≫ fibreProduct.toPathReplacement π f = b ≫ ι := by
    rw [show ι = fibreProduct.lift f (𝟙 X)
      ((Category.comp_id f).trans (Category.id_comp f).symm) from rfl]
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
        Category.assoc, fibreProduct.lift_fst, w]
    · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
        Category.assoc, fibreProduct.lift_snd, Category.comp_id]
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibreProduct.toPathReplacement_path π f)).trans ?_)
      refine (fibreProduct.lift_path a b w).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (fibreProduct.lift_path f (𝟙 X) _))).symm
      rw [w, Category.comp_id]
      exact Category.assoc _ _ _
  obtain ⟨⟨Gp, ⟨ap⟩⟩, -⟩ := pathReplacement.exists_pushforward_proj hq
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory isCompatibleWithColimitsOfShape_modProj
    exists_adjunction_baseChange f hX hY
  have hπd := leftFibrations_dgPointsMap π hπl
  obtain ⟨G', ag, -⟩ := exists_cocontinuous_pushforward_fst hq f hX hY π hπd
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj f)) ap
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst π f)) ag
  let adj := Adjunction.ofIsLeftAdjoint (colourPullback hq (pathReplacement.proj f))
  let adj' := Adjunction.ofIsLeftAdjoint (colourPullback hq (fibreProduct.fst π f))
  have := isRightAdjoint_colourPullback hq (hπ.toPathReplacement f)
  let adj₀ := Adjunction.ofIsRightAdjoint
    (colourPullback hq (fibreProduct.toPathReplacement π f))
  obtain ⟨ex, he⟩ := exists_exchangeIso hq f hX hY π hπd adj adj'
  obtain ⟨swap⟩ := nonempty_iso_of_universal adjp adj₀ ex fun M N η hη =>
    isUniversalArrowTo_pushforward hq f hX hY π hπd hπ adj adj' ex he hη
  refine nonempty_swap_transport (I := colourPullback hq ι) (K := colourPullback hq κ)
    (colourStrictSquare _ _ _ _
      (((pullback_comp _ _).symm.trans (congrArg Prestack.pullback e)).trans (pullback_comp _ _)))
    adj₀ adjb ?_ adj adjR ?_ adj' adjR' swap
  · exact colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq f)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback (pathReplacement.incl_proj f)))
  · exact colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq a)
      ((pullback_comp _ _).symm.trans
        (congrArg Prestack.pullback (fibreProduct.lift_fst a b w)))

/-- In a strict pullback square along a left fibration over perfect Artin stacks pullback to the
corner has a right adjoint. -/
theorem isLeftAdjoint_colourPullback_of_isPullback (f : X ⟶ Y) (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) (π : Z ⟶ Y) (hπl : SSet.leftFibrations π.hom.left) (a : T ⟶ Z)
    (b : T ⟶ X) (h : IsPullback a.hom.left b.hom.left π.hom.left f.hom.left) :
    (colourPullback hq a).IsLeftAdjoint := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have w : a ≫ π = b ≫ f := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  have := (isPointwiseEquivalence_lift_left hπl h w).isEquivalence_qcohHo_map
  have := isEquivalence_colourPullback hq (fibreProduct.lift a b w)
  obtain ⟨G, ag, -⟩ :=
    exists_cocontinuous_pushforward_fst hq f hX hY π (leftFibrations_dgPointsMap π hπl)
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst π f)) ag
  exact Functor.isLeftAdjoint_of_iso (colourMapComp _ _
    (isSymmetricMonoidalFunctor_pullback hq a) ((pullback_comp _ _).symm.trans
      (congrArg Prestack.pullback (fibreProduct.lift_fst a b w))) :
    colourPullback hq (fibreProduct.fst π f) ⋙ colourPullback hq (fibreProduct.lift a b w) ≅
      colourPullback hq a)

end LanglandsSpectral
