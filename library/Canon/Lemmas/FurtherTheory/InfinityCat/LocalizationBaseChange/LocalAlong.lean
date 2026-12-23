import Canon.Lemmas.FurtherTheory.InfinityCat.LocalizationBaseChange.FullyFaithful
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Left fibrations are local along base changes of localisations

Let `L : C ⟶ D` be a localisation of quasicategories and `X` a left fibration over `D`.  Every
left fibration over `D` is local along the projection `X ×_D C ⟶ X`: restriction of maps over the
base is a homotopy equivalence, because a space of parameters can be put into `X` and pullback of
left fibrations is full and faithful.

## Main results

* `FurtherTheory.LocalizationBaseChange.leftFibrations_fst_of_kanComplex`: products with Kan complexes.
* `FurtherTheory.LocalizationBaseChange.isLocalAlong_pullbackOverMap`: locality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open InfinityFoundations (pullbackOver pullbackOverMap isPullback_pullbackOver)

noncomputable section

namespace FurtherTheory.LocalizationBaseChange

/-- The projection of a product with a Kan complex is a left fibration. -/
theorem leftFibrations_fst_of_kanComplex (X K : SSet.{u}) [KanComplex K] :
    SSet.leftFibrations (fst X K) := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (a ≫ snd _ _)
  refine ⟨⟨⟨lift b σ, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, lift_fst _ _⟩⟩⟩
  · rw [Category.assoc, lift_fst, sq.w]
  · rw [Category.assoc, lift_snd, hσ]

variable {C D : SSet.{u}} {S : C _⦋1⦌ → Prop} {L : C ⟶ D}

/-- The left fibration of a product of a left fibration with a Kan complex. -/
def tensorSpace (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] : SSet.LFib D :=
  ⟨Over.mk (fst X.obj.left K ≫ X.obj.hom), fun _ _ i hi =>
    have := leftFibrations_fst_of_kanComplex X.obj.left K i hi
    have := X.property i hi
    inferInstanceAs (HasLiftingProperty i (fst X.obj.left K ≫ X.obj.hom))⟩

variable (L) in
/-- The total space of the pullback of a product with a space. -/
abbrev tensorPullback (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] : SSet.{u} :=
  (pullbackOver L (tensorSpace X K).obj).left

variable (L) in
/-- The projection of the pullback of a product to the product. -/
def tensorPullbackMap (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] :
    tensorPullback L X K ⟶ X.obj.left ⊗ K :=
  pullbackOverMap L (tensorSpace X K).obj

variable (L) in
/-- The pullback of a product is a pullback square. -/
theorem isPullback_tensorPullback (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] :
    IsPullback (tensorPullbackMap L X K) (pullbackOver L (tensorSpace X K).obj).hom
      (fst X.obj.left K ≫ X.obj.hom) L :=
  isPullback_pullbackOver L (tensorSpace X K).obj

variable (L) in
/-- The pullback of a product with a space maps to the product with the pullback. -/
def pullbackTensorInv (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] :
    tensorPullback L X K ⟶ (pullbackOver L X.obj).left ⊗ K :=
  lift ((isPullback_pullbackOver L X.obj).lift (tensorPullbackMap L X K ≫ fst _ _)
      (pullbackOver L (tensorSpace X K).obj).hom
      ((Category.assoc _ _ _).trans (isPullback_tensorPullback L X K).w))
    (tensorPullbackMap L X K ≫ snd _ _)

variable (L) in
/-- The product with a pullback maps to the pullback of the product. -/
def pullbackTensor (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] :
    (pullbackOver L X.obj).left ⊗ K ⟶ tensorPullback L X K :=
  (isPullback_tensorPullback L X K).lift (pullbackOverMap L X.obj ▷ K)
    (fst _ _ ≫ (pullbackOver L X.obj).hom)
    (by rw [whiskerRight_fst_assoc, (isPullback_pullbackOver L X.obj).w, Category.assoc])

/-- The inverse followed by the whiskered projection is the projection. -/
theorem pullbackTensorInv_whiskerRight (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] :
    pullbackTensorInv L X K ≫ pullbackOverMap L X.obj ▷ K = tensorPullbackMap L X K := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, pullbackTensorInv, lift_fst_assoc]
    exact (isPullback_pullbackOver L X.obj).lift_fst _ _ _
  · rw [Category.assoc, whiskerRight_snd, pullbackTensorInv, lift_snd]

/-- The map to the pullback of the product is inverse to the map out of it. -/
theorem pullbackTensor_pullbackTensorInv (X : SSet.LFib D) (K : SSet.{u}) [KanComplex K] :
    pullbackTensor L X K ≫ pullbackTensorInv L X K = 𝟙 _ := by
  have sq := isPullback_pullbackOver L X.obj
  have hfst : pullbackTensor L X K ≫ tensorPullbackMap L X K = pullbackOverMap L X.obj ▷ K :=
    (isPullback_tensorPullback L X K).lift_fst _ _ _
  have hsnd : pullbackTensor L X K ≫ (pullbackOver L (tensorSpace X K).obj).hom =
      fst _ _ ≫ (pullbackOver L X.obj).hom :=
    (isPullback_tensorPullback L X K).lift_snd _ _ _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, pullbackTensorInv, lift_fst, Category.id_comp]
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, reassoc_of% hfst, whiskerRight_fst]
    · rw [Category.assoc, sq.lift_snd, hsnd]
  · rw [Category.assoc, pullbackTensorInv, lift_snd, reassoc_of% hfst, Category.id_comp,
      whiskerRight_snd]

variable [Quasicategory C] [Quasicategory D] (hL : IsLocalizationAt S L) (X Y : SSet.LFib D)
  (K : SSet.{u}) [KanComplex K]

include hL

/-- A family of maps on the pullback is homotopic to the restriction of a family. -/
theorem exists_homotopy_tensor (h : (pullbackOver L X.obj).left ⊗ K ⟶ Y.obj.left)
    (hh : h ≫ Y.obj.hom = fst _ _ ≫ pullbackOverMap L X.obj ≫ X.obj.hom) :
    ∃ (g : X.obj.left ⊗ K ⟶ Y.obj.left)
      (H : ((pullbackOver L X.obj).left ⊗ K) ⊗ Δ[1] ⟶ Y.obj.left),
      g ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom ∧
        H ≫ Y.obj.hom = fst _ _ ≫ fst _ _ ≫ pullbackOverMap L X.obj ≫ X.obj.hom ∧
        ι₀ ≫ H = pullbackOverMap L X.obj ▷ K ≫ g ∧ ι₁ ≫ H = h := by
  have hbase : tensorPullbackMap L X K ≫ fst _ _ ≫ X.obj.hom =
      pullbackTensorInv L X K ≫ fst _ _ ≫ pullbackOverMap L X.obj ≫ X.obj.hom := by
    rw [← pullbackTensorInv_whiskerRight, Category.assoc, whiskerRight_fst_assoc]
  obtain ⟨g, H, hH, H₀, H₁⟩ : ∃ (g : tensorSpace X K ⟶ Y)
      (H : tensorPullback L X K ⊗ Δ[1] ⟶ Y.obj.left),
      H ≫ Y.obj.hom = fst _ _ ≫ tensorPullbackMap L X K ≫ fst _ _ ≫ X.obj.hom ∧
        ι₀ ≫ H = tensorPullbackMap L X K ≫
          (show X.obj.left ⊗ K ⟶ Y.obj.left from g.hom.left) ∧
        ι₁ ≫ H = pullbackTensorInv L X K ≫ h :=
    exists_homotopy_pullback hL (tensorSpace X K) Y (pullbackTensorInv L X K ≫ h)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans hbase.symm))
  refine ⟨g.hom.left, pullbackTensor L X K ▷ Δ[1] ≫ H, Over.w g.hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, hbase,
      reassoc_of% (pullbackTensor_pullbackTensorInv (L := L) X K)]
  · rw [ι₀_comp_assoc, H₀, ← Category.assoc]
    exact congrArg (· ≫ _) ((isPullback_tensorPullback L X K).lift_fst _ _ _)
  · rw [ι₁_comp_assoc, H₁, reassoc_of% (pullbackTensor_pullbackTensorInv (L := L) X K)]

/-- Families with homotopic restrictions are homotopic. -/
theorem exists_homotopy_of_tensor (g g' : X.obj.left ⊗ K ⟶ Y.obj.left)
    (hg : g ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom) (hg' : g' ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom)
    (H : ((pullbackOver L X.obj).left ⊗ K) ⊗ Δ[1] ⟶ Y.obj.left)
    (hH : H ≫ Y.obj.hom = fst _ _ ≫ fst _ _ ≫ pullbackOverMap L X.obj ≫ X.obj.hom)
    (H₀ : ι₀ ≫ H = pullbackOverMap L X.obj ▷ K ≫ g)
    (H₁ : ι₁ ≫ H = pullbackOverMap L X.obj ▷ K ≫ g') :
    ∃ H' : (X.obj.left ⊗ K) ⊗ Δ[1] ⟶ Y.obj.left,
      H' ≫ Y.obj.hom = fst _ _ ≫ fst _ _ ≫ X.obj.hom ∧ ι₀ ≫ H' = g ∧ ι₁ ≫ H' = g' := by
  have hbase : tensorPullbackMap L X K ≫ fst _ _ ≫ X.obj.hom =
      pullbackTensorInv L X K ≫ fst _ _ ≫ pullbackOverMap L X.obj ≫ X.obj.hom := by
    rw [← pullbackTensorInv_whiskerRight, Category.assoc, whiskerRight_fst_assoc]
  let Q : tensorPullback L X K ⊗ Δ[1] ⟶ Y.obj.left := pullbackTensorInv L X K ▷ Δ[1] ≫ H
  have hQ : Q ≫ Y.obj.hom = fst _ _ ≫ tensorPullbackMap L X K ≫ fst _ _ ≫ X.obj.hom := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, hbase]
  have Q₀ : ι₀ ≫ Q = tensorPullbackMap L X K ≫ g := by
    rw [ι₀_comp_assoc, H₀, reassoc_of% (pullbackTensorInv_whiskerRight (L := L) X K)]
  have Q₁ : ι₁ ≫ Q = tensorPullbackMap L X K ≫ g' := by
    rw [ι₁_comp_assoc, H₁, reassoc_of% (pullbackTensorInv_whiskerRight (L := L) X K)]
  exact exists_homotopy_of_pullback hL (tensorSpace X K) Y
    (ObjectProperty.homMk (Over.homMk g hg)) (ObjectProperty.homMk (Over.homMk g' hg'))
    Q hQ Q₀ Q₁

omit hL

/-- **Left fibrations are local along base changes of a localisation along left fibrations.** -/
theorem isLocalAlong_pullbackOverMap (hL : IsLocalizationAt S L) (X Y : SSet.LFib D) :
    IsLocalAlong (Over.homMk (pullbackOverMap L X.obj) :
      Over.mk (pullbackOverMap L X.obj ≫ X.obj.hom) ⟶ X.obj) Y.obj := by
  rw [isLocalAlong_iff_isEquivalence_precomp]
  let t := pullbackOverMap L X.obj
  let T := (pullbackOver L X.obj).left
  let A := mapOver X.obj.hom Y.obj.hom
  let B := mapOver (t ≫ X.obj.hom) Y.obj.hom
  have hA : KanComplex A := leftFibrations.kanComplex_mapOver Y.property _
  have hB : KanComplex B := leftFibrations.kanComplex_mapOver Y.property _
  let F : A ⟶ B := mapOver.precomp t rfl Y.obj.hom
  have hF : T ◁ F ≫ mapOver.ev _ _ = t ▷ A ≫ mapOver.ev X.obj.hom Y.obj.hom :=
    mapOver.whiskerLeft_precomp_ev t rfl Y.obj.hom
  obtain ⟨g, H, hg, hH, H₀, H₁⟩ :=
    exists_homotopy_tensor hL X Y B (mapOver.ev _ _) (mapOver.ev_comp _ _)
  let G : B ⟶ A := mapOver.curry _ _ g hg
  let K₀ : B ⊗ Δ[1] ⟶ B := mapOver.curry (t ≫ X.obj.hom) Y.obj.hom ((α_ T B Δ[1]).inv ≫ H) (by
    rw [Category.assoc, hH, associator_inv_fst_fst_assoc])
  have hK₀ : ι₀ ≫ K₀ = G ≫ F := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← Category.assoc, show T ◁ (ι₀ : B ⟶ B ⊗ Δ[1]) ≫ (α_ T B Δ[1]).inv = ι₀ from rfl, H₀,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hF, whisker_exchange_assoc,
      mapOver.whiskerLeft_curry_ev]
  have hK₁ : ι₁ ≫ K₀ = 𝟙 _ := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← Category.assoc, show T ◁ (ι₁ : B ⟶ B ⊗ Δ[1]) ≫ (α_ T B Δ[1]).inv = ι₁ from rfl, H₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  let Q : (T ⊗ A) ⊗ Δ[1] ⟶ Y.obj.left :=
    (α_ T A Δ[1]).hom ≫ T ◁ (F ▷ Δ[1] ≫ K₀) ≫ mapOver.ev _ _
  obtain ⟨H', hH', H'₀, H'₁⟩ := exists_homotopy_of_tensor hL X Y A
    (X.obj.left ◁ (F ≫ G) ≫ mapOver.ev _ _) (mapOver.ev _ _)
    (by rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]) (mapOver.ev_comp _ _) Q
    (by
      rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc,
        associator_hom_fst_assoc])
    (by
      rw [← Category.assoc ι₀, show (ι₀ : T ⊗ A ⟶ _) ≫ (α_ T A Δ[1]).hom = T ◁ ι₀ from rfl,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ι₀_comp_assoc, hK₀, ← Category.assoc F G F,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, hF, whisker_exchange_assoc])
    (by
      rw [← Category.assoc ι₁, show (ι₁ : T ⊗ A ⟶ _) ≫ (α_ T A Δ[1]).hom = T ◁ ι₁ from rfl,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ι₁_comp_assoc, hK₁, Category.comp_id, hF])
  let K₁ : A ⊗ Δ[1] ⟶ A :=
    mapOver.curry X.obj.hom Y.obj.hom ((α_ X.obj.left A Δ[1]).inv ≫ H') (by
      rw [Category.assoc, hH', associator_inv_fst_fst_assoc])
  have hK'₀ : ι₀ ≫ K₁ = F ≫ G := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← Category.assoc, show X.obj.left ◁ (ι₀ : A ⟶ A ⊗ Δ[1]) ≫ (α_ X.obj.left A Δ[1]).inv = ι₀
        from rfl, H'₀]
  have hK'₁ : ι₁ ≫ K₁ = 𝟙 _ := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← Category.assoc, show X.obj.left ◁ (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (α_ X.obj.left A Δ[1]).inv = ι₁
        from rfl, H'₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  change IsEquivalence F
  exact ⟨inferInstance, inferInstance, G,
    AreNaturallyEquivalent.symm ⟨K₁, hK'₀, hK'₁, fun _ => isInvertibleEdge_of_kanComplex _⟩,
    ⟨K₀, hK₀, hK₁, fun _ => isInvertibleEdge_of_kanComplex _⟩⟩

end FurtherTheory.LocalizationBaseChange

end
