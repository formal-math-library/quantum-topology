import Canon.Lemmas.LanglandsSatake.Convolution.LiftFullFaithful
import Canon.Lemmas.LanglandsSatake.Convolution.ExchangeRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothLifts

/-!
# Closed sets that are locally products

Let `q : Z ⟶ B` be a map of smooth varieties, `E` a closed set of `Z` and `W` an open of `B` that
does not meet the image of `E`. If `E` is, locally on `B` and up to the preimage of `W`, the product
of the base and a smooth connected affine variety with a point, then the lift of modules along `q`,
with support on `E`, is fully faithful on the holonomic modules that vanish on `W`.

## Main definitions

* `LanglandsSatake.HasProductChart`: over an open of `B` the closed set `E` is a product.

## Main results

* `LanglandsSatake.hasSmoothLifts_of_productCharts`: such a closed set has smooth lifts.
* `LanglandsSatake.bijective_sectionsLift_map_of_productCharts`: the lift is fully faithful.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Charts

variable {k : Type u} [Field k] {Z B : SmoothVariety k}

/-- **Product charts.** Over the open `U` of `B` a closed subvariety of `Z` is the product of `U`
with the spectrum of `K`; it contains `E` there and lies in `E` off the preimage of `W`. -/
def HasProductChart (q : Z ⟶ B) (E : Closeds Z.obj.left.toTopCat) (W : B.obj.left.Opens)
    (K : Type u) [CommRing K] [Algebra k K] (U : B.obj.left.Opens) : Prop :=
  ∃ (D : Z.obj.left.Opens) (Y : SmoothVariety k) (i : Y ⟶ restrictOpen Z D)
    (p : Y ⟶ restrictOpen B U) (r : Y.obj.left ⟶ Spec (CommRingCat.of K)),
    D = toSchemeHom q ⁻¹ᵁ U ∧ IsClosedImmersion (toSchemeHom i) ∧
    p ≫ openInclusion B U = (i ≫ openInclusion Z D) ≫ q ∧
    IsPullback (toSchemeHom p) r (restrictOpen B U).obj.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
    (∀ y : (restrictOpen Z D).obj.left, D.ι y ∈ E → y ∈ Set.range (toSchemeHom i)) ∧
    ∀ x, toSchemeHom ((i ≫ openInclusion Z D) ≫ q) x ∈ W ∨ toSchemeHom (i ≫ openInclusion Z D) x ∈ E

variable {q : Z ⟶ B} {E : Closeds Z.obj.left.toTopCat} {W : B.obj.left.Opens} {K : Type u}
  [CommRing K] [Algebra k K] {U : B.obj.left.Opens}

/-- A product chart restricts to a smaller open. -/
theorem HasProductChart.mono (h : HasProductChart q E W K U) {V : B.obj.left.Opens} (hV : V ≤ U) :
    HasProductChart q E W K V := by
  obtain ⟨_, Y, i, p, r, rfl, hi, hpq, hpb, hrange, hover⟩ := h
  let U' := toSchemeHom q ⁻¹ᵁ U
  let V' := toSchemeHom q ⁻¹ᵁ V
  let f : Y ⟶ Z := i ≫ openInclusion Z U'
  let O := toSchemeHom f ⁻¹ᵁ V'
  let iV : restrictOpen Y O ⟶ restrictOpen Z V' := restrictHom f V' O le_rfl
  let pV : restrictOpen Y O ⟶ restrictOpen B V := restrictHom (f ≫ q) V O le_rfl
  have hVU : IsPullback (toSchemeHom pV) O.ι (B.obj.left.homOfLE hV) (toSchemeHom p) := by
    rw [show toSchemeHom pV = toSchemeHom (f ≫ q) ∣_ V from
      Scheme.Hom.resLE_eq_morphismRestrict _]
    exact isPullback_morphismRestrict_homOfLE hV (toSchemeHom (f ≫ q)) (toSchemeHom p)
      (congrArg toSchemeHom hpq)
  have hval (x : O.toScheme) : toSchemeHom (iV ≫ openInclusion Z V') x = toSchemeHom f x.1 :=
    congrArg (fun φ => toSchemeHom φ x) (restrictHom_comp f V' O le_rfl)
  refine ⟨V', restrictOpen Y O, iV, pV, O.ι ≫ r, rfl, ?_, ?_, ?_, fun z hz => ?_, fun x => ?_⟩
  · change IsClosedImmersion ((toSchemeHom f).resLE V' (toSchemeHom f ⁻¹ᵁ V') le_rfl)
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact @isClosedImmersion_morphismRestrict_comp_ι _ _ U' V' (fun y hy => hV hy)
      (toSchemeHom i) hi
  · exact (restrictHom_comp (f ≫ q) V O le_rfl).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ q) (restrictHom_comp f V' O le_rfl).symm))
  · have h := hVU.paste_vert hpb
    exact (congrArg (fun φ => IsPullback (toSchemeHom pV) (O.ι ≫ r) φ
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (Scheme.homOfLE_ι_assoc _ hV _)).mp h
  · obtain ⟨x, hx⟩ := hrange ⟨z.1, hV z.2⟩ hz
    have hxO : x ∈ O := by
      change U'.ι (toSchemeHom i x) ∈ V'
      rw [hx]
      exact z.2
    exact ⟨⟨x, hxO⟩, V'.ι.isOpenEmbedding.injective ((hval ⟨x, hxO⟩).trans (congrArg U'.ι hx))⟩
  · have h := hover x.1
    refine h.imp (fun h => ?_) fun h => (hval x).symm ▸ h
    have e : toSchemeHom ((iV ≫ openInclusion Z V') ≫ q) x = toSchemeHom (f ≫ q) x.1 :=
      congrArg (toSchemeHom q) (hval x)
    exact e.symm ▸ h

/-- A product chart times a further factor. -/
theorem HasProductChart.prod (h : HasProductChart q E W K U) (V : SmoothVariety k) :
    HasProductChart (prodVarietyMap q V) (E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous)
      (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W) K (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ U) := by
  obtain ⟨_, Y, i, p, r, rfl, hi, hpq, hpb, hrange, hover⟩ := h
  let D := toSchemeHom q ⁻¹ᵁ U
  let f := prodVarietyFst Z V
  let j := i ≫ openInclusion Z D
  have hsq {X X' : SmoothVariety k} (g : X ⟶ X') :
      prodVarietyMap g V ≫ prodVarietyFst X' V = prodVarietyFst X V ≫ g :=
    ObjectProperty.hom_ext _ (prod.map_fst _ _)
  have hmap {X Y Y' : SmoothVariety k} (g : X ⟶ Y) (g' : Y ⟶ Y') :
      prodVarietyMap g V ≫ prodVarietyMap g' V = prodVarietyMap (g ≫ g') V :=
    ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _)))
  obtain ⟨i', hi'j, hi'i⟩ := exists_hom_of_isPullback (Operations.isPullback_restrictHom f D)
    (prodVarietyMap j V) (prodVarietyFst Y V ≫ i) ((hsq j).trans (Category.assoc _ _ _).symm)
  obtain ⟨p', hp'j, hp'p⟩ := exists_hom_of_isPullback
    (Operations.isPullback_restrictHom (prodVarietyFst B V) U)
    (prodVarietyMap (p ≫ openInclusion B U) V) (prodVarietyFst Y V ≫ p)
    ((hsq _).trans (Category.assoc _ _ _).symm)
  have hpull : IsPullback (toSchemeHom i') (toSchemeHom (prodVarietyFst Y V))
      (toSchemeHom (restrictHom f D _ le_rfl)) (toSchemeHom i) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hi'i)
      (Operations.isPullback_restrictHom f D)
    have h₁ : toSchemeHom i' ≫ toSchemeHom (openInclusion _ (toSchemeHom f ⁻¹ᵁ D)) =
      toSchemeHom (prodVarietyMap j V) := congrArg toSchemeHom hi'j
    rw [h₁]
    exact (isPullback_prodVarietyFst Y Z V j).flip
  have hpull' : IsPullback (toSchemeHom p') (toSchemeHom (prodVarietyFst Y V))
      (toSchemeHom (restrictHom (prodVarietyFst B V) U _ le_rfl)) (toSchemeHom p) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hp'p)
      (Operations.isPullback_restrictHom (prodVarietyFst B V) U)
    have h₁ : toSchemeHom p' ≫
        toSchemeHom (openInclusion _ (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ U)) =
      toSchemeHom (prodVarietyMap (p ≫ openInclusion B U) V) := congrArg toSchemeHom hp'j
    rw [h₁]
    exact (isPullback_prodVarietyFst Y B V (p ≫ openInclusion B U)).flip
  refine ⟨toSchemeHom f ⁻¹ᵁ D, prodVariety Y V, i', p', toSchemeHom (prodVarietyFst Y V) ≫ r, ?_,
    MorphismProperty.of_isPullback hpull.flip hi, ?_, ?_, fun y hy => ?_, fun x => ?_⟩
  · exact congrArg (fun g => toSchemeHom g ⁻¹ᵁ U) (hsq q).symm
  · rw [hp'j, hi'j, hmap, hpq]
  · have h := hpull'.paste_vert hpb
    rwa [Over.w (restrictHom (prodVarietyFst B V) U _ le_rfl).hom] at h
  · have hy' : D.ι (toSchemeHom (restrictHom f D _ le_rfl) y) ∈ E := by
      have e : D.ι (toSchemeHom (restrictHom f D _ le_rfl) y) =
          toSchemeHom f ((toSchemeHom f ⁻¹ᵁ D).ι y) :=
        congrArg (fun g => toSchemeHom g y) (restrictHom_comp f D _ le_rfl)
      rw [e]
      exact hy
    obtain ⟨x, hx⟩ := hrange _ hy'
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hpull y x hx.symm
    exact ⟨z, hz⟩
  · have e₁ : ((i' ≫ openInclusion _ _) ≫ prodVarietyMap q V) ≫ prodVarietyFst B V =
        prodVarietyFst Y V ≫ j ≫ q := by
      rw [hi'j, Category.assoc, hsq, ← Category.assoc, hsq, Category.assoc]
    have e₂ : (i' ≫ openInclusion _ _) ≫ f = prodVarietyFst Y V ≫ j := by rw [hi'j, hsq]
    refine (hover (toSchemeHom (prodVarietyFst Y V) x)).imp (fun h => ?_) fun h => ?_
    · exact (congrArg (fun g => toSchemeHom g x) e₁ ▸ h :)
    · exact (congrArg (fun g => toSchemeHom g x) e₂ ▸ h :)

/-- A closed set with product charts has smooth lifts. -/
theorem hasSmoothLifts_of_productCharts {d : ℕ}
    (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (h : ∀ b ∉ W, ∃ U, b ∈ U ∧ HasProductChart q E W K U) (hEW : ∀ p ∈ E, toSchemeHom q p ∉ W) :
    HasSmoothLifts q E W d := by
  intro p hp
  obtain ⟨U, hpU, _, Y, i, π, r, rfl, hi, hpq, hpb, hrange, hover⟩ := h _ (hEW p hp)
  refine ⟨toSchemeHom q ⁻¹ᵁ U, Y, i, hpU, hi, ?_, hrange, hover⟩
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
  have : SmoothOfRelativeDimension d (toSchemeHom π) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hpb.flip hd
  rw [← hpq]
  exact smoothOfRelativeDimension_comp (n := d) (m := 0) (hf := this)
    (hg := inferInstanceAs (SmoothOfRelativeDimension 0 U.ι)) (toSchemeHom π) U.ι

end Charts

section Full

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z B : SmoothVariety k} {q : Z ⟶ B}
  {E : Closeds Z.obj.left.toTopCat} {W : B.obj.left.Opens} {d : ℕ} {K : Type u} [CommRing K]
  [Algebra k K]

include I in
/-- The lift on a chart, naturally in the module. -/
theorem nonempty_restrict_sectionsLift_natIso (hlift : HasSmoothLifts q E W d)
    {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf B.obj))}
    (hQ : haveI := B.property.1; ∀ M, Q M → IsHolonomicDModule M ∧ IsZeroOn M W)
    {X : SmoothVariety k} (V : Z.obj.left.Opens) (i : X ⟶ restrictOpen Z V)
    [IsClosedImmersion (toSchemeHom i)]
    (hrange : ∀ p : (restrictOpen Z V).obj.left, V.ι p ∈ E → p ∈ Set.range (toSchemeHom i))
    (hover : ∀ x, toSchemeHom (i ≫ openInclusion Z V) x ∉ E →
      toSchemeHom ((i ≫ openInclusion Z V) ≫ q) x ∈ W)
    [SmoothOfRelativeDimension d ((i ≫ openInclusion Z V) ≫ q).hom.left] :
    Nonempty (Q.ι ⋙ sectionsLift E d q ⋙ restrictDModules (openInclusion Z V).hom ≅
      Q.ι ⋙ (transferBimodule ((i ≫ openInclusion Z V) ≫ q).hom).sheafTensorOnSheaves ⋙
        (transferBimoduleLeft i.hom).embeddingImage) := by
  have := Z.property.1
  obtain ⟨e⟩ := nonempty_pull_sectionsSupport_natIso q E W (Q := Q) hQ V i hrange hover d
  obtain ⟨c⟩ : Nonempty (Q.ι ⋙ singleFunctor _ 0 ⋙ shriekPullback q.hom ⋙
        derivedSupportedSections E (differentialOperatorSheaf Z.obj) ≅
      Q.ι ⋙ sectionsLift E d q ⋙ singleFunctor _ (-(d : ℤ))) :=
    nonempty_iso_homology_comp_singleFunctor _ _ fun A i hi =>
      hlift.isZero_homology I (hQ A.obj A.property).1 (hQ A.obj A.property).2 hi
  have : IsOpenImmersion (openInclusion Z V).hom.left := inferInstanceAs (IsOpenImmersion V.ι)
  have := (restrictOpen Z V).property.1
  have := (restrictOpen Z V).property.2.2
  let r := restrictDModules (openInclusion Z V).hom
  exact ⟨cancelAfterRestriction _ _ _ (shriekPullback (openInclusion Z V).hom) r
      (singleFunctor _ (-(d : ℤ))) c
      ((r.mapDerivedCategorySingleFunctor (-(d : ℤ))).symm ≪≫
        Functor.isoWhiskerLeft _ (shriekPullbackOpenIso (openInclusion Z V).hom).symm) e⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The lift vanishes off `E`. -/
theorem isZeroOn_sectionsLift_compl (F : SheafOfModules.{u} (differentialOperatorSheaf B.obj)) :
    IsZeroOn ((sectionsLift E d q).obj F) E.compl := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing E.compl
    (differentialOperatorSheaf Z.obj)))
  exact isZeroOn_of_isZero_restrictModules
    (((homologyFunctor _ _).map_isZero (supportOutside_derivedSupportedSections E
      (differentialOperatorSheaf Z.obj) _)).of_iso
        (((restrictModules E.compl _).mapDerivedHomologyIso _).app _).symm)

variable [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include I ε hd in
/-- **Over a chart the lift is fully faithful**: it inverts the unit of the extension from the chart
and maps into it are the maps of the lifts. -/
theorem HasProductChart.bijective_sectionsLift_map {U : B.obj.left.Opens}
    (h : HasProductChart q E W K U) (hlift : HasSmoothLifts q E W d)
    {A A' : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hA : haveI := B.property.1; IsHolonomicDModule A ∧ IsZeroOn A W)
    (hA' : haveI := B.property.1; IsHolonomicDModule A' ∧ IsZeroOn A' W) :
    IsIso ((restrictDModules (openInclusion Z (toSchemeHom q ⁻¹ᵁ U)).hom).map
        ((sectionsLift E d q).map
          ((extendFromOpenUnit U (differentialOperatorSheaf B.obj)).app A'))) ∧
      Function.Bijective fun g : A ⟶ (extendFromOpen U (differentialOperatorSheaf B.obj)).obj A' =>
        (restrictDModules (openInclusion Z (toSchemeHom q ⁻¹ᵁ U)).hom).map
          ((sectionsLift E d q).map g) := by
  obtain ⟨_, Y, i, p, r, rfl, hi, hp, hpb, hrange, hover⟩ := h
  have := B.property.1
  have := Z.property.1
  have := Y.property.1
  have := (restrictOpen B U).property.1
  have := (restrictOpen Z (toSchemeHom q ⁻¹ᵁ U)).property.1
  have : IsClosedImmersion i.hom.left := hi
  have : QuasiCompact U.ι :=
    have : IsLocallyNoetherian B.obj.left := LocallyOfFiniteType.isLocallyNoetherian B.obj.hom
    inferInstance
  have hEA : IsHolonomicDModule ((extendFromOpen U (differentialOperatorSheaf B.obj)).obj A') ∧
      IsZeroOn ((extendFromOpen U (differentialOperatorSheaf B.obj)).obj A') W :=
    ⟨isHolonomicDModule_extendFromOpen U hA'.1, fun O hO => hA'.2 _ (inf_le_right.trans hO)⟩
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
  have hpd : SmoothOfRelativeDimension d p.hom.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hpb.flip hd
  have hd' : SmoothOfRelativeDimension d
      ((i ≫ openInclusion Z (toSchemeHom q ⁻¹ᵁ U)) ≫ q).hom.left := by
    rw [← hp]
    exact smoothOfRelativeDimension_comp (n := d) (m := 0) (hf := hpd)
      (hg := inferInstanceAs (SmoothOfRelativeDimension 0 U.ι)) p.hom.left U.ι
  obtain ⟨α⟩ := nonempty_restrict_sectionsLift_natIso I hlift (Q := fun F => IsHolonomicDModule F ∧
    IsZeroOn F W) (fun _ h => h) (toSchemeHom q ⁻¹ᵁ U) i hrange
      (fun x hx => (hover x).resolve_right hx)
  exact isIso_map_unit_and_bijective_map_of_natIso (openInclusion B U).hom U.opensRange_ι
    _ (L := sectionsLift E d q) (G₁ := (transferBimodule p.hom).sheafTensorOnSheaves)
    (G₂ := (transferBimoduleLeft i.hom).embeddingImage) α
    (transferPullbackCongr (congrArg (·.hom) hp.symm) ≪≫ (transferPullbackCompIso p.hom
      (openInclusion B U).hom).symm ≪≫ Functor.isoWhiskerRight (sheafTensorTransferIso _) _)
    hA hA' hEA
    (bijective_map_transferPullback p.hom d ε r hpb _
      (isQuasicoherentDModule_restrictDModules _ hEA.1.1.1))
    (bijective_map_pushforwardDModule i.hom _ _)

include I ε hd in
/-- **The lift along product charts is fully faithful** on the holonomic modules that vanish on
`W`. -/
theorem bijective_sectionsLift_map_of_productCharts
    (h : ∀ b ∉ W, ∃ U, b ∈ U ∧ HasProductChart q E W K U) (hEW : ∀ p ∈ E, toSchemeHom q p ∉ W)
    {A A' : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hA : haveI := B.property.1; IsHolonomicDModule A ∧ IsZeroOn A W)
    (hA' : haveI := B.property.1; IsHolonomicDModule A' ∧ IsZeroOn A' W) :
    Function.Bijective fun f : A ⟶ A' => (sectionsLift E d q).map f := by
  have := B.property.1
  have hlift := hasSmoothLifts_of_productCharts hd h hEW
  choose U hbU hU using fun b : {b // b ∉ W} => h b.1 b.2
  have hcov : ⨆ o : Option {b // b ∉ W}, o.elim W U = ⊤ := eq_top_iff.2 fun x _ => by
    by_cases hx : x ∈ W
    · exact Opens.mem_iSup.2 ⟨none, hx⟩
    · exact Opens.mem_iSup.2 ⟨some ⟨x, hx⟩, hbU ⟨x, hx⟩⟩
  have hr := fun V : B.obj.left.Opens => Scheme.Opens.opensRange_ι (toSchemeHom q ⁻¹ᵁ V)
  refine bijective_map_of_zero_or_local (sectionsLift E d q)
    (fun F => IsHolonomicDModule F ∧ IsZeroOn F W)
    (fun V => restrictDModules (openInclusion Z (toSchemeHom q ⁻¹ᵁ V)).hom)
    (fun h => h.2) (fun V hV F => isZero_restrictDModules_obj _ (isZeroOn_sectionsLift_compl F)
      ((hr V).le.trans fun x hx hxE => hEW x hxE (hV hx)))
    U hcov
    (fun V V' h A C a b e => restrictDModules_map_eq_of_le _ _
      ((hr V).le.trans ((fun _ hx => h hx : _ ≤ _).trans (hr V').ge)) a b e)
    (fun F F' _ _ a b e => ?_)
    (fun g V hV F F' hF hF' => ((hU g).mono hV).bijective_sectionsLift_map I ε hd hlift hF hF')
    hA hA'
  refine eq_of_forall_exists_restrictDModules_map_eq a b fun y => ?_
  obtain ⟨o, ho⟩ := Opens.mem_iSup.1 (hcov.ge (Set.mem_univ (toSchemeHom q y)))
  exact ⟨_, _, inferInstance, (hr _).ge ho, e o⟩

end Full

end LanglandsSatake
end
