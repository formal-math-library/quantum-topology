import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.Descent.Coaugmentation
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.LocalizationEdgeInduction
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.TensorColimitsDetect
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Members and transports of families along equivalences

Compact generation, dualisability of compact objects, stability and compatibility of the tensor
product with small colimits pass along symmetric monoidal equivalences, and members of a family
over equivalent parameters are equivalent.  Over a localization of the nerve of a category, the
transports have cocontinuous conservative right adjoints when those along the images of the
arrows have.

## Main results

* `InfinityCat.IsSymmetricMonoidal.member_fields_of_isEquivalence`.
* `InfinityCat.IsCoCartesianFamily.exists_equivalence_member_of_invertible`.
* `InfinityCat.exists_conservativeRightAdjoint_of_isLocalizationAt`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Cardinal

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u + 1}} {p : X ⟶ NFin.{u + 1}} {q : Y ⟶ NFin.{u + 1}}

/-- **The properties of a member of a family of modules pass along symmetric monoidal
equivalences.** -/
theorem IsSymmetricMonoidal.member_fields_of_isEquivalence (hp : IsSymmetricMonoidal p)
    (hq : IsSymmetricMonoidal q) {e : X ⟶ Y} (he : IsEquivalence e) (heq : e ≫ q = p)
    (hg : InfinityCat.IsCompactlyGenerated.{u} (underlying q : SSet.{u + 1}))
    (hd : ∀ y : (underlying q : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact (ℵ₀ : Cardinal.{u}) y → IsDualisable q y)
    (hs : IsStableCategory (underlying q : SSet.{u + 1}))
    (ht : ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) q) :
    InfinityCat.IsCompactlyGenerated.{u} (underlying p : SSet.{u + 1}) ∧
      (∀ x : (underlying p : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact (ℵ₀ : Cardinal.{u}) x → IsDualisable p x) ∧
      IsStableCategory (underlying p : SSet.{u + 1}) ∧
      ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) p := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hpc := hp.isCoCartesianFibration
  have hqc := hq.isCoCartesianFibration
  have := hpc.1
  have := hqc.1
  have hov := he.isEquivalenceOver hpc hqc heq
  have hu : IsEquivalence (InfinityCat.underlyingMap e heq) := hov.isEquivalence_underlyingMap
  have := hu.1
  have := hu.2.1
  have hcg : InfinityCat.IsCompactlyGenerated.{u} (underlying p : SSet.{u + 1}) :=
    ⟨hu.1, (hu.isPresentableRelativeTo_iff _).2 hg.2⟩
  obtain ⟨-, -, G, h₁, h₂⟩ := id hu
  have hsm : IsSymMonFunctor p q e :=
    ⟨heq, (CatTransfer.exists_inverse_preserving hpc hqc hov).2.1⟩
  refine ⟨hcg, fun x hx => ?_, isStableCategory_of_isEquivalence (F := G)
    ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩ hs, fun K hK => ?_⟩
  · exact IsEquivalence.isDualisable_of_app (C := ⟨X, p, hp⟩) (D := ⟨Y, q, hq⟩) hsm he
      (hd _ ((hu.isCardinalCompact_iff _ x).2 hx))
  · refine isCompatibleWithColimitsOfShape_of_detects (ι := PUnit.{1}) (D := fun _ => Y)
      (q := fun _ => q) (F := fun _ => e) hp (fun _ => hq) (fun _ => hsm)
      (hcg.isPresentable.hasColimitsOfShape hK) (fun _ => ht K hK) fun h x hx => ?_
    exact ⟨fun hh _ => (hu.isColimitCocone_comp_iff hx).2 hh,
      fun hh => (hu.isColimitCocone_comp_iff hx).1 (hh PUnit.unit)⟩

section Invertible

variable {M S : SSet.{u}} {π : M ⟶ S}

/-- Transport along an invertible edge is an equivalence. -/
theorem IsAssociatedFunctor.isEquivalence_of_isInvertibleEdge [Quasicategory S]
    (hπ : IsCoCartesianFibration π) {s t : S _⦋0⦌} {f : Edge s t}
    (hf : S.IsInvertibleEdge f.edge) {F : (fibre π s : SSet.{u}) ⟶ fibre π t}
    (hF : IsAssociatedFunctor π f F) : IsEquivalence F := by
  have := hπ.1
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge f).2 hf).nonempty_invStruct
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hπ I.inv
  exact ⟨quasicategory_fibre π s, quasicategory_fibre π t, G,
    (IsAssociatedFunctor.areNaturallyEquivalent_triangle hπ I.homInvId.simplex I.homInvId.d₂
      I.homInvId.d₀ I.homInvId.d₁ hF hG (isAssociatedFunctor_id hπ s)).symm,
    IsAssociatedFunctor.areNaturallyEquivalent_triangle hπ I.invHomId.simplex I.invHomId.d₂
      I.invHomId.d₀ I.invHomId.d₁ hG hF (isAssociatedFunctor_id hπ t)⟩

/-- **Members of a family over equivalent parameters are equivalent.** -/
theorem IsCoCartesianFamily.exists_equivalence_member_of_invertible [Quasicategory S]
    {p : M ⟶ S ⊗ NFin.{u}} (hp : IsCoCartesianFamily p) {s t : S _⦋0⦌} (f : Edge s t)
    (hf : S.IsInvertibleEdge f.edge) :
    ∃ e : (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}) ⟶ fibre (p ≫ fst S NFin.{u}) t,
      IsEquivalence e ∧ e ≫ familyFibreProj p t = familyFibreProj p s := by
  have hl : lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) = p := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have hq : IsCoCartesianFibration (lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u})) :=
    hl.symm ▸ hp.1
  obtain ⟨F, hF, hs⟩ := hq.exists_isAssociatedFunctor_isSymMonFunctor f
  exact ⟨F, hF.isEquivalence_of_isInvertibleEdge hq.of_lift_fst hf, hs.1⟩

end Invertible

/-- The members of a base change of a family are the members of the family. -/
theorem exists_iso_member_of_isPullback {M N S T : SSet.{u}} {t : N ⟶ M}
    {r : N ⟶ T ⊗ NFin.{u}} {p : M ⟶ S ⊗ NFin.{u}} {g : T ⟶ S}
    (sq : IsPullback t r p (g ▷ NFin.{u})) (a : T _⦋0⦌) :
    ∃ e : (fibre (p ≫ fst S NFin.{u}) (g.app _ a) : SSet.{u}) ≅ fibre (r ≫ fst T NFin.{u}) a,
      e.hom ≫ familyFibreProj r a = familyFibreProj p (g.app _ a) := by
  have h := (isPullback_familyFibre r a).paste_horiz sq
  rw [lift_whiskerRight, const_comp] at h
  exact ⟨((isPullback_familyFibre p (g.app _ a)).isoIsPullback _ _ h),
    IsPullback.isoIsPullback_hom_snd _ _ _ _⟩

section Adjunction

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D C' D' : SSet.QCat.{u + 1}}

/-- A cocontinuous conservative right adjoint is carried across equivalences to a functor that
corresponds to the left adjoint. -/
theorem exists_conservativeRightAdjoint_of_square (F : C ⟶ D) {F' : C' ⟶ D'} {G' : D' ⟶ C'}
    (adj : InfinityCat.Adjunction F' G') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : IsEquivalence ΦC.hom) (hD : IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom))
    (hcol : ∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → HasColimitsOfShape L C'.obj)
    (hG : ∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L G'.hom)
    (hcons : IsConservative G'.hom) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) ∧
      (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L G.hom) ∧
      IsConservative G.hom := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory C'.obj := C'.property
  have : Quasicategory D'.obj := D'.property
  obtain ⟨G, hadj, hGsq⟩ := exists_rightAdjoint_square F adj hC hD e
  have h₁ : SSet.PreservesSmallColimits.{u} (ΦD.hom ≫ G'.hom) :=
    (preservesSmallColimits_iff _).2 fun L hL h x hh => by
      rw [← Category.assoc]
      exact hG L hL _ _ ((hD.isColimitCocone_comp_iff hh.1).2 hh)
  have h₂ := (preservesSmallColimits_iff _).1
    (preservesSmallColimits_of_areNaturallyEquivalent hcol h₁ hGsq.symm)
  refine ⟨G, hadj, fun L hL h x hh => ?_, isConservative_of_square hD hGsq.symm hcons⟩
  refine (hC.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const _ hh.1)).1 ?_
  rw [Category.assoc]
  exact h₂ L hL h x hh

/-- **Cocontinuous conservative right adjoints over a localization.** If the transports along
the images of the arrows of a category have such right adjoints, so have all the transports over
a localization of its nerve. -/
theorem exists_conservativeRightAdjoint_of_isLocalizationAt {A : Type (u + 1)} [Category.{u} A]
    {W : MorphismProperty A} {M S : SSet.{u + 1}} [Quasicategory S] {π : M ⟶ S}
    (hπ : IsCoCartesianFibration π) {L : nerve A ⟶ S} (hL : IsLocalizationAt (nerveEdges W) L)
    (himg : ∀ {a b : A} (f : a ⟶ b)
      (hs : Quasicategory (fibre π (L.app _ (nerveEquiv.symm a)) : SSet.{u + 1}))
      (ht : Quasicategory (fibre π (L.app _ (nerveEquiv.symm b)) : SSet.{u + 1})),
      ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩)
        (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
        IsAssociatedFunctor π ((nerve.edgeMk f).map L) F.hom ∧
          Nonempty (InfinityCat.Adjunction F G) ∧
          (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → PreservesColimitsOfShape K G.hom) ∧
          IsConservative G.hom)
    {s t : S _⦋0⦌} (f : Edge s t) (hs : Quasicategory (fibre π s : SSet.{u + 1}))
    (ht : Quasicategory (fibre π t : SSet.{u + 1})) :
    ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩)
      (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
      IsAssociatedFunctor π f F.hom ∧ Nonempty (InfinityCat.Adjunction F G) ∧
        (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → PreservesColimitsOfShape K G.hom) ∧
        IsConservative G.hom := by
  have := hπ.1
  let P : ∀ {s t : S _⦋0⦌}, Edge s t → Prop := fun {s t} f =>
    ∀ (hs : Quasicategory (fibre π s : SSet.{u + 1}))
      (ht : Quasicategory (fibre π t : SSet.{u + 1})),
      ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩)
        (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
        IsAssociatedFunctor π f F.hom ∧ Nonempty (InfinityCat.Adjunction F G) ∧
          (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → PreservesColimitsOfShape K G.hom) ∧
          IsConservative G.hom
  refine forall_edge_of_isLocalizationAt hL P ?_ ?_ himg f hs ht
  · intro x y z f g h c hf hg hx hz
    obtain ⟨F, G, hF, ⟨adj⟩, hc, hcs⟩ := hf hx (quasicategory_fibre π y)
    obtain ⟨F', G', hF', ⟨adj'⟩, hc', hcs'⟩ := hg (quasicategory_fibre π y) hz
    obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hπ h
    obtain ⟨adj''⟩ := Adjunction.nonempty_comp adj adj'
    obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj''⟩
    obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := F ≫ F')
      (g := ObjectProperty.homMk H) (IsAssociatedFunctor.areNaturallyEquivalent_triangle hπ
        c.simplex c.d₂ c.d₀ c.d₁ hF hF' hH)
    refine ⟨ObjectProperty.homMk H, G' ≫ G, hH,
      (Adjunction.nonempty_iff_bicategory _ _).2 (a.nonempty_of_isoLeft i),
      fun K hK h x hh => ?_, fun a b l hl => hcs' _ (hcs _ hl)⟩
    change IsColimitCocone (h ≫ G'.hom ≫ G.hom) _
    rw [← Category.assoc]
    exact hc K hK _ _ (hc' K hK h x hh)
  · intro s t f hf hs ht
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hπ f
    have he := hF.isEquivalence_of_isInvertibleEdge hπ hf
    obtain ⟨G, ⟨a⟩, -, ⟨η⟩, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence
      (C := ⟨_, hs⟩) (D := ⟨_, ht⟩) (Φ := ObjectProperty.homMk F) he
    obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩
    have hGe : IsEquivalence G.hom := ⟨ht, hs, F, @areNaturallyEquivalent_of_isIso _ _ _ _ ε.inv
      ⟨ε.hom, ε.inv_hom_id, ε.hom_inv_id⟩,
      @areNaturallyEquivalent_of_isIso _ _ _ _ η.inv ⟨η.hom, η.inv_hom_id, η.hom_inv_id⟩⟩
    exact ⟨ObjectProperty.homMk F, G, hF, ⟨adj⟩,
      (preservesSmallColimits_iff _).1 hGe.preservesSmallColimits,
      fun _ _ l hl => hGe.isInvertibleEdge_of_map l hl⟩

end Adjunction

end InfinityCat
