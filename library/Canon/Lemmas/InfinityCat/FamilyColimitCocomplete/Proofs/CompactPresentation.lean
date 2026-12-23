import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Presentations
import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints

/-!
# Presentations by compact generators

Let `C` be a presentable infinity-category and `i : D ⟶ C` a fully faithful functor from a small
one whose values are `κ`-compact and generate `C` under small `κ`-filtered colimits.  The extension
of `i` to presheaves on `D` has a right adjoint that preserves `κ`-filtered colimits.  So its counit
is invertible, being so at the values of `i`, and `C` is a localisation of the presheaves at a small
set of edges.

See more: Lurie, *Higher topos theory*, proof of Theorem 5.5.1.1 and Proposition 5.5.4.20.

## Main results

* `InfinityCat.isEquivalence_restrictionOn_of_isYonedaEmbedding`: presheaves are free.
* `InfinityCat.IsPresentedBy.of_natEquiv`: presentations of naturally equivalent maps.
* `InfinityCat.exists_isPresentedBy_of_generators`: the presentation.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open InfinityFoundations (IsYonedaEmbedding)

noncomputable section

namespace InfinityCat

/-- If restriction along the lift of a map to its own universe is an equivalence on the colimit
preserving maps, so is restriction along the map. -/
theorem isEquivalence_restrictionOn_of_ulift {A B E : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory E] {j : A ⟶ B}
    (h : IsEquivalence (restrictionOn (SSet.uliftFunctor.{u, u}.map j)
      (cocontinuousMaps.{w} (SSet.uliftFunctor.{u, u}.obj B) E))) :
    IsEquivalence (restrictionOn j (cocontinuousMaps.{w} B E)) := by
  let e : ∀ X : SSet.{u}, SSet.uliftFunctor.{u, u}.obj X ≅ X := fun X =>
    NatIso.ofComponents (fun _ => Equiv.ulift.toIso) fun _ => rfl
  have ha : IsEquivalence (e B).hom := isEquivalence_of_isIso _
  obtain ⟨R, hR, hRe⟩ := ha.restrictsToEquivalence_cocontinuousMaps.{w} (E := E)
  have hb : IsEquivalence ((pre (e A).hom).app E) := CatTransfer.isEquivalence_pre
    (isEquivalence_of_isIso _) E
  refine hb.of_comp_right ?_
  have : restrictionOn j (cocontinuousMaps.{w} B E) ≫ (pre (e A).hom).app E =
      R ≫ restrictionOn (SSet.uliftFunctor.{u, u}.map j)
        (cocontinuousMaps.{w} (SSet.uliftFunctor.{u, u}.obj B) E) := by
    rw [restrictionOn, restrictionOn, ← Category.assoc R, hR, Category.assoc, Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map]
    rfl
  rw [this]
  exact hRe.comp h

/-- Naturally equivalent maps determine the same classes of maps. -/
theorem IsDeterminedOn.of_natEquiv {J X E : SSet.{u}} [Quasicategory E] {i i' : J ⟶ X}
    (e : NatEquiv i i') {A : Set (((ihom X).obj E) _⦋0⦌)} (h : IsDeterminedOn i A) :
    IsDeterminedOn i' A :=
  IsFullEmbedding.of_natEquiv h (natEquiv_comp_left _ (natEquiv_pre e E))

/-- Naturally equivalent maps have the same extendable maps. -/
theorem extendableMaps_congr {J X E : SSet.{u}} {i i' : J ⟶ X}
    (e : NatEquiv i i') (A : Set (((ihom X).obj E) _⦋0⦌)) :
    extendableMaps i A = extendableMaps i' A := by
  ext v
  rw [mem_extendableMaps_iff, mem_extendableMaps_iff]
  exact exists_congr fun x => and_congr_right fun _ =>
    ⟨natEquiv_trans (natEquiv_comp_right (natEquiv_symm e) _),
      natEquiv_trans (natEquiv_comp_right e _)⟩

/-- A presentation of a map is one of every naturally equivalent map. -/
theorem IsPresentedBy.of_natEquiv {J C P : SSet.{u}} {i i' : J ⟶ C} {y : J ⟶ P}
    {S : P _⦋1⦌ → Prop} (h : IsPresentedBy.{w} i y S) (e : NatEquiv i i') :
    IsPresentedBy.{w} i' y S :=
  ⟨fun E _ hE => (h.generating E hE).of_natEquiv e, h.free, h.extends_,
    fun E _ hE f => extendableMaps_congr e (cocontinuousMaps.{w} C E) ▸ h.mem_iff E hE f⟩

variable {D : SSet.{w + 1}} [Quasicategory D] [∀ n, Small.{w} (D.obj n)]
  [Quasicategory (presheaves.{w} D)] {j : D ⟶ presheaves.{w} D}

/-- Restriction along a Yoneda embedding is an equivalence from the colimit preserving functors to
all functors. -/
theorem isEquivalence_restrictionOn_of_isYonedaEmbedding (hj : IsYonedaEmbedding j)
    {E : SSet.{w + 1}} [Quasicategory E]
    (hE : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    IsEquivalence (restrictionOn j (cocontinuousMaps.{w} (presheaves.{w} D) E)) := by
  refine isEquivalence_restrictionOn_of_ulift
    (InfinityFoundations.isEquivalence_restriction_cocontinuousFunctors.{w + 1, w} hj ?_)
  intro K hK p
  obtain ⟨h, x, hp, hh⟩ := hE K hK p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.choose
  exact ⟨c, by rw [← hc, ← ha] at hh; exact hh.sset⟩

omit [Quasicategory (presheaves.{w} D)] in
/-- **Compact generators present an infinity-category.**  A fully faithful functor from a small
infinity-category with `κ`-compact values that generate under small `κ`-filtered colimits is
presented by a small set of edges of presheaves. -/
theorem exists_isPresentedBy_of_generators {C : SSet.{w + 1}} [Quasicategory C]
    (hC : IsPresentable.{w} C) {κ : Cardinal.{w}} (hκ : κ.IsRegular) {i : D ⟶ C}
    (hi : IsFullyFaithful i) (hcpt : ∀ d, SSet.IsCardinalCompact.{w} κ (i.app _ d))
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{w + 1}) (h : K ⊗ Δ[1] ⟶ C),
      ((∀ n, Small.{w} (K.obj n)) ∧ SSet.IsCardinalFiltered.{w} κ K) ∧ IsColimitCocone h x ∧
        ∀ k : K _⦋0⦌, ∃ d, C.VertexIso (i.app _ d) ((ι₀ ≫ h).app _ k)) :
    ∃ (P : SSet.{w + 1}) (_ : Quasicategory P) (y : D ⟶ P) (S : Set (P _⦋1⦌)),
      Small.{w} S ∧ IsPresentedBy.{w} i y (· ∈ S) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have : Quasicategory (presheaves.{w} D) := inferInstance
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding D
  have hP := isPresentable_presheaves_small D ‹_›
  have hcol : ∀ {A : SSet.{w + 1}} [Quasicategory A], IsPresentable.{w} A →
      ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K A :=
    fun hA K hK => hasColimitsOfShape_of_isCocomplete hA.1 hK
  have hext : ∀ (E : SSet.{w + 1}) [Quasicategory E],
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∀ f : D ⟶ E, ∃ F : presheaves.{w} D ⟶ E,
          PreservesSmallColimits.{w} F ∧ NatEquiv (j ≫ F) f := fun E _ hE f => by
    have hf : diagramVertex f ∈ extendableMaps j (cocontinuousMaps.{w} (presheaves.{w} D) E) :=
      (isEquivalence_restrictionOn_of_isYonedaEmbedding hj hE).isFullEmbedding.2.symm.subset
        (Set.mem_univ _)
    obtain ⟨x, hx, hxf⟩ := mem_extendableMaps_iff.1 hf
    rw [SSet.homOfVertex_diagramVertex_eq] at hxf
    exact ⟨homOfVertex x, hx, hxf⟩
  obtain ⟨L, hL, hjL⟩ := hext C (hcol hC) i
  obtain ⟨R, hLR⟩ := (InfinityFoundations.exists_rightAdjoint_iff hP hC L).2 hL
  let P₁ : SSet.QCat.{w + 1} := ⟨presheaves.{w} D, inferInstance⟩
  let C₁ : SSet.QCat.{w + 1} := ⟨C, inferInstance⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk L : P₁ ⟶ C₁))
    (G := (ObjectProperty.homMk R : C₁ ⟶ P₁)) hLR
  have hLi : ∀ d : D _⦋0⦌, C.VertexIso (L.app _ (j.app _ d)) (i.app _ d) :=
    vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv hjL)
  have hff : IsFullyFaithful (j ≫ L) :=
    hi.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv (natEquiv_symm hjL))
  have hL' : ∀ K : SSet.{w + 1}, (∀ n, Small.{w} (K.obj n)) → PreservesColimitsOfShape K L :=
    (preservesSmallColimits_iff L).1 hL
  -- the right adjoint preserves filtered colimits
  have hdet : DetectsInvertible (Set.range (j.app (op ⦋0⦌))) :=
    DetectsInvertible.of_generates fun X => ⟨_, KanExtensions.commaCone j X,
      (isExtendedAt_proj_iff j X).1
        (InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hj X),
      fun k => by rw [KanExtensions.ι₀_commaCone]; exact ⟨_, rfl⟩⟩
  have hR : ∀ K : SSet.{w + 1}, (∀ n, Small.{w} (K.obj n)) ∧ SSet.IsCardinalFiltered.{w} κ K →
      PreservesColimitsOfShape K R := by
    rintro K ⟨hK, hfil⟩ h x hx
    obtain ⟨p, hp⟩ : ∃ p, ι₀ ≫ h = p := ⟨_, rfl⟩
    obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq (p := p) h x hp hx.1
    rw [← hc] at hx
    have h' := (mapsToColimit_iff_isColimitCocone R c).1
      (adj.mapsToColimit_of_detectsInvertible hκ.aleph0_le
        (by rintro _ ⟨d, rfl⟩; exact isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le d)
        (by rintro _ ⟨d, rfl⟩; exact isCardinalCompact_of_vertexIso (hLi d) (hcpt d))
        hdet hfil hx.sset (hasSmallColimits_presheaves D K hK _))
    rwa [hc] at h'
  -- the counit is invertible
  have hε : IsInvertibleTransformation adj.counit :=
    adj.isInvertibleTransformation_counit_of_generated
      (fun K => (∀ n, Small.{w} (K.obj n)) ∧ SSet.IsCardinalFiltered.{w} κ K)
      (fun K hK => hL' K hK.1) hR {c | ∃ d, C.VertexIso (i.app _ d) c} hgen fun s hs => by
        obtain ⟨d, ⟨m⟩⟩ := hs
        obtain ⟨m'⟩ := hLi d
        have hm := isHomotopyEquivalence_mapSpaceMap_of_isYonedaEmbedding hj hL' hff
        exact adj.isInvertibleEdge_counit_of_iso (m' ≪≫ m) (adj.isInvertibleEdge_counit_app
          (adj.mem_unitInvertibleObjects_of_mapSpaceMap (hm _ d) (hm _ d)))
  -- the units that suffice
  obtain ⟨W, hW, hWη, hWall⟩ := exists_small_invertsUnit hP adj.ι₀_unit adj.ι₁_unit hL
    (isAccessibleFunctor_of_isLeftAdjoint hC hP hLR)
  have key := isPresentedBy_of_reflection
    (fun E _ hE => (isEquivalence_restrictionOn_of_isYonedaEmbedding hj hE).isFullEmbedding.1)
    hext hP.1 adj.ι₀_unit adj.ι₁_unit ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, hε⟩ hL
    (W := W) (fun e he => ?_) fun E _ => hWall E
  · exact ⟨_, inferInstance, j, W, hW, key.of_natEquiv hjL⟩
  · obtain ⟨x, rfl⟩ := hWη e he
    have := adj.isInvertibleTransformation_counit_iff.1 hε
    have ht := adj.homotopyCategoryAdjunction.left_triangle_components
      (Truncated.HomotopyCategory.mk x)
    have hiso : IsIso ((HoCat.functor (ObjectProperty.homMk L : P₁ ⟶ C₁)).map
        (adj.homotopyCategoryAdjunction.unit.app (Truncated.HomotopyCategory.mk x))) :=
      IsIso.inv_eq_of_inv_hom_id ht ▸ inferInstance
    exact (isInvertibleEdge_iff_isIso_homMk
      ((TwoCells.componentEdge (f := 𝟙 P₁) (g := _ ≫ _) adj.unit adj.ι₀_unit adj.ι₁_unit x).map
        L)).2 hiso

end InfinityCat
