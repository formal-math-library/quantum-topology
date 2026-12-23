import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.FamilyColimitLocalisation
import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase
import Canon.Lemmas.LanglandsStatement.RestrictionFamilyExchange

/-!
# The inputs of spectral localisation on the values

The inputs to the pull-push localisation out of a colimit of a family of restrictions are read on
the values of the diagrams: right adjoints of the components of a map of families that preserve
colimits give such adjoints on the fibres, a cone whose components preserve colimits does so on the
fibres, and a left adjoint of it relative to the base is a left adjoint on the fibres, so preserves
colimits there, and preserves coCartesian edges (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `LanglandsStatement.exists_rightAdjoint_fibre_restrictionFamilyMap`: right adjoints on fibres.
* `LanglandsStatement.exists_preservesSmallColimits_fibre_restrictionFamilyCone`: the cone.
* `LanglandsStatement.preservesSmallColimits_fibre_push`: the relative left adjoint on fibres.
* `LanglandsStatement.isCoCartesianEdge_push`: the relative left adjoint on coCartesian edges.
* `LanglandsStatement.isCoCartesianEdge_evaluationPullback`: `ev^*` on coCartesian edges.
* `LanglandsStatement.exists_localisation_restrictionFamily`: the localisation from the values.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace LanglandsStatement

open InfinityCat InfinityCat.Monadicity AlgebraicGeometry DerivedGeometry

variable {D D' : SurjectionIndex.{u} ⥤ SSet.{u + 1}} {C : SSet.{u + 1}}

/-- Every vertex of the base is a finite set. -/
theorem exists_eq_objVertex (s : (surjectionBase.{u}) _⦋0⦌) :
    ∃ I : SurjectionIndex.{u}, s = opObjEquiv.symm (objVertex I) := by
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective s
  let c' : ComposableArrows SurjectionIndex.{u} 0 := c
  exact ⟨c'.obj 0, congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)⟩

/-- Isomorphisms of quasicategories preserve small colimits. -/
theorem preservesSmallColimits_iso {A B : SSet.{u + 1}} (hA : Quasicategory A)
    (hB : Quasicategory B) (e : A ≅ B) : SSet.PreservesSmallColimits.{w} e.hom :=
  fun _ _ _ _ hc => (Adjunction.ofIso (C := ⟨A, hA⟩) (D := ⟨B, hB⟩) (ObjectProperty.homMk e.hom)
    (ObjectProperty.homMk e.inv) e.hom_inv_id e.inv_hom_id).mapsToColimit hc

/-- The fibres of a family of restrictions are quasicategories. -/
theorem quasicategory_fibre_restrictionFamily (hD : ∀ I, Quasicategory (D.obj I))
    (s : (surjectionBase.{u}) _⦋0⦌) :
    Quasicategory (fibre (restrictionFamily.proj D) s : SSet.{u + 1}) :=
  have := innerFibration_restrictionFamily_proj hD
  quasicategory_fibre _ s

/-- **Right adjoints on the fibres**: if the component at each finite set has a right adjoint that
preserves small colimits, so has the map of families on each fibre. -/
theorem exists_rightAdjoint_fibre_restrictionFamilyMap (hD : ∀ I, Quasicategory (D.obj I))
    (hD' : ∀ I, Quasicategory (D'.obj I)) (α : D ⟶ D')
    (hα : ∀ I, ∃ r : (⟨D'.obj I, hD' I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj I, hD I⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (α.app I) :
        (⟨D.obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D'.obj I, hD' I⟩) r) ∧
      SSet.PreservesSmallColimits.{w} r.hom)
    {F : restrictionFamily D ⟶ restrictionFamily D'}
    (hF : F ≫ restrictionFamily.proj D' = restrictionFamily.proj D)
    (hFα : F = restrictionFamilyMap α) (s : (surjectionBase.{u}) _⦋0⦌) :
    ∃ (_ : Quasicategory (fibre (restrictionFamily.proj D) s : SSet.{u + 1}))
      (_ : Quasicategory (fibre (restrictionFamily.proj D') s : SSet.{u + 1}))
      (G : (⟨(fibre (restrictionFamily.proj D') s : SSet.{u + 1}), inferInstance⟩ :
          SSet.QCat.{u + 1}) ⟶
        ⟨(fibre (restrictionFamily.proj D) s : SSet.{u + 1}), inferInstance⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F hF s)) G) ∧
        SSet.PreservesSmallColimits.{w} G.hom := by
  subst hFα
  obtain ⟨I, rfl⟩ := exists_eq_objVertex s
  have h₁ := quasicategory_fibre_restrictionFamily hD (opObjEquiv.symm (objVertex I))
  have h₂ := quasicategory_fibre_restrictionFamily hD' (opObjEquiv.symm (objVertex I))
  obtain ⟨r, ⟨a⟩, hr⟩ := hα I
  obtain ⟨e, he⟩ := exists_iso_fibre_restrictionFamily D I
  obtain ⟨e', he'⟩ := exists_iso_fibre_restrictionFamily D' I
  have heq : e.inv ≫ α.app I ≫ e'.hom =
      fibreMap (restrictionFamilyMap α) hF (opObjEquiv.symm (objVertex I)) := by
    rw [← cancel_mono (fibre _ _).ι, ← cancel_epi e.hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, fibreMap, Subcomplex.lift_ι]
    rw [he', ← restrictionValue_map, reassoc_of% he]
  let A : SSet.QCat.{u + 1} := ⟨_, hD I⟩
  let A' : SSet.QCat.{u + 1} := ⟨_, hD' I⟩
  let B : SSet.QCat.{u + 1} := ⟨_, h₁⟩
  let B' : SSet.QCat.{u + 1} := ⟨_, h₂⟩
  obtain ⟨b⟩ := InfinityCat.Adjunction.nonempty_comp
    (Adjunction.ofIso (C := B) (D := A) (ObjectProperty.homMk e.inv) (ObjectProperty.homMk e.hom)
      e.inv_hom_id e.hom_inv_id) a
  obtain ⟨c⟩ := InfinityCat.Adjunction.nonempty_comp b
    (Adjunction.ofIso (C := A') (D := B') (ObjectProperty.homMk e'.hom)
      (ObjectProperty.homMk e'.inv) e'.hom_inv_id e'.inv_hom_id)
  refine ⟨h₁, h₂, _, ⟨?_⟩, PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_iso h₂ (hD' I) e'.symm)
    (PresentableObj.preservesSmallColimits_comp hr (preservesSmallColimits_iso (hD I) h₁ e))⟩
  have h : ((ObjectProperty.homMk e.inv : B ⟶ A) ≫ ObjectProperty.homMk (α.app I)) ≫
      (ObjectProperty.homMk e'.hom : A' ⟶ B') =
        ObjectProperty.homMk (fibreMap (restrictionFamilyMap α) hF _) :=
    ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans heq)
  exact h ▸ c

/-- **The cone on the fibres**: if each component preserves small colimits, so does the map from
the cone point to each fibre. -/
theorem exists_preservesSmallColimits_fibre_restrictionFamilyCone
    (hD : ∀ I, Quasicategory (D.obj I)) (β : (Functor.const _).obj C ⟶ D)
    (hβ : ∀ I, SSet.PreservesSmallColimits.{w} (β.app I : C ⟶ D.obj I))
    (s : (surjectionBase.{u}) _⦋0⦌) :
    ∃ g : C ⟶ (fibre (restrictionFamily.proj D) s : SSet.{u + 1}),
      g ≫ (fibre (restrictionFamily.proj D) s).ι =
          lift (𝟙 C) (SSet.const s) ≫ restrictionFamilyCone β ∧
        SSet.PreservesSmallColimits.{w} g := by
  obtain ⟨I, rfl⟩ := exists_eq_objVertex s
  obtain ⟨e, he⟩ := exists_iso_fibre_restrictionFamily D I
  refine ⟨β.app I ≫ e.hom, ?_, PresentableObj.preservesSmallColimits_comp (hβ I)
    (preservesSmallColimits_iso (hD I) (quasicategory_fibre_restrictionFamily hD _) e)⟩
  rw [Category.assoc, he]
  ext n x
  exact congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
    (InfinityCat.lift_relativeNerveCone (G := D ⋙ opFunctor) (C := C.op)
      { app := fun J => opFunctor.map (β.app J)
        naturality := fun J K f => (Category.id_comp _).trans ((congrArg opFunctor.map
          ((Category.id_comp _).symm.trans (β.naturality f))).trans (opFunctor.map_comp _ _)) } I)
    _) (opObjEquiv.symm x)).symm

variable (hD : ∀ I, Quasicategory (D.obj I)) (hC : Quasicategory C)
  [hR : (restrictionFamily D).Quasicategory] [hCB : (C ⊗ surjectionBase.{u}).Quasicategory]
  {pull : (⟨C ⊗ surjectionBase.{u}, hCB⟩ : SSet.QCat.{u + 1}) ⟶ ⟨restrictionFamily D, hR⟩}
  {push : (⟨restrictionFamily D, hR⟩ : SSet.QCat.{u + 1}) ⟶ ⟨C ⊗ surjectionBase.{u}, hCB⟩}
  (hpush : IsRelativeLeftAdjoint (restrictionFamily.proj D) (snd C surjectionBase.{u}) pull push)

include hD hC hpush

/-- A left adjoint relative to the base carries coCartesian edges of the family to coCartesian
edges. -/
theorem isCoCartesianEdge_push {e : (restrictionFamily D) _⦋1⦌}
    (he : IsCoCartesianEdge (restrictionFamily.proj D) e) :
    IsCoCartesianEdge (snd C surjectionBase.{u}) (push.hom.app _ e) := by
  have hB : (surjectionBase.{u}).Quasicategory := SSet.JoyalHorn.quasicategory_op
  have := innerFibration_restrictionFamily_proj hD
  have := innerFibration_snd C surjectionBase.{u}
  exact hpush.isCoCartesianEdge_map he

/-- **A left adjoint relative to the base preserves small colimits on each fibre**, whatever
follows from the projection to the cone point. -/
theorem preservesSmallColimits_fibre_push (s : (surjectionBase.{u}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w}
      ((fibre (restrictionFamily.proj D) s).ι ≫ push.hom ≫ fst C surjectionBase.{u}) := by
  have hB : (surjectionBase.{u}).Quasicategory := SSet.JoyalHorn.quasicategory_op
  have := innerFibration_restrictionFamily_proj hD
  have := innerFibration_snd C surjectionBase.{u}
  have h₁ := quasicategory_fibre_restrictionFamily hD s
  have h₂ : Quasicategory (fibre (snd C surjectionBase.{u}) s : SSet.{u + 1}) :=
    quasicategory_fibre _ s
  obtain ⟨a⟩ := hpush.nonempty_adjunction_fibre s
  let σ : (fibre (snd C surjectionBase.{u}) s : SSet.{u + 1}) ≅ C :=
    { hom := (fibre _ s).ι ≫ fst _ _
      inv := Subcomplex.lift (lift (𝟙 C) (SSet.const s)) (range_le_fibre _ _ _ (lift_snd _ _))
      hom_inv_id := by
        rw [← cancel_mono (fibre _ s).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
          comp_lift, Category.comp_id, SSet.comp_const]
        refine CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) ?_
        rw [lift_snd, fibre_ι_comp]
      inv_hom_id := by rw [Subcomplex.lift_ι_assoc, lift_fst] }
  rw [show (fibre (restrictionFamily.proj D) s).ι ≫ push.hom ≫ fst C surjectionBase.{u} =
      fibreMap push.hom hpush.2.1 s ≫ σ.hom from
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Subcomplex.lift_ι _ _).symm)).trans
      (Category.assoc _ _ _)]
  exact PresentableObj.preservesSmallColimits_comp (fun _ _ _ _ hc => a.mapsToColimit hc)
    (preservesSmallColimits_iso h₂ hC σ)

omit hD hC hpush hR hCB

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcatTransfer (E : SSet.QCat.{u + 1}) : Quasicategory E.obj :=
  E.property

/-- **Localisation out of the colimit of a family of restrictions, from the values**: for a map
of families with colimit preserving right adjoints at each finite set that carries universal
arrows for the restrictions to universal arrows, a cone with colimit preserving components, and a
left adjoint of the cone relative to the base. -/
theorem exists_localisation_restrictionFamily {D D' : SurjectionIndex.{u} ⥤ SSet.{u + 1}}
    (hD : ∀ I, Quasicategory (D.obj I)) (hD' : ∀ I, Quasicategory (D'.obj I))
    {E : SSet.QCat.{u + 1}} {C : SSet.QCat.{u + 1}}
    (hS : (surjectionBase.{u}).Quasicategory) [hR : (restrictionFamily D).Quasicategory]
    [hR' : (restrictionFamily D').Quasicategory]
    {j : (⟨restrictionFamily D, hR⟩ : SSet.QCat.{u + 1}) ⟶ C}
    (hj : IsFamilyColimit.{w} (restrictionFamily.proj D) j.hom)
    (hSC : HasColimitsOfShape surjectionBase.{u} C.obj) (hE : InfinityCat.IsPresentable.{w} E.obj)
    (hSE : ∀ L : C ⟶ E, SSet.PreservesSmallColimits.{w} L.hom →
      PreservesColimitsOfShape surjectionBase.{u} L.hom)
    (α : D ⟶ D')
    (hα : ∀ I, ∃ r : (⟨D'.obj I, hD' I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj I, hD I⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (α.app I) :
        (⟨D.obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D'.obj I, hD' I⟩) r) ∧
      SSet.PreservesSmallColimits.{w} r.hom)
    (hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨D.obj J, hD J⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj I, hD I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (D.map f) :
          (⟨D.obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj J, hD J⟩)))
    (hl' : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨D'.obj J, hD' J⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D'.obj I, hD' I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (D'.map f) :
          (⟨D'.obj I, hD' I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D'.obj J, hD' J⟩)))
    (hex : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J) (y : (D.obj J) _⦋0⦌),
      ∃ (x : (D.obj I) _⦋0⦌) (η : Edge y ((D.map f).app _ x))
        (η' : Edge ((α.app J).app _ y) ((D'.map f).app _ ((α.app I).app _ x))),
        η'.edge = (α.app J).app _ η.edge ∧
        (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (D.map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk y) (N := HomotopyCategory.mk x)
          (HomotopyCategory.homMk η.toTruncated) ∧
        (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (D'.map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk ((α.app J).app _ y))
          (N := HomotopyCategory.mk ((α.app I).app _ x))
          (HomotopyCategory.homMk η'.toTruncated))
    (β : (Functor.const _).obj E.obj ⟶ D')
    (hβ : ∀ I, SSet.PreservesSmallColimits.{w} (β.app I : E.obj ⟶ D'.obj I))
    {push : (⟨restrictionFamily D', hR'⟩ : SSet.QCat.{u + 1}) ⟶
      TwoCells.timesQCat E ⟨surjectionBase.{u}, hS⟩}
    (hpush : IsRelativeLeftAdjoint (restrictionFamily.proj D') (snd E.obj surjectionBase.{u})
      (ObjectProperty.homMk (restrictionFamilyCone β)) push)
    (hfix : ∀ (L : C ⟶ E) (e' : (⟨restrictionFamily D', hR'⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨restrictionFamily D, hR⟩),
      InfinityCat.Adjunction (ObjectProperty.homMk (restrictionFamilyMap α)) e' →
      e'.hom ≫ restrictionFamily.proj D = restrictionFamily.proj D' →
      AreNaturallyEquivalentOver (snd E.obj surjectionBase.{u})
        (lift (j.hom ≫ L.hom) (restrictionFamily.proj D))
        (restrictionFamilyMap α ≫ push.hom) →
      ∃ b : (surjectionBase.{u} ⊗ E.obj) ⊗ Δ[1] ⟶ E.obj,
        ι₀ ≫ b = lift (snd surjectionBase.{u} E.obj) (fst surjectionBase.{u} E.obj) ≫
          restrictionFamilyCone β ≫ e'.hom ≫ j.hom ≫ L.hom ∧
        ι₁ ≫ b = snd surjectionBase.{u} E.obj ∧
        ∀ d : E.obj _⦋0⦌, IsColimitCocone (lift (𝟙 _) (SSet.const d) ▷ Δ[1] ≫ b) d) :
    ∃ L : C ⟶ E, SSet.PreservesSmallColimits.{w} L.hom ∧
      AreNaturallyEquivalentOver (snd E.obj surjectionBase.{u})
        (lift (j.hom ≫ L.hom) (restrictionFamily.proj D))
        (restrictionFamilyMap α ≫ push.hom) ∧
      ∃ R' : E ⟶ C, Nonempty (InfinityCat.Adjunction L R') ∧ InfinityCat.IsFullyFaithful R'.hom ∧
        SSet.PreservesSmallColimits.{w} R'.hom :=
  have : (E.obj ⊗ surjectionBase.{u}).Quasicategory :=
    (TwoCells.timesQCat E ⟨surjectionBase.{u}, hS⟩).property
  IsFamilyColimit.exists_pullPush_localisation (S := ⟨surjectionBase.{u}, hS⟩)
    (R := ⟨restrictionFamily D, hR⟩) (M := ⟨restrictionFamily D', hR'⟩)
    (p := restrictionFamily.proj D) (j := j) hj hSC hE hSE
    (isCoCartesianFibration_restrictionFamily_proj hD' hl')
    (ObjectProperty.homMk (restrictionFamilyMap α)) (restrictionFamilyMap_proj α)
    (fun _ he => isCoCartesianEdge_restrictionFamilyMap hD hD' α hl hl' hex he)
    (exists_rightAdjoint_fibre_restrictionFamilyMap hD hD' α hα (restrictionFamilyMap_proj α) rfl)
    hpush (exists_preservesSmallColimits_fibre_restrictionFamilyCone hD' β hβ)
    (preservesSmallColimits_fibre_push hD' E.property hpush)
    (fun _ he => isCoCartesianEdge_push hD' E.property hpush he) hfix

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- `ev^*` carries coCartesian edges to coCartesian edges when its components carry universal
arrows for the restrictions to universal arrows, that is, when its exchange maps with the left
adjoints of the restrictions are invertible. -/
theorem isCoCartesianEdge_evaluationPullback
    (hA : ∀ I, Quasicategory ((spreadSheaves X W).obj I))
    (hB : ∀ I, Quasicategory ((sheavesWithTuples X W).obj I))
    (hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨(spreadSheaves X W).obj J, hA J⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(spreadSheaves X W).obj I, hA I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk ((spreadSheaves X W).map f) :
          (⟨(spreadSheaves X W).obj I, hA I⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(spreadSheaves X W).obj J, hA J⟩)))
    (hl' : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨(sheavesWithTuples X W).obj J, hB J⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(sheavesWithTuples X W).obj I, hB I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk ((sheavesWithTuples X W).map f) :
          (⟨(sheavesWithTuples X W).obj I, hB I⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(sheavesWithTuples X W).obj J, hB J⟩)))
    (hex : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J) (y : ((spreadSheaves X W).obj J) _⦋0⦌),
      ∃ (x : ((spreadSheaves X W).obj I) _⦋0⦌) (η : Edge y (((spreadSheaves X W).map f).app _ x))
        (η' : Edge ((Prestack.underlyingPullback
            (restrictToTuple X W (ULift.down J).carrier)).app _ y)
          (((sheavesWithTuples X W).map f).app _ ((Prestack.underlyingPullback
            (restrictToTuple X W (ULift.down I).carrier)).app _ x))),
        η'.edge = (Prestack.underlyingPullback
          (restrictToTuple X W (ULift.down J).carrier)).app _ η.edge ∧
        (SSet.Truncated.mapHomotopyCategory
            ((truncation 2).map ((spreadSheaves X W).map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk y) (N := HomotopyCategory.mk x)
          (HomotopyCategory.homMk η.toTruncated) ∧
        (SSet.Truncated.mapHomotopyCategory
            ((truncation 2).map ((sheavesWithTuples X W).map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk ((Prestack.underlyingPullback
            (restrictToTuple X W (ULift.down J).carrier)).app _ y))
          (N := HomotopyCategory.mk ((Prestack.underlyingPullback
            (restrictToTuple X W (ULift.down I).carrier)).app _ x))
          (HomotopyCategory.homMk η'.toTruncated))
    {e : (restrictionFamily (spreadSheaves X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (restrictionFamily.proj (spreadSheaves X W)) e) :
    IsCoCartesianEdge (restrictionFamily.proj (sheavesWithTuples X W))
      ((evaluationPullback X W).app _ e) :=
  isCoCartesianEdge_restrictionFamilyMap hA hB (evaluationTransformation X W) hl hl' hex he

end LanglandsStatement
