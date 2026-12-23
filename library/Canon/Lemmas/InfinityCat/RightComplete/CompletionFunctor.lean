import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.RightComplete.CompletionTStructure
import Canon.Lemmas.InfinityCat.RightComplete.CoverFunctor
import Canon.Lemmas.InfinityCat.Stable.ExactCriterion
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder

/-!
# Exactness of the functor to the right completion

The functor that sends an object to the tower of its covers is unique, exact and t-exact, and an
equivalence between the connective parts.

See more: Lurie, *Higher algebra*, Proposition 1.2.1.17.

## Main results

* `InfinityCat.IsCoverFunctor.areNaturallyEquivalent_of_isCoverFunctor`: uniqueness.
* `InfinityCat.IsCoverFunctor.isRightExact`, `InfinityCat.IsCoverFunctor.isTExact`,
  `InfinityCat.IsCoverFunctor.isEquivalenceBetween`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- A square of diagrams is a pullback square if its values are. -/
theorem isPullbackSquare_of_evalAt {K : SSet.{u}} [Quasicategory C]
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C}
    (hz : ∀ k, IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ SSet.evalAt C k))
      ((unitSquareTriangle 1 0).map (z ≫ SSet.evalAt C k))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) :=
  (isPullbackSquare_iff_isFinalCone z).2 (isFinalCone_of_evalAt fun k => by
    have := (isPullbackSquare_iff_isFinalCone _).1 (hz k)
    rwa [← Category.assoc] at this)

variable {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

namespace IsCoverFunctor

variable {F : C ⟶ (rightCompletion C P Q : SSet.{u})} (hF : IsCoverFunctor P Q F)
include hF

/-- The functor to the right completion is the coreflection of the constant towers. -/
theorem areNaturallyEquivalent
    {T : (ihom (nerve (ULift.{u} ℤ))).obj C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u})}
    (hT : IsCoreflector T) : AreNaturallyEquivalent (F ≫ (rightCompletion C P Q).ι)
      (constFunctor _ _ ≫ T ≫ (fullSubcomplex _ (connectiveTowers P)).ι) := by
  have := h.isStableCategory.quasicategory
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := isCoverFunctor_iff.1 hF
  let a : C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u}) :=
    Subcomplex.lift (F ≫ (rightCompletion C P Q).ι) (range_le_fullSubcomplex _ fun x =>
      truncationTowers_subset h ((vertex_mem_fullSubcomplex_iff _).1 (F.app _ x).2))
  have ha : a ≫ (fullSubcomplex _ (connectiveTowers P)).ι = F ≫ (rightCompletion C P Q).ι :=
    Subcomplex.lift_ι _ _
  have := (hT.areNaturallyEquivalent_of_coreflection a θ (hθ₀.trans ha.symm) fun x =>
    isCoreflectionArrow_of_evalAt (connectiveFrom_subset_of_edge h) fun k =>
      (hθ x k).isCoreflectionArrow h).comp_right (fullSubcomplex _ (connectiveTowers P)).ι
  rwa [ha, ← Category.assoc ι₁, hθ₁, Category.assoc] at this

/-- **Any two functors to the right completion** that send each object to the tower of its covers
are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isCoverFunctor {G : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hG : IsCoverFunctor P Q G) : AreNaturallyEquivalent F G := by
  have := h.isStableCategory.quasicategory
  obtain ⟨T, hT⟩ := exists_isCoreflector_connectiveTowers h
  exact areNaturallyEquivalent_of_comp_ι
    ((hF.areNaturallyEquivalent h hT).trans (hG.areNaturallyEquivalent h hT).symm)

/-- **The functor to the right completion is exact.** -/
theorem isRightExact : SSet.IsRightExact F := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  have hD := isStableCategory_rightCompletion h
  have := hD.quasicategory
  have : Quasicategory (fullSubcomplex _ (connectiveTowers P) : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  obtain ⟨T, hT⟩ := exists_isCoreflector_connectiveTowers h
  refine isRightExact_of_map_pullbackSquares hC hD F (fun z hz => isStronglyInitial_of_isHomInitial
    ((isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app
      (isZeroVertex_of_evalAt fun k => ?_)).1) fun w hw => ?_
  · obtain ⟨e, he⟩ := hF.exists_edge z k
    have := (CoreKan.isInvertibleEdge_iff_isIso _).1 (he.isInvertibleEdge h
      ((FurtherTheory.isTStructure_degree h _).zero_mem hz))
    exact isZeroVertex_of_iso (@asIso _ _ _ _ _ this).symm hz
  · refine (isFullInclusion_fullMap_id (truncationTowers_subset h)).isPullbackSquare_of_comp ?_
    refine AreNaturallyEquivalent.isPullbackSquare (areNaturallyEquivalent_of_comp_ι ?_)
      (hT.isPullbackSquare_comp (w ≫ constFunctor _ _) (isPullbackSquare_of_evalAt fun k => ?_))
    · exact (congrArg (AreNaturallyEquivalent · _) ((Category.assoc _ _ _).trans
        ((congrArg ((w ≫ F) ≫ ·) ((fullMap_ι _ _).trans (Category.comp_id _))).trans
          (Category.assoc _ _ _)))).mpr ((hF.areNaturallyEquivalent h hT).comp_left w)
    · rwa [Category.assoc, constFunctor_comp_evalAt, Category.comp_id]

/-- **The functor to the right completion is t-exact.** -/
theorem isTExact : IsTExact F P Q (termMembers P Q P) (termMembers P Q Q) := by
  refine ⟨fun x hx k => ?_, fun x hx k => ?_⟩
  · obtain ⟨e, he⟩ := hF.exists_edge x k
    have hx₀ := (mem_connectiveFrom_zero_iff h.connective_of_iso rfl).2 hx
    rcases le_total (nerveEquiv k).down 0 with hk | hk
    · exact (mem_connectiveFrom_zero_iff h.connective_of_iso rfl).1
        (SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_nonneg.2 hk)
          ((isTruncationEdge_iff_bijective h _ e).1 he).1)
    · have := h.isStableCategory.quasicategory
      have := (CoreKan.isInvertibleEdge_iff_isIso _).1 (he.isInvertibleEdge h
        (SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_nonpos.2 hk) hx₀))
      exact h.connective_of_iso ⟨(@asIso _ _ _ _ _ this).symm⟩ hx
  · obtain ⟨e, he⟩ := hF.exists_edge x k
    exact (mem_connectiveFrom_zero_iff h.coconnective_of_iso rfl).1 (he.mem_coconnectiveUpTo h
      ((mem_connectiveFrom_zero_iff h.coconnective_of_iso rfl).2 hx))

omit hF in
/-- The capped tower of a truncation tower is the tower of the covers of its term at zero. -/
theorem areNaturallyEquivalent_capTo
    {T : (ihom (nerve (ULift.{u} ℤ))).obj C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u})}
    (hT : IsCoreflector T) :
    AreNaturallyEquivalent ((rightCompletion C P Q).ι ≫ ι₀ ≫ reindexTransformation C capTo)
      ((rightCompletion C P Q).ι ≫ SSet.evalAt C (nerveEquiv.symm (ULift.up 0)) ≫ constFunctor _ _ ≫
        T ≫ (fullSubcomplex _ (connectiveTowers P)).ι) := by
  have := h.isStableCategory.quasicategory
  let α : capIntegers.{u} ⟶ (Functor.const _).obj (ULift.up 0) :=
    { app k := homOfLE (ULift.down_le.1 (min_le_right k.down 0)) }
  let a : (rightCompletion C P Q : SSet.{u}) ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u}) :=
    Subcomplex.lift ((rightCompletion C P Q).ι ≫ ι₀ ≫ reindexTransformation C capTo)
      (range_le_fullSubcomplex _ fun x => truncationTowers_subset h
        (capped_mem_truncationTowers h ((vertex_mem_fullSubcomplex_iff _).1 x.2)))
  have ha : a ≫ (fullSubcomplex _ (connectiveTowers P)).ι =
    (rightCompletion C P Q).ι ≫ ι₀ ≫ reindexTransformation C capTo := Subcomplex.lift_ι _ _
  have := hT.areNaturallyEquivalent_of_coreflection a
    ((rightCompletion C P Q).ι ▷ Δ[1] ≫ reindexTransformation C α) (by
      rw [ha, ι₀_comp_assoc, ι₀_reindexTransformation, ι₀_reindexTransformation]) fun x =>
    isCoreflectionArrow_of_evalAt (connectiveFrom_subset_of_edge h) fun k =>
      IsTruncationEdge.isCoreflectionArrow h ?_
  · have := this.comp_right (fullSubcomplex _ (connectiveTowers P)).ι
    rwa [ha, ← Category.assoc ι₁, ι₁_comp_assoc, ι₁_reindexTransformation,
      pre_nerveMap_const] at this
  · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    rw [lift_whiskerRight_assoc, const_comp, reindexTransformation_component]
    refine isTruncationEdge_of_mem h ((vertex_mem_fullSubcomplex_iff _).1 x.2) _
      (min_le_left _ 0) ?_
    rcases le_total k.down 0 with hk | hk
    · exact .inl (min_eq_left hk)
    · exact .inr (ULift.ext _ _ (min_eq_right hk))

/-- **The functor to the right completion is an equivalence of the connective parts.** -/
theorem isEquivalenceBetween : IsEquivalenceBetween F P (termMembers P Q P) := by
  have := h.isStableCategory.quasicategory
  let D : SSet.{u} := rightCompletion C P Q
  have : Quasicategory D := quasicategory_fullSubcomplex _
  have : Quasicategory (fullSubcomplex D (termMembers P Q P) : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  obtain ⟨T, hT⟩ := exists_isCoreflector_connectiveTowers h
  let v : (nerve (ULift.{u} ℤ)) _⦋0⦌ := nerveEquiv.symm (ULift.up 0)
  let m : (fullSubcomplex D (termMembers P Q P) : SSet.{u}) ⟶ (ihom (nerve (ULift.{u} ℤ))).obj C :=
    (fullSubcomplex D (termMembers P Q P)).ι ≫ (rightCompletion C P Q).ι
  have hm : ∀ x, m.app _ x ∈ truncationTowers P Q := fun x =>
    (vertex_mem_fullSubcomplex_iff _).1 x.1.2
  have hmP : ∀ x k, (SSet.evalAt C k).app _ (m.app _ x) ∈ P := fun x =>
    (vertex_mem_fullSubcomplex_iff (P := termMembers P Q P) x.1).1 x.2
  let G : (fullSubcomplex C P : SSet.{u}) ⟶ (fullSubcomplex D (termMembers P Q P) : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex C P).ι ≫ F) (range_le_fullSubcomplex _ fun x =>
      (hF.isTExact h).1 _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hG : G ≫ (fullSubcomplex D (termMembers P Q P)).ι = (fullSubcomplex C P).ι ≫ F :=
    Subcomplex.lift_ι _ _
  let E : (fullSubcomplex D (termMembers P Q P) : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u}) :=
    Subcomplex.lift (m ≫ SSet.evalAt C v) (range_le_fullSubcomplex _ fun x => hmP x v)
  have hE : E ≫ (fullSubcomplex C P).ι = m ≫ SSet.evalAt C v := Subcomplex.lift_ι _ _
  refine ⟨G, hG, quasicategory_fullSubcomplex _, inferInstance, E,
    areNaturallyEquivalent_of_comp_ι ?_, areNaturallyEquivalent_of_comp_ι ?_⟩
  · obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := isCoverFunctor_iff.1 hF
    have h₀ : ι₀ ≫ (fullSubcomplex C P).ι ▷ Δ[1] ≫ θ ≫ SSet.evalAt C v =
        (G ≫ E) ≫ (fullSubcomplex C P).ι := by
      rw [ι₀_comp_assoc, reassoc_of% hθ₀, Category.assoc]
      exact (congrArg (· ≫ (rightCompletion C P Q).ι ≫ SSet.evalAt C v) hG).symm.trans
        (congrArg (G ≫ ·) hE).symm
    have h₁ : ι₁ ≫ (fullSubcomplex C P).ι ▷ Δ[1] ≫ θ ≫ SSet.evalAt C v =
        𝟙 _ ≫ (fullSubcomplex C P).ι := by
      rw [ι₁_comp_assoc, reassoc_of% hθ₁, constFunctor_comp_evalAt, Category.id_comp]
      exact Category.comp_id _
    refine AreNaturallyEquivalent.symm ⟨_, h₀, h₁, fun x => isInvertibleEdge_of_edge_eq
      (f := MapEdge.component _ h₀ h₁ x) rfl (IsTruncationEdge.isInvertibleEdge h (k := 0)
        ((congrArg (IsTruncationEdge C P Q 0) ?_).mpr (hθ x.1 v))
        ((mem_connectiveFrom_zero_iff h.connective_of_iso neg_zero).2
          ((vertex_mem_fullSubcomplex_iff _).1 x.2)))⟩
    refine (Equiv.symm_apply_apply _ _).trans ?_
    rw [lift_whiskerRight_assoc, const_comp, Category.assoc]
    rfl
  · refine areNaturallyEquivalent_of_comp_ι ?_
    have e : AreNaturallyEquivalent (m ≫ ι₀ ≫ reindexTransformation C capTo) m := by
      refine ⟨m ▷ Δ[1] ≫ reindexTransformation C capTo, ι₀_comp_assoc _ _,
        (ι₁_comp_assoc _ _).trans ((congrArg (m ≫ ·) (ι₁_reindexTransformation_id _)).trans
          (Category.comp_id _)), fun x => isInvertibleEdge_of_edge_eq ?_
            (isInvertibleEdge_capTo h (hm x) (hmP x))⟩
      exact congrArg SSet.yonedaEquiv ((lift_whiskerRight_assoc _ _ _ _).trans
        (congrArg (fun c => lift c _ ≫ _) (const_comp _ _))).symm
    have := (((hF.areNaturallyEquivalent h hT).comp_left (m ≫ SSet.evalAt C v)).trans
      ((areNaturallyEquivalent_capTo h hT).comp_left
        (fullSubcomplex D (termMembers P Q P)).ι).symm).trans e
    have hEG : (E ≫ G) ≫ (fullSubcomplex D (termMembers P Q P)).ι = (m ≫ SSet.evalAt C v) ≫ F := by
      rw [Category.assoc, hG, ← hE, Category.assoc]
    exact (congrArg₂ AreNaturallyEquivalent
      ((congrArg (· ≫ (rightCompletion C P Q).ι) hEG).trans (Category.assoc _ _ _))
      (congrArg (· ≫ (rightCompletion C P Q).ι) (Category.id_comp _))).mpr this

end IsCoverFunctor

end InfinityCat
