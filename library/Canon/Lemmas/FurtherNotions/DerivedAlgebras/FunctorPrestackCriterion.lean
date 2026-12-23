import Canon.Lemmas.DerivedGeometry.HomotopyGroups.OrdinaryAlgebras
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.LanglandsSpectral.ICN.LegShapes
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FinitePresentationCriterion
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackLaft
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.StagesOfPoints

/-!
# Which functors on commutative algebras are prestacks locally almost of finite type

The prestack `A ↦ F(π₀ A)` of a functor `F` from commutative algebras to sets is locally almost of
finite type exactly when `F` preserves filtered colimits: a filtered colimit of algebras is one of
`0`-truncated animated algebras, and the points over it come from the stages. So the maps out of an
algebra `R` give such a prestack exactly when `R` is of finite presentation.

## Main results

* `FurtherNotions.DerivedAlgebras.exists_isEquivalence_truncated_zero`: commutative algebras are the
  `0`-truncated animated algebras.
* `FurtherNotions.DerivedAlgebras.preservesFilteredColimits_of_functorPrestack`
* `FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_functorPrestack_iff`
* `FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_coyoneda_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open Limits DerivedGeometry DerivedGeometry.animatedAlgebras

attribute [local instance] uliftCategory

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable (k : Type u) [CommRing k]

/-- **Commutative algebras are the `0`-truncated animated algebras.** -/
theorem exists_isEquivalence_truncated_zero :
    ∃ E : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ (truncated (k := k) 0 : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (truncated 0).ι = ofAlgebraFunctor k :=
  exists_isEquivalence_vanishing k

variable {k} {F : CommAlgCat.{u} k ⥤ Type u}

/-- The points of `F` over a filtered colimit of algebras are those of the stages, when the prestack
of `F` preserves filtered colimits of `0`-truncated algebras. -/
theorem isWeakEquivalence_start_of_functorPrestack
    (hF : Prestack.PreservesFilteredColimitsOfTruncated 0 (functorPrestack F)) {J : Type u}
    [SmallCategory J] [IsFiltered J] {G : ULift.{u + 1} J ⥤ CommAlgCat.{u} k} {d : Cocone G}
    (hd : IsColimit d) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (nerveMap (CategoryOfElements.π F))
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ nerveCocone d)) ι₀) := by
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_truncated_zero k
  let χ := LanglandsSpectral.liftShape J
  have hc := ((isColimitCocone_nerveCocone_iff d).2 ⟨hd⟩).iso_comp χ.symm
  have hw := CobordismProgram.isWeakEquivalence_of_sSet
    (hF J _ _ ((hE.isColimitCocone_comp_iff hc.1).2 hc))
  rw [Category.assoc, hE'] at hw
  refine LanglandsSpectral.isWeakEquivalence_start_of_shapeIso χ.inv _ _ ?_
  have h := (Prestack.isWeakEquivalence_fst_iff_pointsAtStart _ _ rfl).2 hw
  have sq := (IsPullback.of_hasPullback (nerveMap (CategoryOfElements.π F))
    (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ χ.inv ▷ Δ[1] ≫ nerveCocone d)).paste_horiz
      (isPullback_elementsInclusion F)
  exact (isWeakEquivalence_fst_iff_of_isPullback sq ι₀).2 h

/-- The ends of an edge of elements over a morphism. -/
theorem exists_eq_of_elements_edge {g y : (nerve F.Elements : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge g y) {A B : CommAlgCat.{u} k} {φ : A ⟶ B}
    (hE : (nerveMap (CategoryOfElements.π F)).app _ E.edge = ComposableArrows.mk₁ φ) :
    ∃ a : F.obj A, g = nerveEquiv.symm (F.elementsMk A a) ∧
      y = nerveEquiv.symm (F.elementsMk B (F.map φ a)) := by
  obtain ⟨⟨A', a⟩, rfl⟩ := nerveEquiv.symm.surjective g
  obtain ⟨⟨B', b⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨ψ, rfl⟩ := nerve.edgeMk_surjective E
  obtain rfl : A' = A := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 1 => z.obj 0) hE
  obtain rfl : B' = B := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 1 => z.obj 1) hE
  obtain rfl : ψ.1 = φ :=
    mk₁_injective ((nerveMap_app_mk₁ (CategoryOfElements.π F) ψ).symm.trans hE)
  exact ⟨a, rfl, congrArg (fun b => nerveEquiv.symm (F.elementsMk B' b)) ψ.2.symm⟩

/-- The paths to a point of `F` over a filtered colimit are eventually trivial. -/
theorem eventuallyTrivial_of_functorPrestack
    (hF : Prestack.PreservesFilteredColimitsOfTruncated 0 (functorPrestack F)) {J : Type u}
    [SmallCategory J] [IsFiltered J] {G : ULift.{u + 1} J ⥤ CommAlgCat.{u} k} {d : Cocone G}
    (hd : IsColimit d) (a : F.obj d.pt) :
    EventuallyTrivial (Eventual.conePointsBase (nerveMap (CategoryOfElements.π F)) (nerveCocone d)
      (nerveEquiv.symm (F.elementsMk d.pt a))) (𝟙 (nerve (ULift.{u + 1} J))) := by
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  let χ := LanglandsSpectral.liftShape J
  have hp : leftFibrations (nerveMap (CategoryOfElements.π F)) :=
    (ClassicalPrestack.ofFunctor F).leftFibrations_pointsProjection
  refine Eventual.eventuallyTrivial_conePointsBase hp (fun A _ s => ?_)
    (isWeakEquivalence_start_of_functorPrestack hF hd) _ (ι₁_nerveCocone d)
  obtain ⟨v, H, h₀, h₁⟩ := exists_homotopy_const_nerve_of_isFiltered A (s ≫ χ.hom)
  refine ⟨χ.inv.app _ v, H ≫ χ.inv, ?_, ?_⟩
  · rw [reassoc_of% h₀, χ.hom_inv_id, Category.comp_id]
  · rw [reassoc_of% h₁, const_comp]

/-- The leg of a cocone of algebras, as an edge. -/
theorem homotopyEdge_nerveCocone {J : Type (u + 1)} [Category.{u} J] {G : J ⥤ CommAlgCat.{u} k}
    (d : Cocone G) (j : J) :
    (homotopyEdge (nerveCocone d) (nerveEquiv.symm j : (nerve J : SSet.{u + 1}) _⦋0⦌)).edge =
      ComposableArrows.mk₁ (d.ι.app j) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp
  rfl

/-- An element over an object is determined. -/
theorem elementsMk_injective {A : CommAlgCat.{u} k} :
    Function.Injective (F.elementsMk A) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- **A functor whose prestack preserves filtered colimits of `0`-truncated algebras preserves
filtered colimits.** -/
theorem preservesFilteredColimits_of_functorPrestack
    (hF : Prestack.PreservesFilteredColimitsOfTruncated 0 (functorPrestack F)) :
    PreservesFilteredColimits F := by
  refine ⟨fun J _ _ => ⟨fun {G} => ⟨fun {d} hd => ?_⟩⟩⟩
  have : (ULift.downFunctor : ULift.{u + 1} J ⥤ J).IsEquivalence :=
    ULift.equivalence.isEquivalence_inverse
  have ht := eventuallyTrivial_of_functorPrestack hF
    ((Functor.Final.isColimitWhiskerEquiv (ULift.downFunctor : ULift.{u + 1} J ⥤ J) d).symm hd)
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun a => ?_) fun i b b' h => ?_⟩
  · obtain ⟨v, g, E, hE⟩ := exists_edge_of_eventuallyTrivial (ht a)
      (nerveEquiv.symm ⟨IsFiltered.nonempty.some⟩)
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨b, -, hb⟩ := exists_eq_of_elements_edge E (hE.trans (homotopyEdge_nerveCocone _ j))
    exact ⟨j.down, b, elementsMk_injective (nerveEquiv.symm.injective hb)⟩
  · have hψ : ∀ c : F.obj (G.obj i), F.map (d.ι.app i) c = F.map (d.ι.app i) b →
        ∃ E : SSet.Edge (nerveEquiv.symm (F.elementsMk (G.obj i) c))
          (nerveEquiv.symm (F.elementsMk d.pt (F.map (d.ι.app i) b))),
          (nerveMap (CategoryOfElements.π F)).app _ E.edge = ComposableArrows.mk₁ (d.ι.app i) :=
      fun c hc => by
        let ψ : F.elementsMk (G.obj i) c ⟶ F.elementsMk d.pt (F.map (d.ι.app i) b) :=
          CategoryOfElements.homMk _ _ (d.ι.app i) hc
        exact ⟨nerve.edgeMk ψ, nerveMap_app_mk₁ (CategoryOfElements.π F) ψ⟩
    obtain ⟨E, hE⟩ := hψ b rfl
    obtain ⟨E', hE'⟩ := hψ b' h.symm
    have hleg := homotopyEdge_nerveCocone (d.whisker (ULift.downFunctor : ULift.{u + 1} J ⥤ J)) ⟨i⟩
    obtain ⟨v, e, c, a, a', ha, ha'⟩ := exists_edges_of_eventuallyTrivial
      (ReducedPoints.isDiscreteLeftFibration_ofFunctor F) (ht _) E (hE.trans hleg.symm)
      E' (hE'.trans hleg.symm)
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    rw [ι₀_nerveCocone] at ha ha'
    have hf := nerveMap_app_mk₁ ((ULift.downFunctor : ULift.{u + 1} J ⥤ J) ⋙ G) f
    obtain ⟨x, hx, rfl⟩ := exists_eq_of_elements_edge a (ha.trans hf)
    obtain ⟨x', hx', hc⟩ := exists_eq_of_elements_edge a' (ha'.trans hf)
    obtain rfl := elementsMk_injective (nerveEquiv.symm.injective hx)
    obtain rfl := elementsMk_injective (nerveEquiv.symm.injective hx')
    exact ⟨_, _, elementsMk_injective (nerveEquiv.symm.injective hc)⟩

/-- **The prestack of a functor is locally almost of finite type exactly when the functor preserves
filtered colimits.** -/
theorem isLocallyAlmostOfFiniteType_functorPrestack_iff (F : CommAlgCat.{u} k ⥤ Type u) :
    Prestack.IsLocallyAlmostOfFiniteType (functorPrestack F) ↔ PreservesFilteredColimits F :=
  ⟨fun h => preservesFilteredColimits_of_functorPrestack (h.2 0),
    fun _ => isLocallyAlmostOfFiniteType_functorPrestack F⟩

/-- **The maps out of an algebra give a prestack locally almost of finite type exactly when the
algebra is of finite presentation.** -/
theorem isLocallyAlmostOfFiniteType_coyoneda_iff (R : CommAlgCat.{u} k) :
    Prestack.IsLocallyAlmostOfFiniteType (functorPrestack (coyoneda.obj (op R))) ↔
      Algebra.FinitePresentation k R :=
  (isLocallyAlmostOfFiniteType_functorPrestack_iff _).trans
    ⟨fun _ => finitePresentation_of_preservesFilteredColimits R,
      fun _ => preservesFilteredColimits_coyoneda R⟩

end FurtherNotions.DerivedAlgebras

end
