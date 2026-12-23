import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionLocality
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallTotalModel
import Canon.Lemmas.LanglandsStatement.Whittaker.TwistedCohomologySmall

/-!
# The twisted cohomology on a de Rham prestack

Sheaves on the de Rham prestack of a prestack in groupoids descend to the points on the
resolutions of algebras of finite type as soon as the paths of points over the indices of reduced
algebras are contractible.  These points form a small diagram up to equivalence when the groupoid
of points over each algebra is essentially small.  So the twisted cohomology exists there.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_small_descends_deRham`: descent to a small diagram.
* `LanglandsStatement.exists_isTwistedCohomology_deRham`: the twisted cohomology.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The points over one algebra have a small model when their groupoid is essentially small. -/
theorem hasSmallFillers_and_classes_fibre (N : ClassicalPrestack k)
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (s : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    HasSmallFillers.{u} (InfinityCat.fibre N.pointsProjection s : SSet.{u + 1}) ∧
      ∃ T : Set ((InfinityCat.fibre N.pointsProjection s : SSet.{u + 1}) _⦋0⦌), Small.{u} T ∧
        ∀ x, ∃ t ∈ T, ∃ e : Edge t x, IsInvertibleEdge e := by
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective s
  have := hN R
  obtain ⟨N₀, _, hN₀, g, hg⟩ := exists_small_isEquivalence_nerve (N.p.Fiber R)
  let e := (isPullback_fibre_point N.pointsProjection (nerveEquiv.symm R)).isoIsPullback _ _
    (isPullback_fibre N R)
  have := quasicategory_of_iso e.symm
  exact hasSmallFillers_and_classes_of_isEquivalence hN₀
    (IsEquivalence.comp hg (isEquivalence_of_isIso e.inv))

/-- **Sheaves on a de Rham prestack descend to a small diagram of points.** -/
theorem exists_small_descends_deRham [IsNoetherianRing k] (N : ClassicalPrestack k)
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
      N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
    (hq : IsCoCartesianFibration (moduleOneProj k)) :
    ∃ (C : SSet.{u + 1}) (_ : Quasicategory C), (∀ d, Small.{u} (C.obj d)) ∧
      ∃ s : C ⟶ (Prestack.dgPoints N.deRham : SSet.{u + 1}),
        MarkedPair.Descends (moduleOneProj k) (Prestack.dgPoints.algebra N.deRham) s := by
  have := quasicategory_dgAlgebra k
  let wX : (Prestack.dgPoints N.deRham : SSet.{u + 1}) ⟶ DGAlgebra k :=
    Prestack.dgPoints.algebra N.deRham
  have hW := ((Prestack.isPullback_dgPoints N.deRham).paste_horiz
    (isPullback_fibreProduct N.pointsProjection (animatedAlgebras.reducedPiZero k))).flip
  have hp := N.leftFibrations_pointsProjection
  let a := pullback.fst wX (RanContractible.resolutionPoints k)
  have ha : MarkedPair.Descends (moduleOneProj k) wX a :=
    MarkedPair.descends_of_isLocalAlong hq wX a fun V hV =>
      ReducedPoints.isLocalAlong_resolutionPoints hp (𝟙 _)
        (by rw [Category.comp_id]; exact hW) ReducedPoints.isCofinal_sliceToIndex
        (fun S y hy => by
          rw [Category.comp_id]
          exact hpath S y hy) hV
  have sq := (IsPullback.of_hasPullback wX (RanContractible.resolutionPoints k)).flip.paste_vert hW
  have hP : IsCoCartesianFibration (pullback.snd wX (RanContractible.resolutionPoints k)) :=
    (SSet.leftFibrations.isCoCartesianFibration hp).of_isPullback sq.flip
  have hfib : ∀ b, HasSmallFillers.{u}
      (InfinityCat.fibre (pullback.snd wX (RanContractible.resolutionPoints k)) b : SSet.{u + 1}) ∧
      ∃ T : Set ((InfinityCat.fibre (pullback.snd wX (RanContractible.resolutionPoints k)) b :
          SSet.{u + 1}) _⦋0⦌), Small.{u} T ∧
        ∀ x, ∃ t ∈ T, ∃ e : Edge t x, IsInvertibleEdge e := fun b => by
    let e := fibreIsoOfIsPullback sq.flip b
    obtain ⟨hs, T, hT, hTx⟩ := hasSmallFillers_and_classes_fibre N hN _
    refine ⟨HasSmallFillers.of_iso e hs, (fun t => e.inv.app _ t) '' T, small_image _ _,
      fun x => ?_⟩
    obtain ⟨t, ht, f, hf⟩ := hTx (e.hom.app _ x)
    have hx : e.inv.app _ (e.hom.app _ x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id _) x
    exact ⟨_, ⟨t, ht, rfl⟩, hx ▸ ⟨f.map e.inv, hf.map e.inv⟩⟩
  obtain ⟨C, hC, hsmall, i, hi⟩ :=
    hP.exists_small_isEquivalence (fun b => (hfib b).1) fun b => (hfib b).2
  exact ⟨C, hC, hsmall, i ≫ a, ha.comp (MarkedPair.descends_of_isEquivalence hq _ hi)⟩

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The twisted cohomology exists on the de Rham prestack of a prestack in groupoids** with
essentially small groupoids of points and contractible paths over the indices of reduced
algebras. -/
theorem exists_isTwistedCohomology_deRham [IsNoetherianRing k] [Quasicategory (DGAlgebra k)] {X : SSet.{u + 1}}
    (N : ClassicalPrestack k)
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
      N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
    (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (hfib : ∀ v, HasSmallFillers.{u} (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}))
    (hpt : IsStableCategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}))
    (hpres : ∀ h : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}),
      @IsPresentable.{u} (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) h)
    (hπ : PreservesSmallColimits.{u} (Prestack.underlyingPullback (Prestack.toPoint N.deRham)))
    (Q : X ⟶ Prestack.QCoh N.deRham)
    (x : (Prestack.QCoh N.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ c, IsTwistedCohomology Q x n c := by
  obtain ⟨C, _, hC, s, hs⟩ := N.exists_small_descends_deRham hN hpath
    (hM.1.of_isPullback isPullback_moduleOneProj)
  exact exists_isTwistedCohomology_of_descends hM hfib hC s hs hpt hpres hπ Q x n

end LanglandsStatement

end
