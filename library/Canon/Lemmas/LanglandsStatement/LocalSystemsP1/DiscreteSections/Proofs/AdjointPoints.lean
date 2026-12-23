import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.DerivedGeometry.Proofs.InitialPointFibres
import Canon.Lemmas.InfinityCat.ColimitSkeleta.GluingNatural
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.QuotientPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TrivialTorsorPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalSections
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.QuotientComponentsLocal

/-!
# The points of the adjoint quotient stack over ordinary algebras

The stack quotient of the Lie algebra of `G` maps to `BG` so that over every ordinary algebra `R`
the action groupoid of `G(R)` on the Lie algebra is the union of components over the trivial
torsor.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_projection_adjointPoints`
* `LanglandsStatement.ProjectiveLine.isWeakEquivalence_liftFull_smallVectors`
-/

universe v u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.CatTransfer DerivedGeometry
open DerivedGeometry.DeRhamLine.LinePoint
open HigherCat (liftFull restrictFull reached)

noncomputable section

namespace HigherCat

/-- **A fully faithful functor into a groupoid whose nerve is a union of components** is one too,
onto what it reaches. -/
theorem isWeakEquivalence_liftFull_nerveMap_comp_of_liftFull {C D : Type u} [Category.{v} C]
    [Groupoid.{v} D] (Φ : C ⥤ D) [Φ.Full] [Φ.Faithful] {Y : SSet.{max u v}} [SSet.KanComplex Y]
    {g : nerve D ⟶ Y} (hg : IsWeakEquivalence (liftFull g (app_mem_reached g))) :
    IsWeakEquivalence (liftFull (nerveMap Φ ≫ g) (app_mem_reached (nerveMap Φ ≫ g))) := by
  let S := reached g
  let Y' : SSet.{max u v} := InfinityCat.fullSubcomplex Y S
  let i : Y' ⟶ Y := (InfinityCat.fullSubcomplex Y S).ι
  have : SSet.KanComplex Y' := InfinityCat.kanComplex_fullSubcomplex (X := Y) S
  let g' : nerve D ⟶ Y' := liftFull g (app_mem_reached g)
  let m' := nerveMap Φ ≫ g'
  let m := nerveMap Φ ≫ g
  have hm : m' ≫ i = m :=
    (Category.assoc _ _ _).trans (congrArg (nerveMap Φ ≫ ·) (SSet.Subcomplex.lift_ι _ _))
  have hmv : ∀ a : (nerve C) _⦋0⦌, i.app _ (m'.app _ a) = m.app _ a := fun a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hm _) a
  have hi : ∀ x : Y' _⦋0⦌, x ∈ reached m' ↔ i.app _ x ∈ reached m := fun x => by
    refine exists_congr fun a => ⟨fun h => ?_, fun h => ?_⟩
    · exact (congrArg SSet.π₀.mk (hmv a)).symm.trans ((SSet.mapπ₀_mk i _).symm.trans
        ((congrArg (SSet.mapπ₀ i) h).trans (SSet.mapπ₀_mk i _)))
    · exact π₀_mk_eq_of_fullSubcomplex ((congrArg SSet.π₀.mk (hmv a)).trans h)
  let j : (InfinityCat.fullSubcomplex Y' (reached m') : SSet.{max u v}) ⟶
      InfinityCat.fullSubcomplex Y (reached m) := restrictFull i fun x hx => (hi x).1 hx
  have hS : ∀ a : (InfinityCat.fullSubcomplex Y (reached m) : SSet.{max u v}) _⦋0⦌,
      ((InfinityCat.fullSubcomplex Y (reached m)).ι).app _ a ∈ S := fun a => by
    obtain ⟨b, hb⟩ := (vertex_mem_fullSubcomplex_iff _).1 a.2
    exact ⟨(nerveMap Φ).app _ b, hb⟩
  let l : (InfinityCat.fullSubcomplex Y (reached m) : SSet.{max u v}) ⟶ Y' :=
    liftFull (InfinityCat.fullSubcomplex Y (reached m)).ι hS
  have hl : l ≫ i = (InfinityCat.fullSubcomplex Y (reached m)).ι := SSet.Subcomplex.lift_ι _ _
  let ji : (InfinityCat.fullSubcomplex Y (reached m) : SSet.{max u v}) ⟶
      InfinityCat.fullSubcomplex Y' (reached m') :=
    liftFull l fun a => (hi _).2 (Set.mem_of_eq_of_mem
      (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) a :)
      ((vertex_mem_fullSubcomplex_iff _).1 a.2))
  have hj : IsIso j := ⟨ji, (cancel_mono (InfinityCat.fullSubcomplex Y' (reached m')).ι).1
      ((cancel_mono i).1 (by simp [j, ji, l, i, restrictFull_ι])),
    (cancel_mono (InfinityCat.fullSubcomplex Y (reached m)).ι).1 (by
      simp [j, ji, l, i, restrictFull_ι])⟩
  refine (congrArg IsWeakEquivalence ?_).mp
    ((isWeakEquivalence_liftFull_reached_nerveMap_comp Φ hg).comp (isWeakEquivalence_of_isIso j))
  refine (cancel_mono (InfinityCat.fullSubcomplex Y (reached m)).ι).1 ?_
  rw [Category.assoc, restrictFull_ι, SSet.Subcomplex.lift_ι, ← Category.assoc,
    SSet.Subcomplex.lift_ι, hm]

end HigherCat

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] algebraRatOf

/-- **The action groupoid over an ordinary algebra** is the components of the quotient stack over
the trivial torsor. -/
theorem exists_projection_adjointPoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG : Prestack k} {Q : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ BG.obj} {η' : (adjointQuotient k H).animatedPoints ⟶ Q}
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R))) :
    ∃ F : Q ⟶ BG.obj, ∀ R : CommAlgCat.{u} k,
      HigherCat.IsWeakEquivalence
          (liftFull (pointsFamily R (adjointActedFunctor k H) η') (HigherCat.app_mem_reached _)) ∧
        ∀ x, x ∈ reached (pointsFamily R (adjointActedFunctor k H) η') ↔
          (overFibreMap F _).app _ x ∈
            reached (pointsFamily R (ActedFunctor.point (affineGroupFunctor k H)) η) := by
  have := animatedAlgebras.quasicategory k
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have hBG : leftFibrations BG.obj.hom := BG.property
  have : Quasicategory BG.obj.left := by
    have := hBG.innerFibration
    exact quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨W, φ, e, η'', hφ, he, hη'', hfac, heq⟩ := exists_quotientModel η η' hη.2.1 hη'
  obtain ⟨ηc, u, hc, hu, huq⟩ := exists_isEquivalenceOver_spec_quotientFibre η η'' φ hfac hη.2.1
    hη'' hφ hk (fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV
      (leftFibrations_sliceEnd _)) hloop (isInitialTautologicalPoint k H)
    (Prestack.isDerivedStack_spec hT _)
  let σ := sliceEnd (torsorVertex H η)
  let WE := Over.mk (pullback.snd φ.left σ ≫ σ ≫ BG.obj.hom)
  have hWE : leftFibrations WE.hom :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hφ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _) hBG)
  have : Quasicategory (pullback φ.left σ : SSet.{u + 1}) := by
    have := hWE.innerFibration
    exact quasicategory_of_innerFibration WE.hom
  let a := (lieAlgebraFunctor k H).elementsMk _ (tautologicalPoint k H)
  have hq₀ : IsStronglyInitial ((quotientFibreMap η η'' φ hfac).left.app (op ⦋0⦌)
      (ComposableArrows.mk₀ a)) := by
    obtain ⟨K, K₀, K₁, -, hK⟩ := huq.exists_invertibleTransformation
    have : Quasicategory (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (lieCoordinateRing k H)))).obj.left := by
      have := (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (lieCoordinateRing k H)))).property.innerFibration
      exact quasicategory_of_innerFibration (Prestack.Spec _).obj.hom
    have h₀ : IsStronglyInitial ((ηc ≫ u).left.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) :=
      hu.isEquivalence.isStronglyInitial_app (x := ηc.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a))
        ((congrArg IsStronglyInitial hc).mpr (AffineOpenPoints.isStronglyInitial_identityPoint _))
    obtain ⟨I⟩ := (InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (f' := MapEdge.component K K₀ K₁ (ComposableArrows.mk₀ a)) rfl
      (hK (ComposableArrows.mk₀ a))).nonempty_invStruct
    have : Quasicategory WE.left := inferInstanceAs (Quasicategory (pullback φ.left σ))
    exact h₀.of_invStruct I
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη hloop
  refine ⟨e ≫ φ, fun R => ?_⟩
  obtain ⟨hw, hmem⟩ := isWeakEquivalence_liftFull_quotientPoints η η'' φ hfac R hBG hφ hk
    (ClassicalPrestack.isWeakEquivalence_fibre_of_isInitial _ hWE _
      (isInitialTautologicalPoint k H) hq₀ R)
    (TorsorValues.isWeakEquivalence_liftFull_trivialTorsors η hψ hψη R)
  let v := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
  have hQ : leftFibrations Q.hom := hη'.1
  have := kanComplex_fibre_of_leftFibration hQ v
  have := kanComplex_fibre_of_leftFibration hη''.1 v
  let A := adjointActedFunctor k H
  let g' := pointsFamily R A η'
  let g'' := pointsFamily R A η''
  let er := overFibreMap e v
  have her : HigherCat.IsWeakEquivalence er := by
    obtain ⟨-, r, hr, h₁, h₂⟩ := he
    obtain ⟨Φ, Φ₀, Φ₁, hΦ, -⟩ := h₁.exists_invertibleTransformation
    obtain ⟨Ψ, Ψ₀, Ψ₁, hΨ, -⟩ :=
      (areNaturallyEquivalentOver_symm hη''.1.isCoCartesianFibration h₂
        ).exists_invertibleTransformation
    exact isWeakEquivalence_fibre_of_homotopyInverse e.left (Over.w e) r hr Φ Φ₀ Φ₁
      (by rw [hΦ, Category.id_comp]) Ψ Ψ₀ Ψ₁ (by rw [hΨ, Category.id_comp]) v
  obtain ⟨K, K₀, K₁, hK, -⟩ := heq.exists_invertibleTransformation
  let K' : nerve (ActedFunctor.PointsOver A R) ⊗ Δ[1] ⟶
      pullback W.hom (SSet.const (X := Δ[0]) v) :=
    pullback.lift ((nerveMap (ActedFunctor.PointsOver.incl A R) ▷ Δ[1]) ≫ K)
      (SSet.stdSimplex.isTerminalObj₀.from _) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hK).trans
          ((whiskerRight_fst_assoc _ _ _).trans ?_))
        refine Eq.trans ?_ (SSet.comp_const _ _).symm
        refine (congrArg (fun f => fst _ _ ≫ nerveMap (ActedFunctor.PointsOver.incl A R) ≫ f)
          (Over.w (η' ≫ e))).trans ?_
        refine (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (nerveMap_incl_forget R A))).trans ?_
        exact SSet.comp_const _ _)
  have h₀ : SSet.ι₀ ≫ K' = g' ≫ er := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ((Category.assoc _ _ _).trans (congrArg (SSet.ι₀ ≫ ·)
      (pullback.lift_fst _ _ _))).trans (((SSet.ι₀_comp_assoc _ _).trans
        (congrArg (_ ≫ ·) K₀)).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (g' ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst_assoc _ _ _ _))).symm
  have h₁ : SSet.ι₁ ≫ K' = g'' := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ((Category.assoc _ _ _).trans (congrArg (SSet.ι₁ ≫ ·)
      (pullback.lift_fst _ _ _))).trans (((SSet.ι₁_comp_assoc _ _).trans
        (congrArg (_ ≫ ·) K₁)).trans ?_)
    exact (pullback.lift_fst _ _ _).symm
  have hr : reached (g' ≫ er) = reached g'' := HigherCat.reached_eq_of_homotopy K' h₀ h₁
  have hpre : ∀ x, x ∈ reached g' ↔ er.app _ x ∈ reached g'' := fun x =>
    (Set.ext_iff.1 (HigherCat.reached_eq_preimage her g') x).trans (Set.ext_iff.1 hr _)
  refine ⟨?_, fun x => (hpre x).trans ((hmem _).trans (Iff.of_eq ?_))⟩
  · have hmem' : ∀ a, (g' ≫ er).app _ a ∈ reached g'' := fun a =>
      hr ▸ HigherCat.app_mem_reached (g' ≫ er) a
    have h := (HigherCat.isWeakEquivalence_liftFull_iff_of_homotopy hmem'
      (HigherCat.app_mem_reached g'') K' h₀ h₁).2 hw
    have hres : HigherCat.IsWeakEquivalence
        (restrictFull (S := reached g') (T := reached g'') er fun x hx => (hpre x).1 hx) :=
      HigherCat.isWeakEquivalence_restrictFull_preimage her (HigherCat.reached_closed g'') hpre
    refine hres.of_comp_right ((congrArg HigherCat.IsWeakEquivalence ?_).mp h)
    refine (cancel_mono (InfinityCat.fullSubcomplex _ (reached g'')).ι).1 ?_
    rw [Category.assoc, HigherCat.restrictFull_ι, SSet.Subcomplex.lift_ι,
      ← Category.assoc, SSet.Subcomplex.lift_ι]
  · rw [pathFibreProduct.overFibreMap_comp_eq]
    rfl

/-- **The small vectors over an ordinary algebra** are components of the quotient stack. -/
theorem isWeakEquivalence_liftFull_smallVectors (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG : Prestack k} {Q : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ BG.obj} {η' : (adjointQuotient k H).animatedPoints ⟶ Q}
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)))
    {A : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T] (f : A →ₐ[k] T) :
    HigherCat.IsWeakEquivalence
      (liftFull (nerveMap (smallVectorsIncl H f) ≫ pointsFamily A (adjointActedFunctor k H) η')
        (HigherCat.app_mem_reached _)) := by
  obtain ⟨F, hF⟩ := exists_projection_adjointPoints hT hη hη' hloop
  have := kanComplex_fibre_of_leftFibration hη'.1
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
  exact HigherCat.isWeakEquivalence_liftFull_nerveMap_comp_of_liftFull (smallVectorsIncl H f)
    (hF A).1

end LanglandsStatement.ProjectiveLine

end
