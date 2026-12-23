/-
Twists of bundles by torsors under the centre.
-/
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.ProductTorsors
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistMarkedValue
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.InducedMaps
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Twists of bundles by torsors under the centre

A torsor `P` of an affine group `G` is twisted by a torsor `E` of its centre `Z`: the twist is the
torsor of `G` that the torsor `P × E` of `G × Z` induces along multiplication `G × Z ⟶ G`.  The
action of the classifying stack `pt/Z` on `pt/G` is this twist.  So a `G`-bundle on the formal
neighbourhoods of points of `X` that is twisted by a local system of `Z` has at each point of the
neighbourhood its value there, twisted by that of the local system.

## Main definitions

* `LanglandsStatement.torsorTwist hi`: the twist of torsors.
* `LanglandsStatement.discValue`: the values of a family of maps on formal neighbourhoods.

## Main results

* `LanglandsStatement.IsCentralAction.areNaturallyEquivalentOver_torsorTwist`: the action.
* `LanglandsStatement.areNaturallyEquivalentOver_discValue_representationTwist`: the values.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.DerivedFoundations SatakeTheory LanglandsTheory
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {H Hz : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing Hz] [HopfAlgebra k Hz] [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k Hz] {i : H →ₐc[k] Hz}

/-- A product of affine groups of finite presentation is of finite presentation. -/
instance finitePresentation_tensorProduct : Algebra.FinitePresentation k (H ⊗[k] Hz) :=
  .trans k H (H ⊗[k] Hz)

/-- The twist of a torsor of a group by a torsor of its centre: the torsor that their product
induces along multiplication. -/
def torsorTwist (hi : IsCentreInclusion i) :
    (torsorPairs k H Hz).toBasedCategory ⥤ᵇ (torsors k H).toBasedCategory :=
  TorsorPair.prod.comp (torsorInduction (centreComul hi))

/-- The value of a family of maps on the formal neighbourhoods of tuples at a family of points of
these neighbourhoods. -/
def discValue (X : Over (Spec (CommRingCat.of k))) {W : Prestack k} {S : SSet.{u + 1}}
    (b : S ⟶ (representationPoints X W).left) (z : S ⟶ (operationIncidence X).left)
    (h : b ≫ (representationPoints X W).hom = z ≫ (operationIncidence X).hom) : S ⟶ W.points :=
  pullback.lift b z h ≫ (mappingFibration.eval (operationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _

variable [CharZero k] {hi : IsCentreInclusion i} {BG BZ : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}

omit [CharZero k] in
/-- Equivalent pairs are equivalent after an action. -/
theorem areNaturallyEquivalentOver_lift_action {A : SSet.{u + 1}} {a : A ⟶ BG.points}
    {b : A ⟶ BZ.points} {v : A ⟶ pullback BG.proj BZ.proj}
    (ha : AreNaturallyEquivalentOver BG.proj a (v ≫ pullback.fst _ _))
    (hb : AreNaturallyEquivalentOver BZ.proj b (v ≫ pullback.snd _ _))
    (e : a ≫ BG.proj = b ≫ BZ.proj) :
    AreNaturallyEquivalentOver BG.proj (pullback.lift a b e ≫ m.left) (v ≫ m.left) := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.proj := BG.property
  have := hBG.innerFibration
  refine CatTransfer.areNaturallyEquivalentOver_comp_right m.left
    ((Over.w m).trans pullback.condition)
    (areNaturallyEquivalentOver_pairs (M := BG.obj) (N := BZ.obj) hBG BZ.property ?_ ?_)
  · rwa [pullback.lift_fst]
  · rwa [pullback.lift_snd]

/-- **The action of the centre** takes the two torsors that a torsor of `G × Z` induces along the
projections to the one that it induces along multiplication. -/
theorem IsCentralAction.areNaturallyEquivalentOver_torsorInduction (h : IsCentralAction η ηZ hi m)
    {ψ : (torsors k H).animatedPoints ⟶ BG.obj} {ψZ : (torsors k Hz).animatedPoints ⟶ BZ.obj}
    (hψ : AreNaturallyEquivalentOver BG.proj
      (animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψZ : AreNaturallyEquivalentOver BZ.proj
      (animatedPointsMap (classifyingToTorsors k Hz) ≫ ψZ).left ηZ.left) :
    AreNaturallyEquivalentOver BG.proj
      (pullback.lift
        (animatedPointsMap (torsorInduction (FDComod.includeLeftBialgHom k H Hz)) ≫ ψ).left
        (animatedPointsMap (torsorInduction (FDComod.includeRightBialgHom k H Hz)) ≫ ψZ).left
        ((Over.w (animatedPointsMap (torsorInduction _) ≫ ψ)).trans
          (Over.w (animatedPointsMap (torsorInduction _) ≫ ψZ)).symm) ≫ m.left)
      (animatedPointsMap (torsorInduction (centreComul hi)) ≫ ψ).left := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.proj := BG.property
  have hBZ : leftFibrations BZ.proj := BZ.property
  have := hBG.innerFibration
  have := hBZ.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.proj
  have : Quasicategory BZ.obj.left := quasicategory_of_innerFibration BZ.proj
  obtain ⟨ψ', hψ'⟩ :=
    exists_torsorsMap_isClassifyingStack (isClassifyingStack_productClassifyingMap h.1 h.2.1)
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans
    (areNaturallyEquivalentOver_lift_action (v := ψ'.left)
      (LanglandsSpectral.areNaturallyEquivalentOver_symm ((isInducedClassifyingMap_fst (BZ := BZ)
        (ηZ := ηZ) h.1).areNaturallyEquivalentOver_torsorInduction h.1 hψ hψ'))
      (LanglandsSpectral.areNaturallyEquivalentOver_symm ((isInducedClassifyingMap_snd (BG := BG)
        (η := η) h.2.1).areNaturallyEquivalentOver_torsorInduction h.2.1 hψZ hψ')) _)
    ((isInducedClassifyingMap_centralActionMap h.1
      h).areNaturallyEquivalentOver_torsorInduction h.1 hψ hψ')

/-- **The action of the centre twists torsors**: over ordinary algebras it takes a torsor of the
group and one of the centre to the twist of the first by the second. -/
theorem IsCentralAction.areNaturallyEquivalentOver_torsorTwist (h : IsCentralAction η ηZ hi m)
    {ψ : (torsors k H).animatedPoints ⟶ BG.obj} {ψZ : (torsors k Hz).animatedPoints ⟶ BZ.obj}
    (hψ : AreNaturallyEquivalentOver BG.proj
      (animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψZ : AreNaturallyEquivalentOver BZ.proj
      (animatedPointsMap (classifyingToTorsors k Hz) ≫ ψZ).left ηZ.left) :
    AreNaturallyEquivalentOver BG.proj
      (pullback.lift (animatedPointsMap TorsorPair.fst ≫ ψ).left
        (animatedPointsMap TorsorPair.snd ≫ ψZ).left
        ((Over.w (animatedPointsMap TorsorPair.fst ≫ ψ)).trans
          (Over.w (animatedPointsMap TorsorPair.snd ≫ ψZ)).symm) ≫ m.left)
      (animatedPointsMap (torsorTwist hi) ≫ ψ).left := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.proj := BG.property
  have hBZ : leftFibrations BZ.proj := BZ.property
  have := hBG.innerFibration
  have := hBZ.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.proj
  have : Quasicategory BZ.obj.left := quasicategory_of_innerFibration BZ.proj
  have := isIso_toNatTrans_app (TorsorPair.fstInduced (k := k) (H := H) (K := Hz))
  have := isIso_toNatTrans_app (TorsorPair.sndInduced (k := k) (H := H) (K := Hz))
  let q := (animatedPointsMap (TorsorPair.prod (k := k) (H := H) (K := Hz))).left
  refine LanglandsSpectral.areNaturallyEquivalentOver_trans
    (areNaturallyEquivalentOver_lift_action (v := q ≫ pullback.lift _ _ _) ?_ ?_ _)
    ((congrArg (AreNaturallyEquivalentOver BG.proj · _) (Category.assoc _ _ _).symm).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left q
        (h.areNaturallyEquivalentOver_torsorInduction hψ hψZ)))
  · rw [Category.assoc, pullback.lift_fst]
    exact areNaturallyEquivalentOver_animatedPointsMap TorsorPair.fstInduced ψ
  · rw [Category.assoc, pullback.lift_snd]
    exact areNaturallyEquivalentOver_animatedPointsMap TorsorPair.sndInduced ψZ

/-- **A bundle twisted by a local system of the centre** has at each point of the formal
neighbourhood the value of the bundle there, twisted by the value of the local system: for a family
`b` of bundles and a family `z` of points over ordinary algebras whose values are torsors `P` of `G`
and `E` of `Z`, the value of the twist of `b` is the twist of `P` by `E`. -/
theorem areNaturallyEquivalentOver_discValue_representationTwist
    (X : Over (Spec (CommRingCat.of k))) (τ : schemeDeRham X ⟶ BZ)
    (hm : IsCentralAction η ηZ hi m)
    {ψ : (torsors k H).animatedPoints ⟶ BG.obj} {ψZ : (torsors k Hz).animatedPoints ⟶ BZ.obj}
    (hψ : AreNaturallyEquivalentOver BG.proj
      (animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψZ : AreNaturallyEquivalentOver BZ.proj
      (animatedPointsMap (classifyingToTorsors k Hz) ≫ ψZ).left ηZ.left)
    {T : ClassicalPrestack k} (Q : T.toBasedCategory ⥤ᵇ (torsorPairs k H Hz).toBasedCategory)
    {b : T.animatedPoints.left ⟶ (representationPoints X BG).left}
    {z : T.animatedPoints.left ⟶ (operationIncidence X).left}
    (h : b ≫ (representationPoints X BG).hom = z ≫ (operationIncidence X).hom)
    (hP : AreNaturallyEquivalentOver BG.proj (discValue X b z h)
      (animatedPointsMap (Q.comp TorsorPair.fst) ≫ ψ).left)
    (hE : AreNaturallyEquivalentOver BZ.proj
      (z ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ)
      (animatedPointsMap (Q.comp TorsorPair.snd) ≫ ψZ).left) :
    AreNaturallyEquivalentOver BG.proj
      (discValue X (b ≫ (representationTwist X m τ).left) z
        ((Category.assoc _ _ _).trans
          ((congrArg (b ≫ ·) (Over.w (representationTwist X m τ))).trans h)))
      (animatedPointsMap (Q.comp (torsorTwist hi)) ≫ ψ).left := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.proj := BG.property
  have hBZ : leftFibrations BZ.proj := BZ.property
  have := hBG.innerFibration
  have := hBZ.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.proj
  have hE' : ((mappingFibration.eval (operationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj BG.obj)).left ≫ pullback.fst _ _) ≫
          BG.proj =
      (pullback.snd _ _ ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) ≫ BZ.proj := by
    simp only [Category.assoc, pullback.condition, Prestack.Hom.points_proj,
      operationIncidencePoint_proj]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ operationTuples.toAlgebras X) (Over.w (mappingFibration.eval
        (operationIncidence X) ((Over.pullback (operationTuples.toAlgebras X)).obj BG.obj)))).trans
          (Category.assoc _ _ _))
  let L := pullback.lift b z h
  let v := pullback.lift _ _ hE'
  let w := pullback.lift (animatedPointsMap TorsorPair.fst ≫ ψ).left
    (animatedPointsMap TorsorPair.snd ≫ ψZ).left
    ((Over.w (animatedPointsMap TorsorPair.fst ≫ ψ)).trans
      (Over.w (animatedPointsMap TorsorPair.snd ≫ ψZ)).symm)
  have e : discValue X (b ≫ (representationTwist X m τ).left) z
      ((Category.assoc _ _ _).trans
        ((congrArg (b ≫ ·) (Over.w (representationTwist X m τ))).trans h)) = (L ≫ v) ≫ m.left := by
    refine Eq.trans ?_ ((congrArg (L ≫ ·) (eval_representationTwist X m τ hE')).trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans ?_).symm
      exact (congrArg (L ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst_assoc _ _ _ _)
    · refine (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans ?_).symm
      exact (congrArg (L ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)
  have v₁ : v ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have v₂ : v ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  have w₁ : w ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have w₂ : w ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  rw [e]
  refine LanglandsSpectral.areNaturallyEquivalentOver_trans
    (CatTransfer.areNaturallyEquivalentOver_comp_right m.left
      ((Over.w m).trans pullback.condition)
      (areNaturallyEquivalentOver_pairs (M := BG.obj) (N := BZ.obj) (F := L ≫ v)
        (G := (animatedPointsMap Q).left ≫ w) hBG hBZ ?_ ?_)) ?_
  · refine (iff_of_eq (congrArg₂ (AreNaturallyEquivalentOver BG.proj) ?_ ?_)).1 hP
    · exact ((Category.assoc _ _ _).trans (congrArg (L ≫ ·) v₁)).symm
    · exact ((Category.assoc _ _ _).trans (congrArg ((animatedPointsMap Q).left ≫ ·) w₁)).symm
  · refine (iff_of_eq (congrArg₂ (AreNaturallyEquivalentOver BZ.proj) ?_ ?_)).1 hE
    · exact ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) v₂).trans
        (pullback.lift_snd_assoc _ _ _ _))).symm
    · exact ((Category.assoc _ _ _).trans (congrArg ((animatedPointsMap Q).left ≫ ·) w₂)).symm
  · exact CatTransfer.areNaturallyEquivalentOver_comp_left (animatedPointsMap Q).left
      (hm.areNaturallyEquivalentOver_torsorTwist hψ hψZ)

end LanglandsStatement

end
