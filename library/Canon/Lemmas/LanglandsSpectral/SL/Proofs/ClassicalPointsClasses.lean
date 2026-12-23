import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.Proofs.FullyFaithfulBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ChartPoints

/-!
# Maps of classical points that are fully faithful

A fully faithful map out of the points of a prestack in groupoids is bijective on classes of maps
of points, and a map that is a weak equivalence on the fibres over ordinary algebras is fully
faithful, animated algebras containing the ordinary ones fully.

## Main results

* `LanglandsSpectral.exists_homotopyHom_imageEdge_eq`, `LanglandsSpectral.imageEdge_injective`
* `LanglandsSpectral.isFullyFaithful_of_isWeakEquivalence_fibres`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k}
  {S : Over (animatedAlgebras k : SSet.{u + 1})} [Quasicategory S.left]
  {η : P.animatedPoints ⟶ S}

/-- A fully faithful map of points is full on classes. -/
theorem exists_homotopyHom_imageEdge_eq (h : InfinityCat.IsFullyFaithful η.left) {b b' : P.obj}
    (e : SSet.Edge (imagePoint η b) (imagePoint η b')) :
    ∃ m : b ⟶ b', homotopyHom (imageEdge η m) = homotopyHom e := by
  have : Quasicategory P.animatedPoints.left := inferInstanceAs (Quasicategory (nerve P.obj))
  obtain ⟨d, hd⟩ :=
    InfinityCat.exists_homMk_map_eq_of_isFullyFaithful (f := η.left) h.toQuasicategory e
  obtain ⟨m, rfl⟩ := nerve.edgeMk_surjective d
  exact ⟨m, hd⟩

/-- A fully faithful map of points is faithful on classes. -/
theorem imageEdge_injective (h : InfinityCat.IsFullyFaithful η.left) {b b' : P.obj}
    (m m' : b ⟶ b') (he : homotopyHom (imageEdge η m) = homotopyHom (imageEdge η m')) : m = m' := by
  have : Quasicategory P.animatedPoints.left := inferInstanceAs (Quasicategory (nerve P.obj))
  have :=
    InfinityCat.faithful_mapHomotopyCategory_of_isFullyFaithful (f := η.left) h.toQuasicategory
  have hc : homotopyHom (nerve.edgeMk m) = homotopyHom (nerve.edgeMk m') :=
    (Truncated.mapHomotopyCategory ((truncation 2).map η.left)).map_injective he
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (nerve.edgeMk m) (SSet.Edge.id _)
    (nerve.edgeMk m')).2 ((congrArg (homotopyHom (nerve.edgeMk m) ≫ ·)
      (SSet.Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans hc))
  refine (Category.comp_id m).symm.trans ((nerve.nonempty_compStruct_iff m (𝟙 b') m').1 ⟨?_⟩)
  rw [nerve.edgeMk_id]
  exact t

omit [Quasicategory S.left] in
/-- **A map of points that is a weak equivalence on the fibres over ordinary algebras is fully
faithful.** -/
theorem isFullyFaithful_of_isWeakEquivalence_fibres (hS : leftFibrations S.hom)
    (η : P.animatedPoints ⟶ S)
    (hη : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) S.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w η).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    InfinityCat.IsFullyFaithful η.left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory S.left := quasicategory_of_leftFibrations hS
  let G := animatedAlgebras.ofAlgebraFunctor k
  have : Quasicategory (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) := inferInstance
  let F : Over.mk P.pointsProjection ⟶ Over.mk (pullback.snd S.hom G) :=
    Over.homMk (pullback.lift η.left P.pointsProjection (Over.w η)) (pullback.lift_snd _ _ _)
  have hsnd : leftFibrations (pullback.snd S.hom G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) S.hom G hS
  have : Quasicategory (pullback S.hom G : SSet.{u + 1}) := quasicategory_of_leftFibrations hsnd
  have : Quasicategory P.animatedPoints.left := inferInstanceAs (Quasicategory (nerve P.obj))
  have : Quasicategory (Over.mk P.pointsProjection).left := this
  have : Quasicategory (Over.mk (pullback.snd S.hom G)).left := quasicategory_of_leftFibrations hsnd
  have hF := isEquivalenceOver_of_isWeakEquivalence_fibres (X := Over.mk P.pointsProjection)
    (Y := Over.mk (pullback.snd S.hom G)) P.leftFibrations_pointsProjection hsnd F fun b => by
    obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective b
    let e : pullback (pullback.snd S.hom G) (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) ≅
        pullback S.hom (SSet.const (X := Δ[0]) (G.app _ (nerveEquiv.symm R))) :=
      pullbackLeftPullbackSndIso S.hom G _ ≪≫ pullback.congrHom rfl (SSet.const_comp _ _)
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
    refine (congrArg HigherCat.IsWeakEquivalence ?_).mpr (hη R)
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have he : e.hom ≫ pullback.fst _ _ =
        pullback.fst (pullback.snd S.hom G) _ ≫ pullback.fst S.hom G := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _))).trans ?_)
      exact pullbackLeftPullbackSndIso_hom_fst _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans ?_)
    refine ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).trans ?_
    exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _).symm
  have h := InfinityCat.isFullyFaithful_comp_of_quasicategory
    (InfinityCat.IsEquivalence.isFullyFaithful_mapSpace hF.isEquivalence)
    (InfinityCat.isFullyFaithful_pullback_fst hS
      (DerivedGeometry.isFullyFaithful_ofAlgebraFunctor k))
  rwa [show F.left ≫ pullback.fst S.hom G = η.left from pullback.lift_fst _ _ _] at h

end LanglandsSpectral

end
