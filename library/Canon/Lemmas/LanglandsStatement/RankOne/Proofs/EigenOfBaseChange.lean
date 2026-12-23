import Canon.Lemmas.AdditionalLemmas.EigenLineBundle
import Canon.Lemmas.DerivedGeometry.ProjectionFormulaLineBundle
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.TransformValue

/-!
# The transform of a skyscraper is an eigen line bundle, given base change

Let `s` be a sheaf on `LS` whose pullback to `LS × Pic_dR` is, in the homotopy category, the
pushforward of a unit along the slice `Pic_dR ⟶ LS × Pic_dR` at a point `σ`: base change for the
skyscraper at `σ`.  By the projection formula at the Poincaré bundle `P` the target of the
transform at `s` is then the pushforward of the restriction of `P` to the slice, so the image of
`s` is that restriction, an eigen line bundle.

## Main results

* `LanglandsStatement.HasPoincareKernel.isEigenLineBundle_of_representableBy`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k}

/-- A sheaf isomorphic to the restriction of a Poincaré bundle at a point `σ` is an eigen line
bundle of `σ`. -/
private theorem HasPoincareLaws.isEigenLineBundle_of_iso
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌}
    (hP : HasPoincareLaws L a m P) (σ : Prestack.point k ⟶ localSystems X Z)
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj d ≅ hoObj ((Prestack.underlyingPullback (Prestack.prod.lift
      (Prestack.toPoint (picardPrestack X).deRham ≫ σ) (𝟙 (picardPrestack X).deRham))).app _ P)) :
    IsEigenLineBundle L a m σ d := by
  obtain ⟨i⟩ := hP.2.1
  refine ⟨(hP.1.pullback _).of_iso e, ?_, ?_⟩
  · exact Prestack.nonempty_iso_pullback_of_square
      (Prestack.prod.slice_comm σ (ClassicalPrestack.deRhamMap a)) e i
  · exact AdditionalLemmas.isTensorOf_pointTwist hP σ e

/-- **The image of a skyscraper under a Fourier transform is an eigen line bundle**, when base
change holds for it. -/
theorem HasPoincareKernel.isEigenLineBundle_of_representableBy
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) (σ : Prestack.point k ⟶ localSystems X Z)
    {s : (Prestack.QCoh (localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    {o : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (ho : IsTensorOf (Prestack.qcohProj _) ![] o.1)
    (hs : Nonempty (((hoFunctor.map (Prestack.underlyingPullback (Prestack.prod.lift
      (Prestack.toPoint (picardPrestack X).deRham ≫ σ)
        (𝟙 (picardPrestack X).deRham)))).toFunctor.op ⋙ yoneda.obj (hoObj o)).RepresentableBy
      (hoObj ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X Z)
        (picardPrestack X).deRham)).app _ s))))
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : Prestack.IsImageOf F s d) : IsEigenLineBundle L a m σ d := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}) := fun Y => by
    have := (Prestack.isSymmetricMonoidal_qcohProj hq Y).isCoCartesianFibration.1
    exact quasicategory_fibre (Prestack.qcohProj Y) _
  let l := Prestack.prod.lift (Prestack.toPoint (picardPrestack X).deRham ≫ σ)
    (𝟙 (picardPrestack X).deRham)
  have hl : l ≫ Prestack.prod.snd (localSystems X Z) (picardPrestack X).deRham = 𝟙 _ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  obtain ⟨hs⟩ := hs
  obtain ⟨P, hP, t, ht, hd⟩ := hF.exists_isRightAdjointValueAt h
  obtain ⟨et⟩ := hP.1.nonempty_representableBy_tensor l ho hs ht
  obtain ⟨ed⟩ := hd.nonempty_representableBy
  have hid : hoFunctor.map (Prestack.underlyingPullback (Prestack.prod.snd (localSystems X Z)
      (picardPrestack X).deRham)) ≫ hoFunctor.map (Prestack.underlyingPullback l) = 𝟙 _ := by
    rw [← hoFunctor.map_comp, ← Prestack.underlyingPullback_comp, hl,
      Prestack.underlyingPullback_id, hoFunctor.map_id]
  obtain ⟨e⟩ := Functor.RepresentableBy.nonempty_iso_of_retraction
    (eqToIso (congrArg Cat.Hom.toFunctor hid)) et ed
  exact hP.isEigenLineBundle_of_iso σ e

end LanglandsStatement

end
