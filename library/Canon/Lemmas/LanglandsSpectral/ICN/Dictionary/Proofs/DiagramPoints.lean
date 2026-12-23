import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.DiagramPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.LS.LiftingAtPoint
import Canon.Lemmas.LanglandsSpectral.LS.LiftingDiscrete

/-!
# Lifting deformations along a restriction of diagrams, on diagrams of torsors

Over ordinary algebras the maps out of a finite diagram into a classifying stack are the diagrams
of torsors, compatibly with restriction up to homotopy.  So restriction is onto on the components
of relative fibres over a map of algebras at the point of a diagram as soon as every deformation of
the restricted diagram is, up to an isomorphism, the restriction of one of the diagram.

## Main results

* `LanglandsSpectral.DiagramPoint.exists_isDiagramFamily_values`
* `LanglandsSpectral.DiagramPoint.surjective_relFibre_map_restrict`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

section Fibres

variable {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
  {W : Over (animatedAlgebras k : SSet.{u + 1})}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W}

omit [CharZero k] in
/-- Being a weak equivalence on the categories over each algebra is being one on each fibre. -/
theorem isWeakEquivalence_fibrePushforward_of_fibreFamily
    (h : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (DeRhamLine.LinePoint.fibreFamily R r (Functor.Fiber.fiberInclusion (p := r) (S := R)) f
        (nerveMap_comp_eq_const r R _ Functor.Fiber.fiberInclusion_comp_eq_const)))
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward (P := Over.mk (nerveMap r)) f.left
      (Over.w f) (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _)) := by
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective c
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (nerveFiberToPullback r R)) ?_
  have h₁ : nerveFiberToPullback r R ≫ pullback.fst _ _ =
      nerveMap Functor.Fiber.fiberInclusion := pullback.lift_fst _ _ _
  refine (congrArg HigherCat.IsWeakEquivalence (show _ = DeRhamLine.LinePoint.fibreFamily R r
    Functor.Fiber.fiberInclusion f
    (nerveMap_comp_eq_const r R _ Functor.Fiber.fiberInclusion_comp_eq_const) from ?_)).mpr (h R)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc]
  erw [pullback.lift_fst, ← Category.assoc, h₁, pullback.lift_fst]

end Fibres

namespace DiagramPoint

variable {X : Over (Spec (CommRingCat.of k))} {J J' : Type (u + 1)} [Category.{u} J]
  [Category.{u} J'] [Small.{u} J] [Small.{u} J'] (F : J ⥤ ReductionPoint X)
  {BG : DerivedGeometry.Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

include hψ in
/-- **Over ordinary algebras the maps out of a diagram are the diagrams of torsors.** -/
theorem exists_isDiagramFamily_values :
    ∃ f : Over.mk (nerveMap (algebra H (F ⋙ ReductionPoint.forget X)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (diagramStack F BG).obj,
      IsDiagramFamily F _ ψ (values H (F ⋙ ReductionPoint.forget X)) f ∧
        ∀ c, HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
          (P := Over.mk (nerveMap (algebra H (F ⋙ ReductionPoint.forget X)))) f.left (Over.w f)
          (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _)) := by
  obtain ⟨f, hf⟩ := exists_isDiagramFamily F (algebra H (F ⋙ ReductionPoint.forget X)) ψ
    (values H (F ⋙ ReductionPoint.forget X)) (values_forget H _)
  exact ⟨f, hf, isWeakEquivalence_fibrePushforward_of_fibreFamily fun R =>
    hf.isWeakEquivalence_familyAt (values_forget H _) hψ R _
      Functor.Fiber.fiberInclusion_comp_eq_const (isEquivalence_curried_values R)⟩

/-- The point of a fibre given by a diagram of torsors. -/
def point {q : J ⥤ CommAlgCat.{u} k} {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : Over.mk (nerveMap (algebra H q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W)
    (a : DiagramPoint H q) :
    Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (discretePoint a.base)) :=
  pullback.lift (SSet.const (nerveEquiv.symm a) ≫ f.left) (𝟙 _) (by
    rw [Category.assoc, Over.w f, Category.id_comp]
    refine ((congrArg (_ ≫ ·) rfl).trans (SSet.const_comp _ _)).trans (congrArg SSet.const ?_)
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))

omit [CharZero k] in
/-- The point is that of the diagram. -/
theorem point_fst {q : J ⥤ CommAlgCat.{u} k} {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : Over.mk (nerveMap (algebra H q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W)
    (a : DiagramPoint H q) :
    point f a ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm a) ≫ f.left :=
  pullback.lift_fst _ _ _

omit [CharZero k] in
/-- A map onto classifying maps is onto on the components of relative fibres at the point of a
diagram when every deformation of its image diagram lifts. -/
theorem surjective_relFibre_map_of_functor {q : J ⥤ CommAlgCat.{u} k}
    {q' : J' ⥤ CommAlgCat.{u} k} {W S : Over (animatedAlgebras k : SSet.{u + 1})}
    (hS : SSet.leftFibrations S.hom)
    (w : Over.mk (nerveMap (algebra H q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W)
    (f' : Over.mk (nerveMap (algebra H q') ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ S)
    (hw' : ∀ c, HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
      (P := Over.mk (nerveMap (algebra H q'))) f'.left (Over.w f')
      (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _)))
    (π : W ⟶ S) (R : DiagramPoint H q ⥤ DiagramPoint H q')
    (hsq : w.left ≫ π.left = nerveMap R ≫ f'.left)
    {R₁ : CommAlgCat.{u} k} (a : DiagramPoint H q) (hR : (R.obj a).base = a.base) (φ : R₁ ⟶ a.base)
    (hlift : ∀ (b' : DiagramPoint H q') (h : b' ⟶ R.obj a),
      (algebra H q').IsHomLift φ h →
      ∃ (b : DiagramPoint H q) (β : b ⟶ a) (g : R.obj b ⟶ b'),
        (algebra H q).IsHomLift φ β ∧ (algebra H q').IsHomLift (𝟙 R₁) g ∧ g ≫ h = R.map β) :
    Function.Surjective (SSet.mapπ₀ (relFibre.map (discreteEdge_app_one φ) (point w a) π)) := by
  have := animatedAlgebras.quasicategory k
  have hx₁ : (point w a ≫ SSet.overFibreMap π _) ≫ pullback.fst _ _ =
      SSet.const (nerveEquiv.symm (R.obj a)) ≫ f'.left := by
    rw [Category.assoc, pullback.lift_fst, reassoc_of% (point_fst w a), hsq]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f'.left)
      ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
  intro t
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective t
  obtain ⟨b', h, hh, he⟩ := exists_imagePoint_eq (r := algebra H q') (y₀ := R.obj a) (φ := φ) hR
    f'.left (Over.w f') (discreteEdge_app_one φ) hx₁ leftFibrations_algebra hS hw' z
  obtain ⟨b, β, g, hβ, hg, hgh⟩ := hlift b' h hh
  refine ⟨SSet.π₀.mk (imagePoint (r := algebra H q) (φ := φ) w.left (Over.w w)
    (discreteEdge_app_one φ) (point_fst w a) β hβ), ?_⟩
  refine ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
    (map_imagePoint (r := algebra H q) w.left (Over.w w) (discreteEdge_app_one φ)
      (point_fst w a) β hβ π))).trans (Eq.trans ?_ he)
  have hΦ : (algebra H q').IsHomLift φ (R.map β) := by
    rw [← hgh]
    have := hg
    have := hh
    exact (Category.id_comp φ) ▸
      (inferInstance : (algebra H q').IsHomLift (𝟙 R₁ ≫ φ) (g ≫ h))
  refine Eq.trans (congrArg SSet.π₀.mk ?_) ((imagePoint_eq_iff (r := algebra H q') hR f'.left
    (Over.w f') (discreteEdge_app_one φ) hx₁ leftFibrations_algebra hS hw' hΦ hh).2 ⟨g, hg, hgh⟩)
  have e : arrowMap β ≫ w.left ≫ π.left = arrowMap (R.map β) ≫ f'.left := by
    refine (congrArg (arrowMap β ≫ ·) hsq).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ f'.left) (arrowMap_nerveMap β R)
  simp only [imagePoint, e]

variable {F}

include hψ in
/-- **Restriction lifts deformations where it does on diagrams of torsors.**  Let the point `x`
over `T` be in the component of the diagram `a`.  If every deformation of the restriction of `a`
along `φ` is isomorphic to the restriction of a deformation of `a`, restriction is onto on the
components of the relative fibres over `φ` at `x`. -/
theorem surjective_relFibre_map_restrict (G : J' ⥤ J)
    {f : Over.mk (nerveMap (algebra H (F ⋙ ReductionPoint.forget X)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (diagramStack F BG).obj}
    (hf : IsDiagramFamily F _ ψ (values H (F ⋙ ReductionPoint.forget X)) f)
    {R₁ : CommAlgCat.{u} k} (a : DiagramPoint H (F ⋙ ReductionPoint.forget X))
    (φ : R₁ ⟶ a.base)
    (hlift : ∀ (b' : DiagramPoint H ((G ⋙ F) ⋙ ReductionPoint.forget X))
      (h : b' ⟶ (restrict H (F ⋙ ReductionPoint.forget X) G).obj a),
      (algebra H ((G ⋙ F) ⋙ ReductionPoint.forget X)).IsHomLift φ h →
      ∃ (b : DiagramPoint H (F ⋙ ReductionPoint.forget X)) (β : b ⟶ a)
        (g : (restrict H (F ⋙ ReductionPoint.forget X) G).obj b ⟶ b'),
        (algebra H (F ⋙ ReductionPoint.forget X)).IsHomLift φ β ∧
        (algebra H ((G ⋙ F) ⋙ ReductionPoint.forget X)).IsHomLift (𝟙 R₁) g ∧
        g ≫ h = (restrict H (F ⋙ ReductionPoint.forget X) G).map β)
    (x : Δ[0] ⟶ pullback (diagramStack F BG).obj.hom
      (SSet.const (X := Δ[0]) (discretePoint a.base)))
    (hx : SSet.π₀.mk (SSet.yonedaEquiv (point f a)) = SSet.π₀.mk (SSet.yonedaEquiv x)) :
    Function.Surjective (SSet.mapπ₀ (relFibre.map (discreteEdge_app_one φ) x
      (diagramRestrict (F := F) BG G (rfl : G ⋙ F = G ⋙ F)))) := by
  have := animatedAlgebras.quasicategory k
  let q := F ⋙ ReductionPoint.forget X
  let q' := (G ⋙ F) ⋙ ReductionPoint.forget X
  let r := diagramRestrict (F := F) BG G (rfl : G ⋙ F = G ⋙ F)
  let S := (diagramStack (G ⋙ F) BG).obj
  have hS := (diagramStack (G ⋙ F) BG).property
  obtain ⟨f', hf', hw'⟩ := exists_isDiagramFamily_values (G ⋙ F) hψ
  let N : Over.mk (nerveMap (algebra H q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      Over.mk (nerveMap (algebra H q') ≫ animatedAlgebras.ofAlgebraFunctor k) :=
    Over.homMk (nerveMap (restrict H q G)) (TorsorValues.nerveMap_index_comp _
      (restrict_algebra H q G))
  -- the two classifying maps of the restricted diagrams
  have h₁ := hf.diagramRestrict (values_forget H q) G (rfl : G ⋙ F = G ⋙ F)
  have h₂ : IsDiagramFamily (G ⋙ F) _ ψ ((restrict H q G).prod (𝟭 J') ⋙ values H q') (N ≫ f') :=
    isClassifyingFamily_comp_index (values_forget H q') (restrict H q G)
      (restrict_algebra H q G) hf'
  rw [show (restrict H q G).prod (𝟭 J') ⋙ values H q' =
    (𝟭 (DiagramPoint H q)).prod G ⋙ values H q from values_restrict H q G] at h₂
  obtain ⟨K, hK₀, hK₁, hK⟩ := exists_homotopy_of_isDiagramFamily (F := G ⋙ F)
    (congrArg ((𝟭 (DiagramPoint H q)).prod G ⋙ ·) (values_forget H q))
    (congrArg ((𝟭 (DiagramPoint H q)).prod G ⋙ ·) (values_forget H q)) rfl h₁ h₂
  let w : Over.mk (nerveMap (algebra H q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      pathFibreProduct r (𝟙 S) :=
    pathFibreProduct.ofPath f (N ≫ f') K hK hK₀
      (hK₁.trans (by rw [Over.id_left, Category.comp_id]))
  let x₀ := point w a
  have hfst : x₀ ≫ SSet.overFibreMap (pathFibreProduct.fst r (𝟙 S)) _ = point f a := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, reassoc_of% (point_fst w a), point_fst]
    exact congrArg (_ ≫ ·) (congrArg CommaMorphism.left
      (pathFibreProduct.ofPath_fst f (N ≫ f') K hK hK₀ _))
  -- the second projection lifts by hypothesis
  have hs : Function.Surjective (SSet.mapπ₀ (relFibre.map (discreteEdge_app_one φ) x₀
      (pathFibreProduct.snd r (𝟙 S)))) :=
    surjective_relFibre_map_of_functor hS w f' hw' (pathFibreProduct.snd r (𝟙 S))
      (restrict H q G) (congrArg CommaMorphism.left
        (pathFibreProduct.ofPath_snd f (N ≫ f') K hK hK₀ _)) a rfl φ hlift
  -- so does the restriction
  have hid : Function.Surjective (SSet.mapπ₀ (relFibre.map (discreteEdge_app_one φ)
      (x₀ ≫ SSet.overFibreMap (pathFibreProduct.snd r (𝟙 S)) _) (𝟙 S))) := by
    refine Function.Bijective.surjective (HigherCat.IsWeakEquivalence.bijective_mapπ₀ ?_)
    have : IsIso (relFibre.map (discreteEdge_app_one φ)
        (x₀ ≫ SSet.overFibreMap (pathFibreProduct.snd r (𝟙 S)) _) (𝟙 S)) := by
      unfold relFibre.map
      have : IsIso (SSet.overFibreMap (𝟙 S) (discretePoint a.base)) := by
        rw [show SSet.overFibreMap (𝟙 S) (discretePoint a.base) = 𝟙 _ from
          pullback.hom_ext (by simp [SSet.overFibreMap, pullback.map])
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)]
        infer_instance
      have : IsIso (mapOver.postcomp (arrowMap φ ≫ animatedAlgebras.ofAlgebraFunctor k)
          (𝟙 S : S ⟶ S).left (Over.w (𝟙 S))) := by
        rw [mapOver.postcomp_id _ _ _ (Over.id_left S)]
        infer_instance
      infer_instance
    exact HigherCat.isWeakEquivalence_of_isIso _
  have h₀ := surjective_relFibre_of_snd (discreteEdge_app_one φ) (diagramStack F BG).property hS
    hS hs hid
  rw [hfst] at h₀
  have := InfinityCat.kanComplex_fibre_of_leftFibration (diagramStack F BG).property
    (discretePoint a.base)
  obtain ⟨d⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hx
  refine (surjective_relFibre_map_iff_of_edge r (diagramStack F BG).property hS _
    (SSet.yonedaEquiv.symm d.edge) (x := point f a) (x' := x) ?_ ?_).1 h₀
  · rw [SSet.const_comp, (SSet.yonedaEquiv_symm_edge_app d).1]
    exact HigherCat.const_yonedaEquiv _
  · rw [SSet.const_comp, (SSet.yonedaEquiv_symm_edge_app d).2]
    exact HigherCat.const_yonedaEquiv x

end DiagramPoint

end LanglandsSpectral

end
