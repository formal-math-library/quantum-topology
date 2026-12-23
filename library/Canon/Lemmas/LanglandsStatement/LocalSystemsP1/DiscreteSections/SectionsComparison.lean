/-
Comparisons of the points of a quotient with the maps out of a chart.
-/
import Canon.Lemmas.DerivedGeometry.QuotientPointsOver
import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.MapOverHomotopy
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilySections

/-!
# The points of a quotient and the maps out of a chart

A family of maps out of a chart on the points of a quotient prestack gives, at an algebra `A`, a map
from the fibre of its source to the maps out of the chart.  When the family at the pushed points is
that of a weak equivalence of the points over `A` with some components of the sections over the
values of the points of the chart, this map is a weak equivalence between the components that the
points reach.

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.isWeakEquivalence_restrictFull_overFibreMap`
* `DerivedGeometry.DeRhamLine.LinePoint.isWeakEquivalence_restrictFull_overFibreMap_comp`
* `DerivedGeometry.DeRhamLine.LinePoint.π₀_mk_pushedSections`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (restrictFull liftFull)

noncomputable section

namespace DerivedGeometry.DeRhamLine.LinePoint

variable {k : Type u} [Field k] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  (A : CommAlgCat.{u} k) {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (Act : ActedFunctor G)
  {X W : Over (animatedAlgebras k : SSet.{u + 1})}
  (η : Over.mk (nerveMap (ActedFunctor.QuotientPoint.forget Act) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ X)
  (f : X ⟶ mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W)

/-- The points over `A` lie over `A`. -/
theorem nerveMap_incl_forget :
    nerveMap (ActedFunctor.PointsOver.incl Act A ⋙ ActedFunctor.QuotientPoint.forget Act) ≫
        animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) := by
  refine Eq.trans ?_ (SSet.const_comp _ _)
  refine congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) ?_
  ext n s
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl

/-- The points over `A`, in the fibre of the source of the family. -/
abbrev pointsFamily : nerve (ActedFunctor.PointsOver Act A) ⟶ pullback X.hom
    (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) :=
  fibreFamily A (ActedFunctor.QuotientPoint.forget Act) (ActedFunctor.PointsOver.incl Act A) η
    (nerveMap_incl_forget A Act)

/-- The pushed points lie over the values. -/
theorem valuedPoints_elementPoints_hom :
    (nerveMap (CategoryTheory.Prod.fst E.FullSubcategory (ActedFunctor.PointsOver Act A) ⋙
          valuedPoints hc e A) ≫ elementPoints hΨ) ≫
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom =
      nerveMap (ActedFunctor.PointsOver.push Act (chartArrow hc e A) ⋙
          ActedFunctor.QuotientPoint.forget Act) ≫ animatedAlgebras.ofAlgebraFunctor k :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (elementPoints_hom hΨ)).trans
    (Category.assoc _ _ _).symm)

/-- The family on the pushed points. -/
abbrev pushedFamily :
    nerve (E.FullSubcategory × ActedFunctor.PointsOver Act A) ⟶ W.left :=
  pullback.lift (nerveMap (ActedFunctor.PointsOver.push Act (chartArrow hc e A)))
    (nerveMap (CategoryTheory.Prod.fst E.FullSubcategory (ActedFunctor.PointsOver Act A) ⋙
      valuedPoints hc e A) ≫ elementPoints hΨ)
    (valuedPoints_elementPoints_hom hc e hΨ A Act).symm ≫ (uncurry (η ≫ f)).left

/-- **The sections of the family on the points over `A` are homotopic to a map to the sections
over the values**, when the adjuncts of the two are. -/
theorem exists_homotopies_pushedSections
    {h : nerve (ActedFunctor.PointsOver Act A) ⟶
      mapOver (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k) W.hom}
    (K : nerve (E.FullSubcategory × ActedFunctor.PointsOver Act A) ⊗ Δ[1] ⟶ W.left)
    (hK₀ : SSet.ι₀ ≫ K = pushedFamily hc e hΨ A Act η f)
    (hK₁ : SSet.ι₁ ≫ K = (nerveProdIso E.FullSubcategory (ActedFunctor.PointsOver Act A)).hom ≫
      (nerve E.FullSubcategory ◁ h) ≫ mapOver.ev _ W.hom)
    (hK : K ≫ W.hom = fst _ _ ≫
      nerveMap (ActedFunctor.PointsOver.push Act (chartArrow hc e A) ⋙
        ActedFunctor.QuotientPoint.forget Act) ≫ animatedAlgebras.ofAlgebraFunctor k) :
    ∃ H K' : nerve (ActedFunctor.PointsOver Act A) ⊗ Δ[1] ⟶
        mapOver (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k) W.hom,
      SSet.ι₀ ≫ H = pointsFamily A Act η ≫ SSet.overFibreMap f _ ≫ pushedSections hc e A hΨ W ∧
        SSet.ι₁ ≫ H = SSet.ι₀ ≫ K' ∧ SSet.ι₁ ≫ K' = h := by
  let P := ActedFunctor.QuotientPoint.forget Act
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_homotopy_pushedSections hc e hΨ A P
    (ActedFunctor.PointsOver.incl Act A) η (nerveMap_incl_forget A Act) f
    (ActedFunctor.PointsOver.toPush Act (chartArrow hc e A))
    (valuedPoints_elementPoints_hom hc e hΨ A Act)
    ((congrArg (fun t ↦ nerveHomotopy t ≫ animatedAlgebras.ofAlgebraFunctor k)
      (ActedFunctor.PointsOver.whiskerRight_toPush_forget (A := Act) (chartArrow hc e A))).trans
        ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k)
          (whiskerRight_nerveMap_comp_nerveHomotopy _ _)).symm.trans (Category.assoc _ _ _)))
  let i := nerveProdIso E.FullSubcategory (ActedFunctor.PointsOver Act A)
  have hr : i.inv ≫ nerveMap (ActedFunctor.PointsOver.push Act (chartArrow hc e A) ⋙ P) ≫
      animatedAlgebras.ofAlgebraFunctor k =
        fst _ _ ≫ nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k := by
    rw [ActedFunctor.PointsOver.push_forget]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) rfl).trans (Category.assoc _ _ _))
  -- the middle map
  let m := mapOver.curry (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k)
    W.hom (i.inv ≫ pushedFamily hc e hΨ A Act η f) (by
      rw [← hK₀]
      simp only [Category.assoc, hK, SSet.ι₀_fst_assoc]
      exact hr)
  have hm : nerve E.FullSubcategory ◁ m ≫ mapOver.ev _ W.hom =
      i.inv ≫ pushedFamily hc e hΨ A Act η f :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  obtain ⟨K', hK'₀, hK'₁⟩ := mapOver.exists_homotopy_of_ev (g := m) (g' := h)
    ((i.inv ▷ Δ[1]) ≫ K)
    (by rw [hm, SSet.ι₀_comp_assoc, hK₀])
    (by rw [SSet.ι₁_comp_assoc, hK₁, Iso.inv_hom_id_assoc])
    (by rw [Category.assoc, hK, whiskerRight_fst_assoc, hr])
  obtain ⟨H', hH'₀, hH'₁⟩ := mapOver.exists_homotopy_of_ev
    (g := pointsFamily A Act η ≫ SSet.overFibreMap f _ ≫ pushedSections hc e A hΨ W) (g' := m)
    ((i.inv ▷ Δ[1]) ≫ H)
    (by rw [SSet.ι₀_comp_assoc, hH₀, Iso.inv_hom_id_assoc])
    (by rw [hm, SSet.ι₁_comp_assoc, hH₁])
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, hr])
  exact ⟨H', K', hH'₀, hH'₁.trans hK'₀.symm, hK'₁⟩

/-- The sections of the family at a point over `A` are in the component of the value there. -/
theorem π₀_mk_pushedSections {h : nerve (ActedFunctor.PointsOver Act A) ⟶
      mapOver (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k) W.hom}
    (K : nerve (E.FullSubcategory × ActedFunctor.PointsOver Act A) ⊗ Δ[1] ⟶ W.left)
    (hK₀ : SSet.ι₀ ≫ K = pushedFamily hc e hΨ A Act η f)
    (hK₁ : SSet.ι₁ ≫ K = (nerveProdIso E.FullSubcategory (ActedFunctor.PointsOver Act A)).hom ≫
      (nerve E.FullSubcategory ◁ h) ≫ mapOver.ev _ W.hom)
    (hK : K ≫ W.hom = fst _ _ ≫
      nerveMap (ActedFunctor.PointsOver.push Act (chartArrow hc e A) ⋙
        ActedFunctor.QuotientPoint.forget Act) ≫ animatedAlgebras.ofAlgebraFunctor k)
    (v : (nerve (ActedFunctor.PointsOver Act A)) _⦋0⦌) :
    SSet.π₀.mk ((pointsFamily A Act η ≫ SSet.overFibreMap f _ ≫
        pushedSections hc e A hΨ W).app _ v) = SSet.π₀.mk (h.app _ v) := by
  obtain ⟨H, K', h₀, h₁, h₂⟩ := exists_homotopies_pushedSections hc e hΨ A Act η f K hK₀ hK₁ hK
  simpa only [SSet.mapπ₀_mk] using
    (mapπ₀_eq_of_homotopy (homotopyMk H h₀ h₁) (SSet.π₀.mk v)).trans
      (mapπ₀_eq_of_homotopy (homotopyMk K' rfl h₂) (SSet.π₀.mk v))

/-- **The map at `A` is a weak equivalence between the components reached by some of the points
over `A`**, when the family on the pushed points is that of a map `h` that is a weak equivalence of
these points with components of the sections over the values. -/
theorem isWeakEquivalence_restrictFull_overFibreMap_comp
    (hX : SSet.leftFibrations X.hom) (hW : SSet.leftFibrations W.hom)
    (hM : SSet.leftFibrations (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom)
    (hps : HigherCat.IsWeakEquivalence (pushedSections hc e A hΨ W))
    {h : nerve (ActedFunctor.PointsOver Act A) ⟶
      mapOver (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k) W.hom}
    (K : nerve (E.FullSubcategory × ActedFunctor.PointsOver Act A) ⊗ Δ[1] ⟶ W.left)
    (hK₀ : SSet.ι₀ ≫ K = pushedFamily hc e hΨ A Act η f)
    (hK₁ : SSet.ι₁ ≫ K = (nerveProdIso E.FullSubcategory (ActedFunctor.PointsOver Act A)).hom ≫
      (nerve E.FullSubcategory ◁ h) ≫ mapOver.ev _ W.hom)
    (hK : K ≫ W.hom = fst _ _ ≫
      nerveMap (ActedFunctor.PointsOver.push Act (chartArrow hc e A) ⋙
        ActedFunctor.QuotientPoint.forget Act) ≫ animatedAlgebras.ofAlgebraFunctor k)
    {M : SSet.{u + 1}} (j : M ⟶ nerve (ActedFunctor.PointsOver Act A))
    (hg : HigherCat.IsWeakEquivalence
      (liftFull (j ≫ pointsFamily A Act η) (HigherCat.app_mem_reached _)))
    (hh : HigherCat.IsWeakEquivalence (liftFull (j ≫ h) (HigherCat.app_mem_reached _))) :
    HigherCat.IsWeakEquivalence (restrictFull (SSet.overFibreMap f _)
      (HigherCat.app_mem_reached_comp (j ≫ pointsFamily A Act η) (SSet.overFibreMap f
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))))) := by
  have := kanComplex_fibre_of_leftFibration hX
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))
  have := kanComplex_fibre_of_leftFibration hM
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))
  have := hW.kanComplex_mapOver
    (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k)
  obtain ⟨H, K', h₀, h₁, h₂⟩ := exists_homotopies_pushedSections hc e hΨ A Act η f K hK₀ hK₁ hK
  have hK'₀ : SSet.ι₀ ≫ (j ▷ Δ[1]) ≫ K' = j ≫ SSet.ι₀ ≫ K' := SSet.ι₀_comp_assoc _ _
  have hK'₁ : SSet.ι₁ ≫ (j ▷ Δ[1]) ≫ K' = j ≫ h := by rw [SSet.ι₁_comp_assoc, h₂]
  have hr := HigherCat.reached_eq_of_homotopy ((j ▷ Δ[1]) ≫ K') hK'₀ hK'₁
  have hhm : ∀ v, (j ≫ h).app _ v ∈ HigherCat.reached (j ≫ SSet.ι₀ ≫ K') :=
    fun v ↦ hr ▸ HigherCat.app_mem_reached (j ≫ h) v
  have hmh : HigherCat.IsWeakEquivalence (liftFull (j ≫ h) hhm) := by
    have key : ∀ (T : Set _) (hT : ∀ v, (j ≫ h).app _ v ∈ T), T = HigherCat.reached (j ≫ h) →
        HigherCat.IsWeakEquivalence (liftFull (j ≫ h) hT) := by
      rintro _ _ rfl
      exact hh
    exact key _ hhm hr
  exact HigherCat.isWeakEquivalence_restrictFull_reached hps hg
    ((HigherCat.isWeakEquivalence_liftFull_iff_of_homotopy _ hhm ((j ▷ Δ[1]) ≫ K') hK'₀ hK'₁).2
      hmh) ((j ▷ Δ[1]) ≫ H) (by rw [SSet.ι₀_comp_assoc, h₀]; simp only [Category.assoc])
    (by rw [SSet.ι₁_comp_assoc, h₁])

/-- **The map at `A` is a weak equivalence between the components reached by the points over
`A`**, when the family on the pushed points is that of a weak equivalence `h` of these points
with components of the sections over the values. -/
theorem isWeakEquivalence_restrictFull_overFibreMap
    (hX : SSet.leftFibrations X.hom) (hW : SSet.leftFibrations W.hom)
    (hM : SSet.leftFibrations (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom)
    (hps : HigherCat.IsWeakEquivalence (pushedSections hc e A hΨ W))
    {h : nerve (ActedFunctor.PointsOver Act A) ⟶
      mapOver (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k) W.hom}
    (K : nerve (E.FullSubcategory × ActedFunctor.PointsOver Act A) ⊗ Δ[1] ⟶ W.left)
    (hK₀ : SSet.ι₀ ≫ K = pushedFamily hc e hΨ A Act η f)
    (hK₁ : SSet.ι₁ ≫ K = (nerveProdIso E.FullSubcategory (ActedFunctor.PointsOver Act A)).hom ≫
      (nerve E.FullSubcategory ◁ h) ≫ mapOver.ev _ W.hom)
    (hK : K ≫ W.hom = fst _ _ ≫
      nerveMap (ActedFunctor.PointsOver.push Act (chartArrow hc e A) ⋙
        ActedFunctor.QuotientPoint.forget Act) ≫ animatedAlgebras.ofAlgebraFunctor k)
    (hg : HigherCat.IsWeakEquivalence
      (liftFull (pointsFamily A Act η) (HigherCat.app_mem_reached _)))
    (hh : HigherCat.IsWeakEquivalence (liftFull h (HigherCat.app_mem_reached h))) :
    HigherCat.IsWeakEquivalence (restrictFull (SSet.overFibreMap f _)
      (HigherCat.app_mem_reached_comp (pointsFamily A Act η) (SSet.overFibreMap f
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))))) := by
  have key := isWeakEquivalence_restrictFull_overFibreMap_comp hc e hΨ A Act η f hX hW hM hps K
    hK₀ hK₁ hK (𝟙 _)
  simp only [Category.id_comp] at key
  exact key hg hh

end DerivedGeometry.DeRhamLine.LinePoint

end
