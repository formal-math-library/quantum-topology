import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsSpectral.SL.SectionsChange

/-!
# Restriction over the Ran space to smaller subsets

Let `α`, `β` be two families of finite subsets of the points of a curve, indexed by a functor of
points, the first contained in the second.  The graphs of the first lie in those of the second, so
points of `W_Ran` at `β` restrict to points at `α` (Gaitsgory, *Outline of the proof of the
geometric Langlands conjecture for GL₂*, 4.2).  Restriction keeps evaluation and is trivial where
the two families agree.

## Main definitions and results

* `LanglandsSpectral.incidenceInclusion`: the inclusion of the graphs.
* `LanglandsSpectral.spreadRestrict`: restriction.
* `LanglandsSpectral.ranEvaluation_spreadRestrict`, `LanglandsSpectral.section_spreadRestrict`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {N : CommAlgCat.{u} k ⥤ Type u} (α β : N ⟶ finiteSubsets (Prestack.algebraPoints X))
  (h : ∀ S n, (α.app S n).1 ⊆ (β.app S n).1)

/-- The map of finite subsets to the Ran space given by a family. -/
abbrev familyMap : (functorDeRham k).obj N ⟶ Prestack.ranSpace X :=
  (functorDeRham k).map α

/-- Families of finite subsets have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_familyMap :
    IsDiscreteLeftFibration (Prestack.Hom.points (familyMap X α)) :=
  (Prestack.isDiscreteLeftFibration_functorDeRham _).of_comp
    ((congrArg IsDiscreteLeftFibration (Prestack.Hom.points_proj (familyMap X α))).mpr
      (Prestack.isDiscreteLeftFibration_functorDeRham N))

/-- The index of a family with a marked point in the union of the graphs. -/
def markedAlong : Subfunctor (FunctorToTypes.prod N
    (marks (Prestack.algebraPoints X) PUnit.{u + 1})) where
  obj S := {p | (α.app S p.1, p.2) ∈ (markedInGraphs X).obj S}
  map {S S'} f p hp := by
    change (α.app S' (N.map f p.1),
      (marks (Prestack.algebraPoints X) PUnit.{u + 1}).map f p.2) ∈ (markedInGraphs X).obj S'
    rw [NatTrans.naturality_apply α f]
    exact (markedInGraphs X).map f hp

/-- The marked subset of a marked index. -/
def markedAlongMap : (markedAlong X α).toFunctor ⟶ (markedInGraphs X).toFunctor where
  app S := ↾fun p => ⟨(α.app S p.1.1, p.1.2), p.2⟩
  naturality S S' f := by
    ext p
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact NatTrans.naturality_apply α f p.1.1
    · rfl

/-- Marked indices are pulled back. -/
theorem isPullback_markedAlongMap :
    IsPullback (markedAlongMap X α) ((markedAlong X α).ι ≫ FunctorToTypes.prod.fst)
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst) α := by
  refine IsPullback.of_forall_isPullback_app fun S => ?_
  rw [Types.isPullback_iff]
  refine ⟨by ext p; rfl, fun p q ⟨h₁, h₂⟩ => ?_, fun p n hn => ?_⟩
  · exact Subtype.ext (Prod.ext h₂ (congrArg (fun r => r.1.2) h₁))
  · refine ⟨⟨(n, p.1.2), ?_⟩, Subtype.ext (Prod.ext hn.symm rfl), rfl⟩
    change (α.app S n, p.1.2) ∈ (markedInGraphs X).obj S
    rw [show α.app S n = p.1.1 from hn.symm]
    exact p.2

/-- The incidence along a family is the de Rham prestack of the marked indices. -/
theorem isPullback_incidenceAlong :
    IsPullback (Prestack.Hom.points ((functorDeRham k).map (markedAlongMap X α)))
      (Prestack.Hom.points ((functorDeRham k).map
        ((markedAlong X α).ι ≫ FunctorToTypes.prod.fst)))
      (ranIncidence X).hom (Prestack.Hom.points (familyMap X α)) :=
  Prestack.isPullback_functorDeRham (isPullback_markedAlongMap X α)

include h in
/-- A point in the graphs of the smaller family lies in those of the larger. -/
theorem markedAlong_le : markedAlong X α ≤ markedAlong X β := fun S p hp t => by
  obtain ⟨x, hx⟩ := hp t
  exact ⟨⟨x.1, h S p.1 x.2⟩, hx⟩

/-- The inclusion of the graphs of the smaller family in those of the larger. -/
def incidenceInclusion :
    pullback (ranIncidence X).hom (Prestack.Hom.points (familyMap X α)) ⟶ (ranIncidence X).left :=
  (isPullback_incidenceAlong X α).isoPullback.inv ≫ Prestack.Hom.points
    ((functorDeRham k).map (Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β))

/-- The inclusion lies over the larger family. -/
theorem incidenceInclusion_hom :
    incidenceInclusion X α β h ≫ (ranIncidence X).hom =
      pullback.snd _ _ ≫ Prestack.Hom.points (familyMap X β) := by
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (isPullback_incidenceAlong X α).isoPullback_hom_snd).symm.trans (Category.assoc _ _ _))
  exact congrArg Prestack.Hom.points (((functorDeRham k).map_comp _ _).symm.trans
    ((congrArg (functorDeRham k).map (by ext S p; rfl :
      (Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β) ≫
          (markedInGraphs X).ι ≫ FunctorToTypes.prod.fst =
        ((markedAlong X α).ι ≫ FunctorToTypes.prod.fst) ≫ β)).trans
      ((functorDeRham k).map_comp _ _)))

/-- The inclusion keeps the point of the curve. -/
theorem incidenceInclusion_point :
    incidenceInclusion X α β h ≫ (ranIncidencePoint X).left =
      pullback.fst _ _ ≫ (ranIncidencePoint X).left := by
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (isPullback_incidenceAlong X α).isoPullback_hom_fst).symm.trans (Category.assoc _ _ _))
  let mark : marks (Prestack.algebraPoints X) PUnit.{u + 1} ⟶ Prestack.algebraPoints X :=
    { app _ := ↾fun y => y PUnit.unit }
  exact congrArg Prestack.Hom.points (((functorDeRham k).map_comp _ _).symm.trans
    ((congrArg (functorDeRham k).map (by ext S p; rfl :
      (Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β) ≫
          (markedInGraphs X).ι ≫ FunctorToTypes.prod.snd ≫ mark =
        markedAlongMap X α ≫ (markedInGraphs X).ι ≫ FunctorToTypes.prod.snd ≫ mark)).trans
      ((functorDeRham k).map_comp _ _)))

/-- Restriction of the points of `W_Ran` at the larger family to the smaller. -/
def spreadRestrict :
    pullback (Prestack.Hom.points (ranSpreadProj X W)) (Prestack.Hom.points (familyMap X β)) ⟶
      (ranSpread X W).points :=
  (mappingFibration.change (π := (Prestack.ranSpace X).proj) (W₀ := W.obj)
    (isDiscreteLeftFibration_familyMap X α)
    ((Prestack.Hom.points_proj (familyMap X α)).trans
      (Prestack.Hom.points_proj (familyMap X β)).symm)
    (incidenceInclusion X α β h) (incidenceInclusion_hom X α β h)).left

/-- Restriction lies over the smaller family. -/
theorem spreadRestrict_proj :
    spreadRestrict X W α β h ≫ Prestack.Hom.points (ranSpreadProj X W) =
      pullback.snd _ _ ≫ Prestack.Hom.points (familyMap X α) :=
  Over.w (mappingFibration.change (π := (Prestack.ranSpace X).proj) (W₀ := W.obj) _ _ _ _)

/-- Restriction lies over animated algebras. -/
theorem spreadRestrict_algebra :
    spreadRestrict X W α β h ≫ (ranSpread X W).proj =
      pullback.snd _ _ ≫ ((functorDeRham k).obj N).proj := by
  rw [← Prestack.Hom.points_proj (ranSpreadProj X W), ← Category.assoc, spreadRestrict_proj,
    Category.assoc, Prestack.Hom.points_proj]

/-- The finite subset of an evaluation. -/
theorem ranEvaluation_proj :
    ranEvaluation X W ≫ ranSpreadProj X W = Prestack.prod.snd _ _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (mappingFibration.comap
    (Prestack.ranSpace X).proj (ranIncidencePoint X) W.obj)))

/-- **Restriction keeps evaluation.** -/
theorem ranEvaluation_spreadRestrict {T : Prestack k} (l : T ⟶ localSystems X W)
    (m : T ⟶ (functorDeRham k).obj N) :
    pullback.lift (Prestack.Hom.points (Prestack.prod.lift l (m ≫ familyMap X β) ≫
          ranEvaluation X W)) (Prestack.Hom.points m)
        (congrArg Prestack.Hom.points (show (Prestack.prod.lift l (m ≫ familyMap X β) ≫
            ranEvaluation X W) ≫ ranSpreadProj X W = m ≫ familyMap X β by
          rw [Category.assoc, ranEvaluation_proj]
          exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _)))) ≫
      spreadRestrict X W α β h =
    Prestack.Hom.points (Prestack.prod.lift l (m ≫ familyMap X α) ≫ ranEvaluation X W) :=
  mappingFibration.comap_change (π := (Prestack.ranSpace X).proj) (W₀ := W.obj)
    (isDiscreteLeftFibration_familyMap X α) _ (incidenceInclusion X α β h)
    (incidenceInclusion_hom X α β h) (ranIncidencePoint X) (incidenceInclusion_point X α β h)
    (Prestack.Hom.points m) (Prestack.Hom.points l)
    ((Prestack.Hom.points_proj l).trans ((Prestack.Hom.points_proj (m ≫ familyMap X β)).symm.trans
      rfl))

variable (e : finiteSubsets (Prestack.algebraPoints X) ⟶ N) (hα : e ≫ α = 𝟙 _) (hβ : e ≫ β = 𝟙 _)

include hβ in
/-- A point of `W_Ran` with the trivial index of its subset. -/
theorem spreadProj_section :
    𝟙 _ ≫ Prestack.Hom.points (ranSpreadProj X W) =
      (Prestack.Hom.points (ranSpreadProj X W) ≫ Prestack.Hom.points ((functorDeRham k).map e)) ≫
        Prestack.Hom.points (familyMap X β) := by
  have he : (functorDeRham k).map e ≫ familyMap X β = 𝟙 _ :=
    ((functorDeRham k).map_comp e β).symm.trans
      ((congrArg (functorDeRham k).map hβ).trans ((functorDeRham k).map_id _))
  rw [Category.id_comp, Category.assoc]
  exact ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points he)).trans (Category.comp_id _)).symm

include hα in
/-- **Restriction is trivial where the two families agree.** -/
theorem section_spreadRestrict :
    pullback.lift (𝟙 (ranSpread X W).points)
        (Prestack.Hom.points (ranSpreadProj X W) ≫
          Prestack.Hom.points ((functorDeRham k).map e))
        (spreadProj_section X W β e hβ) ≫ spreadRestrict X W α β h =
      𝟙 _ := by
  have hes : Prestack.Hom.points ((functorDeRham k).map e) ≫
      Prestack.Hom.points (familyMap X α) = 𝟙 _ :=
    congrArg Prestack.Hom.points (((functorDeRham k).map_comp e α).symm.trans
      ((congrArg (functorDeRham k).map hα).trans ((functorDeRham k).map_id _)))
  have het : Prestack.Hom.points ((functorDeRham k).map e) ≫
      Prestack.Hom.points (familyMap X β) = 𝟙 _ :=
    congrArg Prestack.Hom.points (((functorDeRham k).map_comp e β).symm.trans
      ((congrArg (functorDeRham k).map hβ).trans ((functorDeRham k).map_id _)))
  let ε : (markedInGraphs X).toFunctor ⟶ (markedAlong X α).toFunctor :=
    { app S := ↾fun p => ⟨(e.app S p.1.1, p.1.2), by
        change (α.app S (e.app S p.1.1), p.1.2) ∈ (markedInGraphs X).obj S
        rw [show α.app S (e.app S p.1.1) = p.1.1 from
          ConcreteCategory.congr_hom (NatTrans.congr_app hα S) p.1.1]
        exact p.2⟩
      naturality S S' f := by
        ext p
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact NatTrans.naturality_apply e f p.1.1
        · rfl }
  have hεα : ε ≫ markedAlongMap X α = 𝟙 _ := NatTrans.ext (funext fun S =>
    ConcreteCategory.hom_ext _ _ fun p =>
      Subtype.ext (Prod.ext (by exact ConcreteCategory.congr_hom (NatTrans.congr_app hα S) p.1.1)
        (by rfl)))
  have hεβ : ε ≫ Subfunctor.homOfLe (markedAlong_le X α β h) ≫ markedAlongMap X β = 𝟙 _ :=
    NatTrans.ext (funext fun S => ConcreteCategory.hom_ext _ _ fun p =>
      Subtype.ext (Prod.ext (by exact ConcreteCategory.congr_hom (NatTrans.congr_app hβ S) p.1.1)
        (by rfl)))
  have hε : ∀ w, pullback.lift (𝟙 (ranIncidence X).left)
      ((ranIncidence X).hom ≫ Prestack.Hom.points ((functorDeRham k).map e)) w =
        Prestack.Hom.points ((functorDeRham k).map ε) ≫
          (isPullback_incidenceAlong X α).isoPullback.hom := fun w => by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (isPullback_incidenceAlong X α).isoPullback_hom_fst)).symm
      exact (congrArg Prestack.Hom.points (((functorDeRham k).map_comp ε _).symm.trans
        ((congrArg (functorDeRham k).map hεα).trans ((functorDeRham k).map_id _)))).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (isPullback_incidenceAlong X α).isoPullback_hom_snd)).symm
      exact congrArg Prestack.Hom.points (((functorDeRham k).map_comp _ _).symm.trans
        ((congrArg (functorDeRham k).map (by ext S p; rfl :
          ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst) ≫ e =
            ε ≫ (markedAlong X α).ι ≫ FunctorToTypes.prod.fst)).trans
          ((functorDeRham k).map_comp _ _)))
  refine mappingFibration.section_change (π := (Prestack.ranSpace X).proj) (W₀ := W.obj)
    (isDiscreteLeftFibration_familyMap X α) _ (incidenceInclusion X α β h)
    (incidenceInclusion_hom X α β h) _ hes het ?_ (𝟙 _)
  rw [hε]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Iso.hom_inv_id_assoc (isPullback_incidenceAlong X α).isoPullback _)).trans ?_)
  exact congrArg Prestack.Hom.points (((functorDeRham k).map_comp ε _).symm.trans
    ((congrArg (functorDeRham k).map hεβ).trans ((functorDeRham k).map_id _)))

end LanglandsSpectral

end
