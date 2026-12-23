import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.LanglandsSpectral.SL.PathsRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Ran.Enlargements
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanRestriction

/-!
# Isomorphisms near finite subsets and their restriction

The fibre product of evaluation on `L × Ran X`, `L = Maps(X_dR, W)`, with itself has as points two
points of `L`, a finite subset of the curve and a path between their restrictions to its formal
neighbourhood.  It lies over `L × L × Ran X`.  Along an enlargement of finite subsets the paths
restrict, and trivially along the trivial one (Gaitsgory, *Outline of the proof of the geometric
Langlands conjecture for GL₂*, 4.3).

## Main definitions and results

* `LanglandsSpectral.ranPaths X W`, `LanglandsSpectral.ranPathsEnds X W`: the prestack and its map.
* `LanglandsSpectral.ranPathsAlong X W β`: its pullback to the index of a family of subsets, with
  `LanglandsSpectral.isPullback_ranPathsAlong`.
* `LanglandsSpectral.ranPathsRestrict`, with `LanglandsSpectral.ranPathsRestrict_ends` and
  `LanglandsSpectral.ranPathsSection_restrict`: restriction, trivial on trivial enlargements.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Two points of `Maps(X_dR, W)` with a finite subset and a path of their restrictions to it. -/
def ranPaths : Prestack k :=
  Prestack.fibreProduct (ranEvaluation X W) (ranEvaluation X W)

/-- The two points and the finite subset. -/
def ranPathsEnds : ranPaths X W ⟶ Prestack.prod
    (Prestack.prod (localSystems X W) (localSystems X W)) (Prestack.ranSpace X) :=
  Prestack.prod.lift
    (Prestack.prod.lift (Prestack.fibreProduct.fst _ _ ≫ Prestack.prod.fst _ _)
      (Prestack.fibreProduct.snd _ _ ≫ Prestack.prod.fst _ _))
    (Prestack.fibreProduct.fst _ _ ≫ Prestack.prod.snd _ _)

variable {N : CommAlgCat.{u} k ⥤ Type u} (α β : N ⟶ finiteSubsets (Prestack.algebraPoints X))
  (h : ∀ S n, (α.app S n).1 ⊆ (β.app S n).1)

/-- The finite subset of a point of the paths. -/
abbrev ranPathsSubset : ranPaths X W ⟶ Prestack.ranSpace X :=
  Prestack.fibreProduct.fst _ _ ≫ Prestack.prod.snd _ _

/-- The paths at the subsets of a family. -/
def ranPathsAlong : Prestack k :=
  ⟨Over.mk (pullback.fst (Prestack.Hom.points (ranPathsSubset X W))
      (Prestack.Hom.points (familyMap X β)) ≫ (ranPaths X W).proj),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.rlp) _ _
        (isDiscreteLeftFibration_familyMap X β).leftFibrations)
      (ranPaths X W).property⟩

/-- The path of a point at a subset of the family. -/
def ranPathsAlongBase : ranPathsAlong X W β ⟶ ranPaths X W :=
  ObjectProperty.homMk (Over.homMk (pullback.fst _ _) rfl)

/-- The index of a point at a subset of the family. -/
def ranPathsAlongIndex : ranPathsAlong X W β ⟶ (functorDeRham k).obj N :=
  ObjectProperty.homMk (Over.homMk (pullback.snd _ _) (by
    refine ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj (familyMap X β)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj _))))))))

/-- The subset of a point at a subset of the family. -/
theorem ranPathsAlong_subset :
    ranPathsAlongBase X W β ≫ ranPathsSubset X W = ranPathsAlongIndex X W β ≫ familyMap X β :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext pullback.condition)

/-- The two points and the index. -/
def ranPathsAlongEnds : ranPathsAlong X W β ⟶
    Prestack.prod (Prestack.prod (localSystems X W) (localSystems X W))
      ((functorDeRham k).obj N) :=
  Prestack.prod.lift (ranPathsAlongBase X W β ≫ ranPathsEnds X W ≫ Prestack.prod.fst _ _)
    (ranPathsAlongIndex X W β)

/-- **The paths at the subsets of a family are pulled back.** -/
theorem isPullback_ranPathsAlong :
    IsPullback (Prestack.Hom.points (ranPathsAlongBase X W β))
      (Prestack.Hom.points (ranPathsAlongEnds X W β)) (Prestack.Hom.points (ranPathsEnds X W))
      (Prestack.Hom.points
        ((timesDeRham (Prestack.prod (localSystems X W) (localSystems X W))).map β)) := by
  refine IsPullback.of_bot (h₃₁ := Prestack.Hom.points (familyMap X β)) ?_ ?_
    (v₂₁ := pullback.snd (Prestack.prod (localSystems X W) (localSystems X W)).proj
      ((functorDeRham k).obj N).proj)
    (v₂₂ := pullback.snd (Prestack.prod (localSystems X W) (localSystems X W)).proj
      (Prestack.ranSpace X).proj) ?_
  · have e₁ : Prestack.Hom.points (ranPathsEnds X W) ≫
        pullback.snd (Prestack.prod (localSystems X W) (localSystems X W)).proj
          (Prestack.ranSpace X).proj = Prestack.Hom.points (ranPathsSubset X W) :=
      pullback.lift_snd _ _ _
    have e₂ : Prestack.Hom.points (ranPathsAlongEnds X W β) ≫
        pullback.snd (Prestack.prod (localSystems X W) (localSystems X W)).proj
          ((functorDeRham k).obj N).proj = Prestack.Hom.points (ranPathsAlongIndex X W β) :=
      pullback.lift_snd _ _ _
    rw [e₁, e₂]
    exact IsPullback.of_hasPullback _ _
  · refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))).symm
      have e₀ : Prestack.Hom.points (ranPathsAlongEnds X W β) ≫
          pullback.fst (Prestack.prod (localSystems X W) (localSystems X W)).proj
            ((functorDeRham k).obj N).proj = Prestack.Hom.points
              (ranPathsAlongBase X W β ≫ ranPathsEnds X W ≫ Prestack.prod.fst _ _) :=
        pullback.lift_fst _ _ _
      refine Eq.trans ?_ e₀.symm
      exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm
    · have e₁ : Prestack.Hom.points (ranPathsEnds X W) ≫
          pullback.snd (Prestack.prod (localSystems X W) (localSystems X W)).proj
            (Prestack.ranSpace X).proj = Prestack.Hom.points (ranPathsSubset X W) :=
        pullback.lift_snd _ _ _
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁)).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
      refine pullback.condition.trans ?_
      have e₂ : Prestack.Hom.points (ranPathsAlongEnds X W β) ≫
          pullback.snd (Prestack.prod (localSystems X W) (localSystems X W)).proj
            ((functorDeRham k).obj N).proj = Prestack.Hom.points (ranPathsAlongIndex X W β) :=
        pullback.lift_snd _ _ _
      exact (congrArg (· ≫ Prestack.Hom.points (familyMap X β)) e₂).symm.trans
        (Category.assoc _ _ _)
  · refine IsPullback.of_right (h₁₂ := pullback.fst
        (Prestack.prod (localSystems X W) (localSystems X W)).proj (Prestack.ranSpace X).proj)
      (v₁₃ := (Prestack.prod (localSystems X W) (localSystems X W)).proj)
      (h₂₂ := (Prestack.ranSpace X).proj) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    have e : Prestack.Hom.points ((timesDeRham (Prestack.prod (localSystems X W)
          (localSystems X W))).map β) ≫ pullback.fst _ (Prestack.ranSpace X).proj =
        pullback.fst _ ((functorDeRham k).obj N).proj :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    exact Eq.subst (motive := fun z => IsPullback z _ _ _) e.symm
      (Eq.subst (motive := fun z => IsPullback _ _ _ z)
        (Prestack.Hom.points_proj (familyMap X β)).symm (IsPullback.of_hasPullback _ _))

/-- A map to the product with the Ran space is given by its components. -/
theorem toProd_ext {T L R : Prestack k} {φ ψ : T ⟶ Prestack.prod L R}
    (h₁ : φ ≫ Prestack.prod.fst L R = ψ ≫ Prestack.prod.fst L R)
    (h₂ : φ ≫ Prestack.prod.snd L R = ψ ≫ Prestack.prod.snd L R) : φ = ψ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    (congrArg (fun m : T ⟶ L => Prestack.Hom.points m) h₁)
    (congrArg (fun m : T ⟶ R => Prestack.Hom.points m) h₂)))

/-- The first component of a map to a product. -/
theorem lift_component_fst {T L R : Prestack k} (a : T ⟶ L) (b : T ⟶ R) :
    Prestack.prod.lift a b ≫ Prestack.prod.fst L R = a :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- The second component of a map to a product. -/
theorem lift_component_snd {T L R : Prestack k} (a : T ⟶ L) (b : T ⟶ R) :
    Prestack.prod.lift a b ≫ Prestack.prod.snd L R = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

/-- A map of a product with a de Rham prestack keeps the first component. -/
theorem comp_timesDeRham_fst {T S : Prestack k} {F G : CommAlgCat.{u} k ⥤ Type u}
    (q : T ⟶ Prestack.prod S ((functorDeRham k).obj F)) (γ : F ⟶ G) :
    (q ≫ (timesDeRham S).map γ) ≫ Prestack.prod.fst S ((functorDeRham k).obj G) =
      q ≫ Prestack.prod.fst S ((functorDeRham k).obj F) :=
  (Category.assoc _ _ _).trans (congrArg (q ≫ ·) (timesDeRham_map_fst S γ))

/-- A map of a product with a de Rham prestack maps the second component. -/
theorem comp_timesDeRham_snd {T S : Prestack k} {F G : CommAlgCat.{u} k ⥤ Type u}
    (q : T ⟶ Prestack.prod S ((functorDeRham k).obj F)) (γ : F ⟶ G) :
    (q ≫ (timesDeRham S).map γ) ≫ Prestack.prod.snd S ((functorDeRham k).obj G) =
      (q ≫ Prestack.prod.snd S ((functorDeRham k).obj F)) ≫ (functorDeRham k).map γ :=
  (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (lift_component_snd _ _)).trans
    (Category.assoc _ _ _).symm)

/-- The first point, at the subset of `α`. -/
abbrev restrictedFst : ranPathsAlong X W β ⟶
    Prestack.prod (localSystems X W) (Prestack.ranSpace X) :=
  Prestack.prod.lift (ranPathsAlongBase X W β ≫ Prestack.fibreProduct.fst _ _ ≫
    Prestack.prod.fst _ _)
    (ranPathsAlongIndex X W β ≫ familyMap X α)

/-- The second point, at the subset of `α`. -/
abbrev restrictedSnd : ranPathsAlong X W β ⟶
    Prestack.prod (localSystems X W) (Prestack.ranSpace X) :=
  Prestack.prod.lift (ranPathsAlongBase X W β ≫ Prestack.fibreProduct.snd _ _ ≫
    Prestack.prod.fst _ _)
    (ranPathsAlongIndex X W β ≫ familyMap X α)

/-- The subsets of the first point. -/
theorem ranPathsAlongBase_parameter :
    (ranPathsAlongBase X W β).hom ≫
        pathFibreProduct.fst (ranEvaluation X W).hom (ranEvaluation X W).hom ≫
          (ranEvaluation X W).hom ≫ (ranSpreadProj X W).hom =
      (ranPathsAlongIndex X W β).hom ≫ (familyMap X β).hom := by
  refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom (ranPathsAlong_subset X W β))
  rw [ranPathsSubset, ← ranEvaluation_proj]
  rfl

/-- The values at an end, restricted. -/
theorem spreadRestrict_end
    (q : ranPathsAlong X W β ⟶ Prestack.prod (localSystems X W) (Prestack.ranSpace X))
    (hq : q ≫ Prestack.prod.snd _ _ = ranPathsAlongIndex X W β ≫ familyMap X β) (w) :
    pullback.lift (Prestack.Hom.points (q ≫ ranEvaluation X W))
        (Prestack.Hom.points (ranPathsAlongIndex X W β)) w ≫ spreadRestrict X W α β h =
      Prestack.Hom.points (Prestack.prod.lift (q ≫ Prestack.prod.fst _ _)
        (ranPathsAlongIndex X W β ≫ familyMap X α) ≫ ranEvaluation X W) := by
  rw [← ranEvaluation_spreadRestrict X W α β h (q ≫ Prestack.prod.fst _ _)]
  have e : q = Prestack.prod.lift (q ≫ Prestack.prod.fst _ _)
      (ranPathsAlongIndex X W β ≫ familyMap X β) :=
    toProd_ext (lift_component_fst _ _).symm (hq.trans (lift_component_snd _ _).symm)
  congr 1
  exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans ((congrArg (fun z : ranPathsAlong X W β ⟶
      Prestack.prod (localSystems X W) (Prestack.ranSpace X) =>
        Prestack.Hom.points (z ≫ ranEvaluation X W)) e).trans (pullback.lift_fst _ _ _).symm))
    ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

/-- The values of the first end restricted are those at the smaller subsets. -/
theorem restrictedFst_value (w) :
    pullback.lift ((ranPathsAlongBase X W β).hom ≫
          pathFibreProduct.fst (ranEvaluation X W).hom (ranEvaluation X W).hom ≫
            (ranEvaluation X W).hom).left
        (ranPathsAlongIndex X W β).hom.left w ≫ spreadRestrict X W α β h =
      (restrictedFst X W α β).hom.left ≫ (ranEvaluation X W).hom.left := by
  refine (spreadRestrict_end X W α β h
    (ranPathsAlongBase X W β ≫ Prestack.fibreProduct.fst _ _)
    ((Category.assoc _ _ _).trans (ranPathsAlong_subset X W β)) _).trans ?_
  exact congrArg (fun z : ranPathsAlong X W β ⟶ localSystems X W => Prestack.Hom.points
    (Prestack.prod.lift z (ranPathsAlongIndex X W β ≫ familyMap X α) ≫ ranEvaluation X W))
    (Category.assoc _ _ _)

/-- The second point lies at the same subset. -/
theorem ranPathsAlong_subset_snd :
    (ranPathsAlongBase X W β ≫ Prestack.fibreProduct.snd _ _) ≫ Prestack.prod.snd _ _ =
      ranPathsAlongIndex X W β ≫ familyMap X β := by
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans ?_ (pathFibreProduct.snd_parameter
    (Prestack.isDiscreteLeftFibration_functorDeRham _) (π := (ranSpreadProj X W).hom)
    (ranPathsAlongBase X W β).hom (ranPathsAlongIndex X W β).hom
    (ranPathsAlongBase_parameter X W β))
  rw [← ranEvaluation_proj]
  rfl

/-- The values of the second end restricted are those at the smaller subsets. -/
theorem restrictedSnd_value (w) :
    pullback.lift ((ranPathsAlongBase X W β).hom ≫
          pathFibreProduct.snd (ranEvaluation X W).hom (ranEvaluation X W).hom ≫
            (ranEvaluation X W).hom).left
        (ranPathsAlongIndex X W β).hom.left w ≫ spreadRestrict X W α β h =
      (restrictedSnd X W α β).hom.left ≫ (ranEvaluation X W).hom.left := by
  refine (spreadRestrict_end X W α β h
    (ranPathsAlongBase X W β ≫ Prestack.fibreProduct.snd _ _)
    (ranPathsAlong_subset_snd X W β) _).trans ?_
  exact congrArg (fun z : ranPathsAlong X W β ⟶ localSystems X W => Prestack.Hom.points
    (Prestack.prod.lift z (ranPathsAlongIndex X W β ≫ familyMap X α) ≫ ranEvaluation X W))
    (Category.assoc _ _ _)

/-- **Restriction of paths** to the smaller subsets. -/
def ranPathsRestrict : ranPathsAlong X W β ⟶ ranPaths X W :=
  ObjectProperty.homMk (pathFibreProduct.restrictPath (π := (ranSpreadProj X W).hom)
    (t := (familyMap X β).hom) (Prestack.isDiscreteLeftFibration_functorDeRham _)
    (ranPathsAlongBase X W β).hom (ranPathsAlongIndex X W β).hom
    (ranPathsAlongBase_parameter X W β) (spreadRestrict X W α β h)
    (spreadRestrict_algebra X W α β h) (restrictedFst X W α β).hom (restrictedSnd X W α β).hom
    (restrictedFst_value X W α β h _) (restrictedSnd_value X W α β h _))

/-- **Restriction lies over the smaller subsets.** -/
theorem ranPathsRestrict_ends :
    ranPathsRestrict X W α β h ≫ ranPathsEnds X W =
      ranPathsAlongEnds X W β ≫
        (timesDeRham (Prestack.prod (localSystems X W) (localSystems X W))).map α := by
  have h₁ : ranPathsRestrict X W α β h ≫ Prestack.fibreProduct.fst _ _ =
      restrictedFst X W α β :=
    ObjectProperty.hom_ext _ (pathFibreProduct.restrictPath_fst _ _ _ _ _
      (spreadRestrict_algebra X W α β h) _ _
      (restrictedFst_value X W α β h _) (restrictedSnd_value X W α β h _))
  have h₂ : ranPathsRestrict X W α β h ≫ Prestack.fibreProduct.snd _ _ =
      restrictedSnd X W α β :=
    ObjectProperty.hom_ext _ (pathFibreProduct.restrictPath_snd _ _ _ _ _
      (spreadRestrict_algebra X W α β h) _ _
      (restrictedFst_value X W α β h _) (restrictedSnd_value X W α β h _))
  refine toProd_ext ?_ ?_
  · refine Eq.trans ?_ ((comp_timesDeRham_fst _ α).trans (lift_component_fst _ _)).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_component_fst _ _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (lift_component_fst _ _)).symm))
    refine toProd_ext ?_ ?_
    · exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_component_fst _ _))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
          (lift_component_fst _ _)))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_component_fst _ _))).symm
    · exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_component_snd _ _))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
          (lift_component_fst _ _)))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_component_snd _ _))).symm
  · refine Eq.trans ?_ ((comp_timesDeRham_snd _ α).trans
      (congrArg (· ≫ _) (lift_component_snd _ _))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_component_snd _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (lift_component_snd _ _))

variable (e : finiteSubsets (Prestack.algebraPoints X) ⟶ N) (hα : e ≫ α = 𝟙 _) (hβ : e ≫ β = 𝟙 _)

include hβ in
/-- The index of the trivial enlargement. -/
theorem familyMap_section : (functorDeRham k).map e ≫ familyMap X β = 𝟙 _ :=
  ((functorDeRham k).map_comp e β).symm.trans
    ((congrArg (functorDeRham k).map hβ).trans ((functorDeRham k).map_id _))

/-- A path with the trivial enlargement of its subset. -/
def ranPathsSection : ranPaths X W ⟶ ranPathsAlong X W β :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (𝟙 _)
      (Prestack.Hom.points (ranPathsSubset X W ≫ (functorDeRham k).map e)) (by
        rw [Category.id_comp]
        refine congrArg Prestack.Hom.points (Eq.trans ?_
          (Category.assoc (ranPathsSubset X W) ((functorDeRham k).map e) (familyMap X β)).symm)
        exact ((congrArg (ranPathsSubset X W ≫ ·) (familyMap_section X β e hβ)).trans
          (Category.comp_id _)).symm))
    ((pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)))

/-- The trivial enlargement keeps the path. -/
theorem ranPathsSection_base :
    ranPathsSection X W β e hβ ≫ ranPathsAlongBase X W β = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- The index of a trivial enlargement. -/
theorem ranPathsSection_index :
    ranPathsSection X W β e hβ ≫ ranPathsAlongIndex X W β =
      ranPathsSubset X W ≫ (functorDeRham k).map e :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

/-- The ends of a trivial enlargement. -/
theorem ranPathsSection_ends :
    ranPathsSection X W β e hβ ≫ ranPathsAlongEnds X W β =
      ranPathsEnds X W ≫
        (timesDeRham (Prestack.prod (localSystems X W) (localSystems X W))).map e := by
  refine toProd_ext ?_ ?_
  · refine Eq.trans ?_ (comp_timesDeRham_fst _ e).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_component_fst _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ranPathsSection_base X W β e hβ)).trans (Category.id_comp _))
  · refine Eq.trans ?_ ((comp_timesDeRham_snd _ e).trans
      (congrArg (· ≫ _) (lift_component_snd _ _))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_component_snd _ _)).trans ?_)
    exact ranPathsSection_index X W β e hβ

include hα in
/-- The trivial enlargement restricts trivially. -/
theorem ranPathsSection_restrict :
    ranPathsSection X W β e hβ ≫ ranPathsRestrict X W α β h = 𝟙 _ := by
  have hs := familyMap_section X α e hα
  have hb := congrArg InducedCategory.Hom.hom (ranPathsSection_base X W β e hβ)
  have hi := congrArg InducedCategory.Hom.hom (ranPathsSection_index X W β e hβ)
  have hsub : ranPathsSection X W β e hβ ≫ ranPathsAlongIndex X W β ≫ familyMap X α =
      ranPathsSubset X W :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ familyMap X α)
      (ranPathsSection_index X W β e hβ)).trans ((Category.assoc _ _ _).trans
        ((congrArg (ranPathsSubset X W ≫ ·) hs).trans (Category.comp_id _))))
  have hx : ranPathsSection X W β e hβ ≫ restrictedFst X W α β = Prestack.fibreProduct.fst _ _ := by
    refine toProd_ext ?_ ?_
    · rw [Category.assoc, (lift_component_fst _ _), ← Category.assoc, ranPathsSection_base,
        Category.id_comp]
    · rw [Category.assoc, (lift_component_snd _ _), hsub]
  have hy : ranPathsSection X W β e hβ ≫ restrictedSnd X W α β = Prestack.fibreProduct.snd _ _ := by
    refine toProd_ext ?_ ?_
    · rw [Category.assoc, (lift_component_fst _ _), ← Category.assoc, ranPathsSection_base,
        Category.id_comp]
    · rw [Category.assoc, (lift_component_snd _ _), hsub]
      refine ObjectProperty.hom_ext _ ?_
      change pathFibreProduct.fst _ _ ≫ _ = pathFibreProduct.snd _ _ ≫ _
      have hev : (Prestack.prod.snd (localSystems X W) (Prestack.ranSpace X)).hom =
          (ranEvaluation X W).hom ≫ (ranSpreadProj X W).hom :=
        congrArg InducedCategory.Hom.hom (ranEvaluation_proj X W).symm
      rw [hev]
      refine (pathFibreProduct.snd_parameter (Prestack.isDiscreteLeftFibration_functorDeRham _)
        (t := 𝟙 _) (π := (ranSpreadProj X W).hom) (𝟙 _) _
        (Category.comp_id _).symm).symm.trans ?_
      exact Category.id_comp _
  refine ObjectProperty.hom_ext _ ?_
  refine (pathFibreProduct.comp_restrictPath_eq_self _ _ _ _ _
    (spreadRestrict_algebra X W α β h) _ _
    (restrictedFst_value X W α β h _) (restrictedSnd_value X W α β h _)
    ((functorDeRham k).map e).hom
    (congrArg InducedCategory.Hom.hom (familyMap_section X β e hβ))
    (section_spreadRestrict X W α β h e hα hβ)
    (ranPathsSection X W β e hβ).hom ?_ ?_ ?_).trans hb
  · refine Eq.trans hi ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) hb).trans (Category.id_comp _)).symm
    rw [ranPathsSubset, ← ranEvaluation_proj]
    rfl
  · exact (congrArg InducedCategory.Hom.hom hx).trans
      ((congrArg (· ≫ _) hb).trans (Category.id_comp _)).symm
  · exact (congrArg InducedCategory.Hom.hom hy).trans
      ((congrArg (· ≫ _) hb).trans (Category.id_comp _)).symm

end LanglandsSpectral

end
