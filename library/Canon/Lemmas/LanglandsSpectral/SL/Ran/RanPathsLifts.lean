import Canon.Lemmas.LanglandsSpectral.SL.PathLifts
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanKernel

/-!
# Paths of local systems as isomorphisms near all finite subsets

A path between two maps out of `X_dR` restricts to the formal neighbourhoods of all finite
subsets: the map from the paths of `Maps(X_dR, W)` times the Ran space to the paths over it,
extending the constant paths.  On lifts of a prestack over the pairs it is restriction
(Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3).

## Main definitions and results

* `LanglandsSpectral.pathsEnds W`: the paths of `W` over the pairs of points.
* `LanglandsSpectral.ranConstantPaths X W`: restriction of paths to all finite subsets, with
  `LanglandsSpectral.ranConstantPaths_ends`.
* `LanglandsSpectral.ranPathsOfLifts X W τ`: restriction on lifts of `τ`.
* `LanglandsSpectral.leftFibrations_ranPathsEnds`: the paths over the Ran space form a left
  fibration over the two maps and the subset.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Limits Simplicial
open InfinityCat DerivedGeometry LanglandsStatement SSet

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The ends of a path of a prestack. -/
def pathsEnds (W : Prestack k) : Prestack.fibreProduct (𝟙 W) (𝟙 W) ⟶ Prestack.prod W W :=
  ObjectProperty.homMk (Over.homMk (pathFibreProduct.pairs (𝟙 W.obj) (𝟙 W.obj))
    ((congrArg (_ ≫ ·) pullback.condition.symm).trans (pathFibreProduct.pairs_hom _ _)))

/-- The first end. -/
theorem pathsEnds_fst (W : Prestack k) :
    pathsEnds W ≫ Prestack.prod.fst W W = Prestack.fibreProduct.fst _ _ := rfl

/-- The second end. -/
theorem pathsEnds_snd (W : Prestack k) :
    pathsEnds W ≫ Prestack.prod.snd W W = Prestack.fibreProduct.snd _ _ := rfl

/-- The first component, followed by a map. -/
theorem lift_fst_comp {T L R Z : Prestack k} (a : T ⟶ L) (b : T ⟶ R) (m : L ⟶ Z) :
    Prestack.prod.lift a b ≫ Prestack.prod.fst L R ≫ m = a ≫ m :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (lift_component_fst a b))

/-- The second component, followed by a map. -/
theorem lift_snd_comp {T L R Z : Prestack k} (a : T ⟶ L) (b : T ⟶ R) (m : R ⟶ Z) :
    Prestack.prod.lift a b ≫ Prestack.prod.snd L R ≫ m = b ≫ m :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (lift_component_snd a b))

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The paths of `Maps(X_dR, W)`. -/
abbrev systemsPaths : Prestack k :=
  Prestack.fibreProduct (𝟙 (localSystems X W)) (𝟙 (localSystems X W))

/-- The path of values at a finite subset. -/
def ranConstantPathsValue :
    (Prestack.prod (systemsPaths X W) (Prestack.ranSpace X)).points ⊗ Δ[1] ⟶
      (ranSpread X W).points :=
  pullback.lift
      ((pullback.fst (systemsPaths X W).proj (Prestack.ranSpace X).proj ▷ Δ[1]) ≫
        pathFibreProduct.homotopy (𝟙 (localSystems X W).obj) (𝟙 (localSystems X W).obj))
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathFibreProduct.homotopy_hom _ _)).trans
        (whiskerRight_fst_assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm)) ≫
    Prestack.Hom.points (ranEvaluation X W)

/-- The paths of values lie over constant paths of algebras. -/
theorem ranConstantPathsValue_proj :
    ranConstantPathsValue X W ≫ (ranSpread X W).proj =
      CartesianMonoidalCategory.fst _ _ ≫
        (Prestack.prod (systemsPaths X W) (Prestack.ranSpace X)).proj := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj _)).trans ?_)
  exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- An end of the path of values. -/
theorem ranConstantPathsValue_end (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (e : systemsPaths X W ⟶ localSystems X W)
    (h : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) ≫
      pathFibreProduct.homotopy (𝟙 (localSystems X W).obj) (𝟙 (localSystems X W).obj) =
        Prestack.Hom.points e) :
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) ≫ ranConstantPathsValue X W =
      Prestack.Hom.points (Prestack.prod.map e (𝟙 (Prestack.ranSpace X)) ≫ ranEvaluation X W) := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)).trans (pullback.lift_fst _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
    apply CartesianMonoidalCategory.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_fst _ _)).trans ?_)
      refine (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (Category.comp_id _))).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_snd _ _)).trans ?_)
      exact (lift_snd _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (lift_snd _ _)).trans (comp_const _ _))).symm
  · refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)).trans (pullback.lift_snd _ _ _).symm
    exact (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The first end of the path of values. -/
theorem ranConstantPathsValue_fst : SSet.ι₀ ≫ ranConstantPathsValue X W =
    (Prestack.prod.map (Prestack.fibreProduct.fst (𝟙 (localSystems X W)) (𝟙 (localSystems X W)))
      (𝟙 (Prestack.ranSpace X))).hom.left ≫ (ranEvaluation X W).hom.left := by
  exact ranConstantPathsValue_end X W _ (Prestack.fibreProduct.fst _ _)
    ((pathFibreProduct.ι₀_homotopy _ _).trans (Category.comp_id _))

/-- The second end of the path of values. -/
theorem ranConstantPathsValue_snd : SSet.ι₁ ≫ ranConstantPathsValue X W =
    (Prestack.prod.map (Prestack.fibreProduct.snd (𝟙 (localSystems X W)) (𝟙 (localSystems X W)))
      (𝟙 (Prestack.ranSpace X))).hom.left ≫ (ranEvaluation X W).hom.left := by
  exact ranConstantPathsValue_end X W _ (Prestack.fibreProduct.snd _ _)
    ((pathFibreProduct.ι₁_homotopy _ _).trans (Category.comp_id _))

/-- **Restriction of paths to all finite subsets.** -/
def ranConstantPaths :
    Prestack.prod (systemsPaths X W) (Prestack.ranSpace X) ⟶ ranPaths X W :=
  ObjectProperty.homMk (pathFibreProduct.ofPath
    (Prestack.prod.map (Prestack.fibreProduct.fst _ _) (𝟙 (Prestack.ranSpace X))).hom
    (Prestack.prod.map (Prestack.fibreProduct.snd _ _) (𝟙 (Prestack.ranSpace X))).hom
    (ranConstantPathsValue X W) (ranConstantPathsValue_proj X W)
    (ranConstantPathsValue_fst X W) (ranConstantPathsValue_snd X W))

/-- Restriction keeps the two ends and the subset. -/
theorem ranConstantPaths_ends :
    ranConstantPaths X W ≫ ranPathsEnds X W =
      Prestack.prod.map (pathsEnds (localSystems X W)) (𝟙 (Prestack.ranSpace X)) := by
  have h₁ : ranConstantPaths X W ≫ Prestack.fibreProduct.fst _ _ =
      Prestack.prod.map (Prestack.fibreProduct.fst _ _) (𝟙 (Prestack.ranSpace X)) :=
    ObjectProperty.hom_ext _ (pathFibreProduct.ofPath_fst _ _ _ (ranConstantPathsValue_proj X W)
      (ranConstantPathsValue_fst X W) (ranConstantPathsValue_snd X W))
  have h₂ : ranConstantPaths X W ≫ Prestack.fibreProduct.snd _ _ =
      Prestack.prod.map (Prestack.fibreProduct.snd _ _) (𝟙 (Prestack.ranSpace X)) :=
    ObjectProperty.hom_ext _ (pathFibreProduct.ofPath_snd _ _ _ (ranConstantPathsValue_proj X W)
      (ranConstantPathsValue_fst X W) (ranConstantPathsValue_snd X W))
  refine toProd_ext (toProd_ext ?_ ?_) ?_
  · simp only [ranPathsEnds, Prestack.prod.map, Category.assoc, lift_component_fst,
      pathsEnds_fst]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      (lift_component_fst _ _))
  · simp only [ranPathsEnds, Prestack.prod.map, Category.assoc, lift_component_fst,
      lift_component_snd, pathsEnds_snd]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (lift_component_fst _ _))
  · simp only [ranPathsEnds, Prestack.prod.map, Category.assoc, lift_component_snd]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      (lift_component_snd _ _))

variable {X W} {T : Prestack k}
  (τ : T ⟶ Prestack.prod (localSystems X W) (localSystems X W))

/-- The map to the pairs, times the Ran space. -/
abbrev timesRan : Prestack.prod T (Prestack.ranSpace X) ⟶
    Prestack.prod (Prestack.prod (localSystems X W) (localSystems X W)) (Prestack.ranSpace X) :=
  Prestack.prod.map τ (𝟙 (Prestack.ranSpace X))

/-- **Restriction to all finite subsets of lifts to the paths.** -/
def ranPathsOfLifts :
    mapOver (Prestack.Hom.points τ) (Prestack.Hom.points (pathsEnds (localSystems X W))) ⟶
      mapOver (Prestack.Hom.points (timesRan τ)) (Prestack.Hom.points (ranPathsEnds X W)) :=
  mapOver.curry _ _
    (pullback.lift
      ((pullback.fst T.proj (Prestack.ranSpace X).proj ▷ _) ≫ mapOver.ev _ _)
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (((congrArg (_ ≫ ·) (Prestack.Hom.points_proj (pathsEnds (localSystems X W))).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (mapOver.ev_comp _ _)))).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj τ))))).trans
        (whiskerRight_fst_assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm)) ≫
      Prestack.Hom.points (ranConstantPaths X W))
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (congrArg Prestack.Hom.points (ranConstantPaths_ends X W))).trans (pullback.hom_ext ?_ ?_))
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
        refine ((congrArg (_ ≫ ·) (mapOver.ev_comp _ _)).trans
          (whiskerRight_fst_assoc _ _ _)).trans ?_
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
        refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (pullback.lift_snd _ _ _)).trans ?_
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))).symm)

variable (X W)

/-- The first and second map with the same subset. -/
def sameSubset : Prestack.prod (Prestack.prod (localSystems X W) (localSystems X W))
      (Prestack.ranSpace X) ⟶
    Prestack.prod (Prestack.prod (localSystems X W) (Prestack.ranSpace X))
      (Prestack.prod (localSystems X W) (Prestack.ranSpace X)) :=
  Prestack.prod.lift (Prestack.prod.map (Prestack.prod.fst _ _) (𝟙 _))
    (Prestack.prod.map (Prestack.prod.snd _ _) (𝟙 _))

/-- Nothing is lost. -/
instance mono_sameSubset : Mono (Prestack.Hom.points (sameSubset X W)) := by
  let π₁ := Prestack.prod.fst (Prestack.prod (localSystems X W) (Prestack.ranSpace X))
    (Prestack.prod (localSystems X W) (Prestack.ranSpace X))
  let π₂ := Prestack.prod.snd (Prestack.prod (localSystems X W) (Prestack.ranSpace X))
    (Prestack.prod (localSystems X W) (Prestack.ranSpace X))
  have key : ∀ {Z : Prestack k}
      (g : Prestack.prod (Prestack.prod (localSystems X W) (localSystems X W))
        (Prestack.ranSpace X) ⟶ Z) (g' : Prestack.prod (Prestack.prod (localSystems X W)
          (Prestack.ranSpace X)) (Prestack.prod (localSystems X W) (Prestack.ranSpace X)) ⟶ Z),
      sameSubset X W ≫ g' = g → ∀ {S : SSet.{u + 1}} {a b : S ⟶ _},
      a ≫ Prestack.Hom.points (sameSubset X W) = b ≫ Prestack.Hom.points (sameSubset X W) →
        a ≫ Prestack.Hom.points g = b ≫ Prestack.Hom.points g := by
    intro Z g g' e S a b h
    subst e
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))
  refine ⟨fun {S} a b h ↦ pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_⟩
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact key (Prestack.prod.fst _ _ ≫ Prestack.prod.fst _ _) (π₁ ≫ Prestack.prod.fst _ _)
      (by simp only [sameSubset, π₁, Prestack.prod.map, lift_component_fst,
        lift_fst_comp]) h
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact key (Prestack.prod.fst _ _ ≫ Prestack.prod.snd _ _) (π₂ ≫ Prestack.prod.fst _ _)
      (by simp only [sameSubset, π₂, Prestack.prod.map, lift_component_fst,
        lift_snd_comp]) h
  · exact key (Prestack.prod.snd _ _) (π₁ ≫ Prestack.prod.snd _ _)
      (by simp only [sameSubset, π₁, Prestack.prod.map, lift_fst_comp,
        lift_component_snd, Category.comp_id]) h

/-- The ends of the paths over the Ran space share their subset. -/
theorem ranPathsEnds_sameSubset :
    Prestack.Hom.points (ranPathsEnds X W ≫ sameSubset X W) =
      pathFibreProduct.pairs (ranEvaluation X W).hom (ranEvaluation X W).hom := by
  have hs : Prestack.fibreProduct.snd (ranEvaluation X W) (ranEvaluation X W) ≫
      Prestack.prod.snd _ _ = ranPathsSubset X W := by
    refine ObjectProperty.hom_ext _ ?_
    have e := pathFibreProduct.snd_parameter (f := (ranEvaluation X W).hom)
      (g := (ranEvaluation X W).hom) (Prestack.isDiscreteLeftFibration_functorDeRham _)
      (t := 𝟙 _) (π := (ranSpreadProj X W).hom) (𝟙 _) _ (Category.comp_id _).symm
    refine (Category.id_comp _).symm.trans ?_
    rw [ranPathsSubset, ← ranEvaluation_proj]
    exact e.trans ((Category.comp_id _).trans (Category.id_comp _))
  have h : ranPathsEnds X W ≫ sameSubset X W =
      Prestack.prod.lift (Prestack.fibreProduct.fst _ _) (Prestack.fibreProduct.snd _ _) := by
    refine toProd_ext (toProd_ext ?_ ?_) (toProd_ext ?_ ?_)
    · refine Eq.trans ?_ (congrArg (· ≫ _) (lift_component_fst _ _)).symm
      simp only [sameSubset, ranPathsEnds, Prestack.prod.map, Category.assoc, lift_fst_comp,
        lift_component_fst]
    · refine Eq.trans ?_ (congrArg (· ≫ _) (lift_component_fst _ _)).symm
      simp only [sameSubset, ranPathsEnds, Prestack.prod.map, Category.assoc, Category.comp_id,
        lift_fst_comp, lift_component_snd]
    · refine Eq.trans ?_ (congrArg (· ≫ _) (lift_component_snd _ _)).symm
      simp only [sameSubset, ranPathsEnds, Prestack.prod.map, Category.assoc, lift_fst_comp,
        lift_component_fst, lift_component_snd]
    · refine Eq.trans ?_ ((congrArg (· ≫ _) (lift_component_snd _ _)).trans hs).symm
      simp only [sameSubset, ranPathsEnds, ranPathsSubset, Prestack.prod.map, Category.assoc,
        Category.comp_id, lift_component_snd]
  rw [h]
  refine pullback.hom_ext ?_ ?_
  · exact (pullback.lift_fst _ _ _).trans (pathFibreProduct.pairs_fst _ _).symm
  · exact (pullback.lift_snd _ _ _).trans (pathFibreProduct.pairs_snd _ _).symm

/-- **The paths over the Ran space are a left fibration over their ends and subset.** -/
theorem leftFibrations_ranPathsEnds :
    SSet.leftFibrations (Prestack.Hom.points (ranPathsEnds X W)) := by
  have h := pathFibreProduct.leftFibrations_pairs (ranEvaluation X W).hom (ranEvaluation X W).hom
    (ranSpread X W).property
  have e : Prestack.Hom.points (ranPathsEnds X W) ≫ Prestack.Hom.points (sameSubset X W) =
      pathFibreProduct.pairs (ranEvaluation X W).hom (ranEvaluation X W).hom :=
    ranPathsEnds_sameSubset X W
  exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (IsPullback.of_isLimit' ⟨(Category.id_comp _).trans e.symm⟩
      (PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ Category.comp_id _)
        (fun s ↦ (cancel_mono (Prestack.Hom.points (sameSubset X W))).1
          ((Category.assoc _ _ _).trans ((congrArg (s.fst ≫ ·) e).trans s.condition)))
        (fun s m h₁ _ ↦ (Category.comp_id _).symm.trans h₁))) h

end LanglandsSpectral

end
