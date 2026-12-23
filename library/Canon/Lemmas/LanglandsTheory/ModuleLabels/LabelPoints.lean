import Canon.Lemmas.LanglandsTheory.ModuleLabels.Restriction
import Canon.Lemmas.LanglandsTheory.ModuleLabels.Tuples

/-!
# Spectral points over the identity of the module with labels

A point of the spectral spaces over the identity of the module with `n` labels is a point of the
prestack of local systems with a tuple of `n` points of the curve: the resulting map to the dg
points of that prestack lifts against every boundary.

## Main definitions and results

* `LanglandsTheory.ModuleLabels.labelPointsToDgPoints`: the map.
* `LanglandsTheory.ModuleLabels.hasLiftingProperty_labelPointsToDgPoints`: it is a trivial fibration.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.ModuleLabels

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The points over the identity of the module with `n` labels, with their dg algebras. -/
abbrev labelPoints : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm (labelIdentity n)) : Δ[0] ⟶ nerve HeckeOperation.{u})
    (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W)

/-- Such a point as a point of the spectral spaces. -/
abbrev labelPoints.toPoints : labelPoints X W n ⟶ (localSystemPoints X W).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- The dg algebra of such a point. -/
abbrev labelPoints.toDGAlgebra : labelPoints X W n ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- Its operation is the identity of the module. -/
theorem labelPoints.toPoints_operations :
    (labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom) ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm (labelIdentity n)) :=
  (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (pullback.condition.symm.trans (SSet.comp_const _ _)))

/-- The dg algebra presents the algebra. -/
theorem labelPoints.toPoints_toAlgebras :
    labelPoints.toPoints X W n ≫ localSystemPoints.toAlgebras X W =
      labelPoints.toDGAlgebra X W n ≫ toAnimated k :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.condition
    (f := localSystemPoints.toAlgebras X W) (g := toAnimated k))).trans (Category.assoc _ _ _).symm)

/-- The tuple of points of the curve of such a point. -/
def labelPoints.toTuples : labelPoints X W n ⟶ (tuplesDeRham X (ULift.{u} (Fin n))).points :=
  (exists_eq_labelTuples X n _ (labelPoints.toPoints_operations X W n)).choose

/-- It is the tuple of the spectral point. -/
theorem labelPoints.toTuples_labelTuples :
    labelPoints.toTuples X W n ≫ labelTuples X n =
      labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom :=
  (exists_eq_labelTuples X n _ (labelPoints.toPoints_operations X W n)).choose_spec

/-- Their tuples have module output. -/
theorem labelPoints.hasModuleOutput :
    HasModuleOutput (labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom) :=
  HasModuleOutput.of_const (outputSlot_labelIdentity n) (labelPoints.toPoints_operations X W n)

/-- The local system of such a point. -/
abbrev labelPoints.toLocalSystem :
    Over.mk ((labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom) ≫
      heckeTuples.toAlgebras X) ⟶ (localSystems X W).obj :=
  restrictToCurve (labelPoints.hasModuleOutput X W n)
    (Over.homMk (U := Over.mk (labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom))
      (labelPoints.toPoints X W n) rfl)

/-- Its algebra is that of the tuple. -/
theorem labelPoints.toTuples_proj :
    labelPoints.toTuples X W n ≫ (tuplesDeRham X (ULift.{u} (Fin n))).proj =
      labelPoints.toPoints X W n ≫ localSystemPoints.toAlgebras X W := by
  rw [← labelTuples_toAlgebras X n, ← Category.assoc, labelPoints.toTuples_labelTuples]
  exact Category.assoc _ _ _

/-- The local system and the tuple of such a point lie over one algebra. -/
theorem labelPoints.toLocalSystem_proj :
    (labelPoints.toLocalSystem X W n).left ≫ (localSystems X W).proj =
      labelPoints.toTuples X W n ≫ (tuplesDeRham X (ULift.{u} (Fin n))).proj :=
  (Over.w (labelPoints.toLocalSystem X W n)).trans ((Category.assoc _ _ _).trans
    (labelPoints.toTuples_proj X W n).symm)

/-- Such a point as a point of the local systems with a tuple. -/
def labelPointsToTuples :
    labelPoints X W n ⟶ (localSystemsWithTuples X W (ULift.{u} (Fin n))).points :=
  pullback.lift (labelPoints.toLocalSystem X W n).left (labelPoints.toTuples X W n)
    (labelPoints.toLocalSystem_proj X W n)

/-- It keeps the algebra. -/
theorem labelPointsToTuples_proj :
    labelPointsToTuples X W n ≫ (localSystemsWithTuples X W (ULift.{u} (Fin n))).proj =
      labelPoints.toDGAlgebra X W n ≫ toAnimated k :=
  ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
    (labelPoints.toTuples_proj X W n))).trans (labelPoints.toPoints_toAlgebras X W n)

/-- Such a point as a dg point of the prestack of local systems with a tuple. -/
def labelPointsToDgPoints :
    labelPoints X W n ⟶ Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :=
  SSet.Subcomplex.lift (lift (labelPointsToTuples X W n) (labelPoints.toDGAlgebra X W n)) (by
    rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (labelPointsToTuples_proj X W n) d) x)

/-- It keeps the dg algebra. -/
theorem labelPointsToDgPoints_algebra :
    labelPointsToDgPoints X W n ≫
        Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n))) =
      labelPoints.toDGAlgebra X W n :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- **The points over the identity of the module with labels are the dg points of local systems
with a tuple.** -/
theorem hasLiftingProperty_labelPointsToDgPoints (m : ℕ) :
    HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u + 1}).Subcomplex).ι
      (labelPointsToDgPoints X W n) := by
  refine ⟨fun {b y} sq => ?_⟩
  let C : (Δ[m] : SSet.{u + 1}).Subcomplex := ∂Δ[m]
  let P := localSystemsWithTuples X W (ULift.{u} (Fin n))
  let y₁ : (Δ[m] : SSet.{u + 1}) ⟶ P.points := y ≫ (Prestack.dgPoints P).ι ≫ fst _ _
  let δ := y ≫ Prestack.dgPoints.algebra P
  let s := y₁ ≫ pullback.fst (localSystems X W).proj (tuplesDeRham X (ULift.{u} (Fin n))).proj
  let τ := y₁ ≫ pullback.snd (localSystems X W).proj (tuplesDeRham X (ULift.{u} (Fin n))).proj
  have hτδ : τ ≫ (tuplesDeRham X (ULift.{u} (Fin n))).proj = δ ≫ toAnimated k :=
    (Category.assoc _ _ _).trans
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => by exact (y.app d x).2))
  have hσ := hasModuleOutput_comp_labelTuples X n τ
  let σ := τ ≫ labelTuples X n
  have hs : s ≫ (localSystems X W).proj = σ ≫ heckeTuples.toAlgebras X :=
    (Category.assoc _ _ _).trans ((congrArg (y₁ ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (τ ≫ ·) (labelTuples_toAlgebras X n)).symm.trans
        (Category.assoc _ _ _).symm)))
  have hb : b ≫ labelPointsToTuples X W n = C.ι ≫ y₁ := by
    have h := congrArg (· ≫ (Prestack.dgPoints P).ι ≫ fst _ _) sq.w
    refine Eq.trans ?_ (h.trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (b ≫ ·) ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)).symm
  have hbs : b ≫ (labelPoints.toLocalSystem X W n).left = C.ι ≫ s :=
    (congrArg (b ≫ ·) (pullback.lift_fst _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hb).trans (Category.assoc _ _ _)))
  have hbτ : b ≫ labelPoints.toTuples X W n = C.ι ≫ τ :=
    (congrArg (b ≫ ·) (pullback.lift_snd _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hb).trans (Category.assoc _ _ _)))
  have hbσ : b ≫ labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom = C.ι ≫ σ := by
    rw [← labelPoints.toTuples_labelTuples, ← Category.assoc, hbτ]
    exact Category.assoc _ _ _
  let b' : Over.mk (C.ι ≫ σ) ⟶ localSystemPoints X W :=
    Over.homMk (b ≫ labelPoints.toPoints X W n) ((Category.assoc _ _ _).trans hbσ)
  let ŷ : Over.mk (σ ≫ heckeTuples.toAlgebras X) ⟶ (localSystems X W).obj := Over.homMk s hs
  have hb' : restrictToCurve (hσ.comp C.ι) b' = (Over.homMk C.ι (Category.assoc _ _ _).symm :
      Over.mk ((C.ι ≫ σ) ≫ heckeTuples.toAlgebras X) ⟶
        Over.mk (σ ≫ heckeTuples.toAlgebras X)) ≫ ŷ := by
    refine Over.OverMorphism.ext ?_
    refine ((restrictToCurve_left_congr hbσ ((labelPoints.hasModuleOutput X W n).comp b) _
      ((Over.homMk b rfl : Over.mk (b ≫ labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom) ⟶
        Over.mk (labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom)) ≫
        Over.homMk (labelPoints.toPoints X W n) rfl) b' rfl).symm.trans ?_).trans hbs
    exact congrArg CommaMorphism.left
      (restrictToCurve_natural (labelPoints.hasModuleOutput X W n) b _)
  obtain ⟨l, hlb, hly⟩ := exists_restrictToCurve_lift hσ C b' ŷ hb'
  have hl : l.left ≫ (localSystemPoints X W).hom = σ := Over.w l
  have halg : l.left ≫ localSystemPoints.toAlgebras X W = δ ≫ toAnimated k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans ((Category.assoc _ _ _).trans
      ((congrArg (τ ≫ ·) (labelTuples_toAlgebras X n)).trans hτδ)))
  have hop : l.left ≫ localSystemPoints.toOperation X W =
      SSet.const (nerveEquiv.symm (labelIdentity n)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans ((Category.assoc _ _ _).trans
      ((congrArg (τ ≫ ·) (labelTuples_operations X n)).trans (SSet.comp_const _ _))))
  let L : (Δ[m] : SSet.{u + 1}) ⟶ labelPoints X W n :=
    pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (pullback.lift l.left δ halg)
      ((SSet.const_comp _ _).trans (hop.symm.trans
        ((congrArg (· ≫ localSystemPoints.toOperation X W) (pullback.lift_fst _ _ halg)).symm.trans
          (Category.assoc _ _ _))))
  have hL₁ : L ≫ labelPoints.toPoints X W n = l.left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_fst _ _ _))
  have hL₂ : L ≫ labelPoints.toDGAlgebra X W n = δ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))
  have hLσ : L ≫ labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom = σ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL₁).trans hl)
  have hLτ : L ≫ labelPoints.toTuples X W n = τ := by
    rw [← cancel_mono (labelTuples X n), Category.assoc, labelPoints.toTuples_labelTuples]
    exact hLσ
  have hLs : L ≫ (labelPoints.toLocalSystem X W n).left = s := by
    refine ((congrArg CommaMorphism.left
      (restrictToCurve_natural (labelPoints.hasModuleOutput X W n) L _)).symm.trans ?_).trans
        (congrArg CommaMorphism.left hly)
    exact restrictToCurve_left_congr hLσ ((labelPoints.hasModuleOutput X W n).comp L) _ _ l hL₁
  refine ⟨⟨⟨L, pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (pullback.hom_ext ?_ ?_), ?_⟩⟩⟩
  · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (C.ι ≫ ·) hL₁).trans ((congrArg CommaMorphism.left hlb).trans
        (Category.assoc _ _ _).symm)))
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (C.ι ≫ ·) hL₂).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.w).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (labelPointsToDgPoints_algebra X W n)).trans
        (Category.assoc _ _ _).symm)))
  · refine (cancel_mono (Prestack.dgPoints P).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (lift_fst _ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact pullback.hom_ext ((Category.assoc _ _ _).trans
        ((congrArg (L ≫ ·) (pullback.lift_fst _ _ _)).trans hLs))
        ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (pullback.lift_snd _ _ _)).trans hLτ))
    · refine (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (lift_snd _ _)).trans (hL₂.trans ?_))
      exact (Category.assoc _ _ _).symm

end LanglandsTheory.ModuleLabels

end
