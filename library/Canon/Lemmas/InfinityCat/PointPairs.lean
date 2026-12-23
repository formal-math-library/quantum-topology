import Canon.Lemmas.InfinityCat.BilinearDomain.Basic
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows

/-!
# The pairs of two copies of the point

The point is a module over itself, whose objects are the sets with a marked point.  A pair of
objects over one set of acting points is a set with two marked points.

## Main definitions and results

* `InfinityCat.PointPairs`, `InfinityCat.PointPairs.set`
* `InfinityCat.PointPairs.exists_section`
* `InfinityCat.PointPairs.fstArrow_eq`, `InfinityCat.PointPairs.sndArrow_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The point, as a module over itself through the identity. -/
noncomputable abbrev PointPairs.Object : SSet.{u} :=
  pullback (selfModule.toAlgebra (𝟙 NFin.{u})) (𝟙 NFin)

namespace PointPairs.Object

/-- The set with a marked point. -/
noncomputable abbrev toBase : PointPairs.Object.{u} ⟶ NMarked.{u} Unit :=
  pullback.fst _ _ ≫ selfModule.toBase (𝟙 NFin)

/-- The points that act. -/
noncomputable abbrev toAlgebra : PointPairs.Object.{u} ⟶ NFin.{u} :=
  pullback.snd _ _

/-- The edge of an object forgets the marked point. -/
theorem arrow_eq : selfModule.arrow (𝟙 NFin.{u}) =
    selfModule.toBase (𝟙 NFin.{u}) ≫ NMarked.forgetMarkedArrow := by
  refine Eq.trans ?_ pullback.condition
  exact congrArg (pullback.fst _ _ ≫ ·) (by rw [CategoryTheory.Functor.map_id, Category.comp_id])

/-- The points that act are those of the set. -/
theorem toAlgebra_eq : toAlgebra.{u} = toBase ≫ NMarked.collapse := by
  have h₁ := selfModule.toAlgebra_comp (𝟙 NFin.{u})
  have h₂ := pullback.condition (f := selfModule.toAlgebra (𝟙 NFin.{u})) (g := 𝟙 NFin)
  rw [Category.comp_id] at h₁ h₂
  exact h₂.symm.trans ((congrArg (pullback.fst _ _ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)

end PointPairs.Object

/-- The pairs of two copies of the point. -/
noncomputable abbrev PointPairs : SSet.{u} :=
  modulePairs PointPairs.Object.toBase.{u} PointPairs.Object.toAlgebra PointPairs.Object.toBase
    PointPairs.Object.toAlgebra

namespace PointPairs

/-- The set with two marked points of a pair. -/
noncomputable abbrev set : PointPairs.{u} ⟶ NMarked.{u} (Fin 2) :=
  bilinearDomain.toBase _ _ _ _

/-- Renaming the marked points keeps the pointed set. -/
theorem relabel_collapse (φ : Fin 2 → Option Unit) :
    NMarked.relabel.{u} φ ≫ NMarked.collapse = NMarked.collapse :=
  congrArg nerveMap (MarkedFin.relabel_collapse φ)

/-- Every set with two marked points is that of a pair. -/
theorem exists_section : ∃ c : NMarked.{u} (Fin 2) ⟶ PointPairs.{u}, c ≫ set = 𝟙 _ := by
  have : IsIso (coCartesianArrows (𝟙 NFin.{u})).ι := by
    rw [show coCartesianArrows (𝟙 NFin.{u}) = ⊤ from
      eq_top_iff.2 fun Δ x _ => fun w => isCoCartesianEdge_id _]
    infer_instance
  let s := selfModule.toBase (𝟙 NFin.{u})
  have : IsIso s := inferInstanceAs (IsIso (pullback.snd _ _))
  have hr : inv s ≫ selfModule.toAlgebra (𝟙 NFin.{u}) = NMarked.collapse := by
    rw [IsIso.inv_comp_eq, ← selfModule.toAlgebra_comp, Category.comp_id]
  let j (φ : Fin 2 → Option Unit) : NMarked.{u} (Fin 2) ⟶ Object :=
    pullback.lift (NMarked.relabel φ ≫ inv s) NMarked.collapse (by
      rw [Category.assoc, hr, relabel_collapse, Category.comp_id])
  have hj (φ) : j φ ≫ Object.toBase = 𝟙 _ ≫ NMarked.relabel φ :=
    (pullback.lift_fst_assoc _ _ _ _).trans (by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp])
  exact ⟨bilinearDomain.pair (j _) (j _) (𝟙 _) (hj _) (hj _)
    ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm), bilinearDomain.pair_toBase⟩

/-- The points that act on a pair are those of its set. -/
theorem toAlgebra_eq : (bilinearDomain.toAlgebra _ _ _ _ : PointPairs.{u} ⟶ NFin.{u}) =
    set ≫ NMarked.collapse := by
  refine (congrArg (bilinearDomain.fstVar _ _ _ _ ≫ ·) Object.toAlgebra_eq).trans ?_
  rw [← Category.assoc, bilinearDomain.fstVar_comp, Category.assoc, relabel_collapse]

variable {T : SSet.{u}} (h : NFin.{u} ⟶ T)

/-- The edge of the first object of a pair. -/
noncomputable abbrev fstArrow : PointPairs.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj T :=
  bilinearDomain.fstVar _ _ _ _ ≫ pullback.fst _ _ ≫ selfModule.arrow (𝟙 NFin.{u}) ≫
    (ihom (Δ[1] : SSet.{u})).map h

/-- The edge of the second object of a pair. -/
noncomputable abbrev sndArrow : PointPairs.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj T :=
  bilinearDomain.sndVar _ _ _ _ ≫ pullback.fst _ _ ≫ selfModule.arrow (𝟙 NFin.{u}) ≫
    (ihom (Δ[1] : SSet.{u})).map h

/-- The edge of the first object of a pair forgets the first marked point. -/
theorem fstArrow_eq : fstArrow h =
    set ≫ NMarked.relabel NMarked.keepFst ≫ NMarked.forgetMarkedArrow ≫
      (ihom (Δ[1] : SSet.{u})).map h := by
  rw [fstArrow, Object.arrow_eq, ← Category.assoc set, ← bilinearDomain.fstVar_comp]
  simp only [Category.assoc]

/-- The edge of the second object of a pair forgets the second marked point. -/
theorem sndArrow_eq : sndArrow h =
    set ≫ NMarked.relabel NMarked.keepSnd ≫ NMarked.forgetMarkedArrow ≫
      (ihom (Δ[1] : SSet.{u})).map h := by
  rw [sndArrow, Object.arrow_eq, ← Category.assoc set, ← bilinearDomain.sndVar_comp]
  simp only [Category.assoc]

/-- As pointed sets, forgetting the promoted point is forgetting the first marked point. -/
theorem forget_collapse : transformationArrow MarkedFin.forgetPromoted.{u} ≫
      (ihom (Δ[1] : SSet.{u})).map (NMarked.collapse ≫ h) =
    NMarked.relabel NMarked.keepFst ≫ NMarked.forgetMarkedArrow ≫
      (ihom (Δ[1] : SSet.{u})).map h := by
  have e : transformationArrow MarkedFin.forgetPromoted.{u} ≫
      (ihom (Δ[1] : SSet.{u})).map NMarked.collapse =
        NMarked.relabel NMarked.keepFst ≫ NMarked.forgetMarkedArrow := by
    refine (MonoidalClosed.curry_natural_right _ _).symm.trans
      (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) NMarked.forgetPromoted_collapse).trans ?_)
    rfl
  exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)))

/-- As pointed sets, letting the promoted point act is forgetting it. -/
theorem merge_collapse : transformationArrow MarkedFin.mergePromoted.{u} ≫
      (ihom (Δ[1] : SSet.{u})).map (NMarked.collapse ≫ h) =
    NMarked.relabel NMarked.keepFst ≫ NMarked.forgetMarkedArrow ≫
      (ihom (Δ[1] : SSet.{u})).map h := by
  have e : transformationArrow MarkedFin.mergePromoted.{u} ≫
      (ihom (Δ[1] : SSet.{u})).map NMarked.collapse =
        transformationArrow MarkedFin.forgetPromoted ≫
          (ihom (Δ[1] : SSet.{u})).map NMarked.collapse :=
    (MonoidalClosed.curry_natural_right _ _).symm.trans
      (Eq.trans (congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) NMarked.mergePromoted_collapse).trans (Category.assoc _ _ _).symm)))
          (MonoidalClosed.curry_natural_right _ _))
  refine Eq.trans ?_ (forget_collapse h)
  exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))))

/-- Merging the two marked points of a pair is not forgetting the first. -/
theorem keepSnd_ne_keepBoth :
    set.{u} ≫ NMarked.relabel NMarked.keepSnd ≠ set ≫ NMarked.relabel NMarked.keepBoth :=
  fun h => by
    obtain ⟨c, hc⟩ := exists_section.{u}
    replace h := congrArg (c ≫ ·) h
    simp only [reassoc_of% hc] at h
    let f : MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0 := fun _ => .marked 0
    have h := congr_arg_heq (fun c : ComposableArrows (MarkedFin.{u} Unit) 1 => c.map' 0 1)
      (congrArg (fun g => g.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h)
    exact absurd (show (none : MarkedPos Unit 0) = some (Sum.inl ()) from
      congrFun (eq_of_heq h) (0 : Fin 1)) (by simp)

end PointPairs

end InfinityCat
