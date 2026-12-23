/-
The values of the coordinates on points of the two charts and of their overlap.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ProjectiveLineCharts

/-!
# Coordinates of points of the charts

A point of the affine line with values in an algebra is its coordinate, a point of the overlap of
the two charts is a unit, and the coordinate in the second chart is the inverse of the first.

## Main definitions

* `LanglandsStatement.ProjectiveLine.chartCoordinateEquiv`

## Main results

* `LanglandsStatement.ProjectiveLine.chartCoordinateAt_mul_eq_one`
* `LanglandsStatement.ProjectiveLine.existsUnique_overlapPoint`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k]

/-- The point of the affine line with the given coordinate. -/
def chartPointOf {R : CommAlgCat.{u} k} (x : R) :
    (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k R) fun _ : Fin 1 ↦ x))) (by
    refine (Spec.map_comp _ _).symm.trans ?_
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ eval₂Hom_C _ _ a)))

/-- Its coordinate. -/
theorem chartCoordinateAt_chartPointOf {R : CommAlgCat.{u} k} (x : R) :
    chartCoordinateAt (chartPointOf x) = x :=
  (congrArg (fun f : CommRingCat.of (MvPolynomial (Fin 1) k) ⟶ CommRingCat.of R ↦ f.hom (X 0))
    (Spec.preimage_map _)).trans (eval₂Hom_X' _ _ _)

/-- A point of the affine line is determined by its coordinate. -/
theorem chartPointOf_chartCoordinateAt {R : CommAlgCat.{u} k}
    (q : (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k) :
    chartPointOf (chartCoordinateAt q) = q := by
  let l : Spec (CommRingCat.of R) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) := q.left
  have hw : l ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w q
  refine Over.OverMorphism.ext ?_
  show Spec.map _ = l
  rw [← Spec.map_preimage l, Spec.map_inj]
  rw [← Spec.map_preimage l, ← Spec.map_comp, Spec.map_inj] at hw
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun j ↦ ?_)
  · exact (eval₂Hom_C _ _ a).trans (congrArg (fun f ↦ f.hom a) hw).symm
  · rw [Subsingleton.elim j 0]
    exact eval₂Hom_X' _ _ _

/-- Points of the affine line are their coordinates. -/
def chartCoordinateEquiv (R : CommAlgCat.{u} k) :
    ((algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k) ≃ R where
  toFun := chartCoordinateAt
  invFun := chartPointOf
  left_inv := chartPointOf_chartCoordinateAt
  right_inv := chartCoordinateAt_chartPointOf

/-- **The transition.** The two coordinates of a point of both charts are inverse. -/
theorem chartCoordinateAt_mul_eq_one {R : CommAlgCat.{u} k}
    (q q' : (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k)
    (h : q ≫ chartIncl k 0 = q' ≫ chartIncl k 1) :
    chartCoordinateAt q * chartCoordinateAt q' = 1 := by
  let l (i : Fin 2) (p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k) :
      Spec (CommRingCat.of R) ⟶ Spec (.of (Away (grading 1 k) (X i))) :=
    p.left ≫ Spec.map (projectiveLine.chartEquiv k i).symm.toCommRingCatIso.hom
  have hl : l 0 q ≫ Proj.awayι (grading 1 k) (X 0) (coordinate_mem 1 k 0) one_pos =
      l 1 q' ≫ Proj.awayι (grading 1 k) (X 1) (coordinate_mem 1 k 1) one_pos :=
    (Category.assoc _ _ _).trans ((congrArg CommaMorphism.left h).trans (Category.assoc _ _ _).symm)
  let e := Proj.pullbackAwayιIso (grading 1 k) (coordinate_mem 1 k 0) one_pos
    (coordinate_mem 1 k 1) one_pos (x := X 0 * X 1) rfl
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (pullback.lift _ _ hl ≫ e.hom)
  have h₀ : l 0 q = Spec.map (CommRingCat.ofHom (awayMap (grading 1 k) (coordinate_mem 1 k 1)
      (rfl : (X 0 : MvPolynomial (Fin 2) k) * X 1 = _)) ≫ ψ) := by
    rw [Spec.map_comp, hψ, Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left,
      pullback.lift_fst]
  have h₁ : l 1 q' = Spec.map (CommRingCat.ofHom (awayMap (grading 1 k) (coordinate_mem 1 k 0)
      (mul_comm (X 0 : MvPolynomial (Fin 2) k) (X 1))) ≫ ψ) := by
    rw [Spec.map_comp, hψ, Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right,
      pullback.lift_snd]
  have key : ∀ (i : Fin 2) (p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k)
      (φ : CommRingCat.of (Away (grading 1 k) (X i)) ⟶ CommRingCat.of R), l i p = Spec.map φ →
      chartCoordinateAt p = φ.hom (coordinateFraction 1 k i (i + 1)) := by
    intro i p φ hp
    have hφ : Spec.map ((projectiveLine.chartEquiv k i).toCommRingCatIso.hom ≫ φ) =
        (show Spec (CommRingCat.of R) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) from p.left) := by
      rw [Spec.map_comp, ← hp]
      exact (Category.assoc _ _ _).trans ((congrArg (p.left ≫ ·) ((Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map (projectiveLine.chartEquiv k i).toCommRingCatIso.hom_inv_id).trans
          (Spec.map_id _)))).trans (Category.comp_id _))
    refine (congrArg (fun f ↦ f.hom (X 0)) ((congrArg Spec.preimage hφ.symm).trans
      (Spec.preimage_map _))).trans ?_
    exact congrArg φ.hom (eval₂Hom_X' _ _ _)
  rw [key 0 q _ h₀, key 1 q' _ h₁]
  refine ((map_mul ψ.hom _ _).symm.trans (congrArg ψ.hom ?_)).trans (map_one ψ.hom)
  refine HomogeneousLocalization.val_injective _ ?_
  change (awayMap (grading 1 k) (coordinate_mem 1 k 1)
      (rfl : (X 0 : MvPolynomial (Fin 2) k) * X 1 = _) (coordinateFraction 1 k 0 1) *
    awayMap (grading 1 k) (coordinate_mem 1 k 0) (mul_comm (X 0 : MvPolynomial (Fin 2) k) (X 1))
      (coordinateFraction 1 k 1 0)).val = _
  simp only [coordinateFraction, Away.isLocalizationElem, awayMap_mk,
    val_mul, val_one, Away.val_mk, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]; ring⟩

/-- The inclusion of a chart is a monomorphism. -/
theorem mono_chartIncl (i : Fin 2) : Mono (chartIncl k i) :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (projectiveLine.chart k i)))

/-- **Points of the overlap are units.** -/
theorem existsUnique_overlapPoint {R : CommAlgCat.{u} k} {x : R} (hx : IsUnit x) :
    ∃! p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ pullback (chartIncl k 0) (chartIncl k 1),
      chartCoordinateAt (p ≫ pullback.fst _ _) = x := by
  let q := chartPointOf x
  let l : Spec (CommRingCat.of R) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) := q.left
  let c : Spec (.of (MvPolynomial (Fin 1) k)) ⟶ (projectiveLine k).left := (chartIncl k 1).left
  have : IsOpenImmersion c := isOpenImmersion_chartIncl k 1
  let g : Spec (CommRingCat.of R) ⟶ (projectiveLine k).left := l ≫ projectiveLine.chart k 0
  have hr : Set.range g ⊆ Set.range c := by
    rintro _ ⟨v, rfl⟩
    refine (chart_zero_mem_opensRange_one_iff k (l v)).2 fun hmem ↦ ?_
    refine v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ hx)
    have hxl : (Spec.preimage l).hom (X 0) = x := chartCoordinateAt_chartPointOf x
    rw [← hxl]
    rw [← Spec.map_preimage l] at hmem
    exact hmem
  let q' : (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k :=
    Over.homMk (IsOpenImmersion.lift c g hr)
      ((congrArg (IsOpenImmersion.lift c g hr ≫ ·)
          (projectiveLine.chart_hom k 1).symm).trans
        ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
          ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (projectiveLine.chart_hom k 0)).trans
            (Over.w q)))))
  have hqq : q ≫ chartIncl k 0 = q' ≫ chartIncl k 1 :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac c g hr).symm
  refine ⟨pullback.lift q q' hqq, ?_, fun p hp ↦ ?_⟩
  · exact (congrArg chartCoordinateAt (pullback.lift_fst _ _ _)).trans
      (chartCoordinateAt_chartPointOf x)
  · have := mono_chartIncl (k := k) 1
    have hfst : p ≫ pullback.fst _ _ = q := by
      rw [← chartPointOf_chartCoordinateAt (p ≫ pullback.fst _ _), hp]
    refine pullback.hom_ext (hfst.trans (pullback.lift_fst _ _ _).symm) ?_
    rw [pullback.lift_snd, ← cancel_mono (chartIncl k 1), ← hqq, ← hfst, Category.assoc,
      Category.assoc, pullback.condition]

end LanglandsStatement.ProjectiveLine

end
