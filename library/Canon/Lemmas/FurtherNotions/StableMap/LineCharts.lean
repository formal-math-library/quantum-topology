import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints

/-!
# Points of the projective line in both charts

A point of the line whose coordinate `t` in one chart is invertible has the coordinate `t⁻¹` in the
other one.  A shear is a translation in its chart.

## Main results

* `FurtherNotions.StableMap.linePoint_chart_eq`
* `FurtherNotions.StableMap.chart_shearMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FurtherNotions.StableMap

variable (k : Type u) [CommRing k] {L : Type u} [CommRing L] [Algebra k L]

/-- The point of the affine line with coordinate `t`. -/
abbrev linePoint (t : L) : Spec (.of L) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) :=
  Spec.map (CommRingCat.ofHom (aeval (R := k) fun _ : Fin 1 => t).toRingHom)

/-- The coordinate of a point along a map of algebras. -/
@[reassoc]
theorem linePoint_comp {M : Type u} [CommRing M] [Algebra k M] (f : L →ₐ[k] M) (t : L) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ linePoint k t = linePoint k (f t) := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext ?_)
  exact congrArg AlgHom.toRingHom (comp_aeval (fun _ : Fin 1 => t) f)

/-- A point of a chart lies in the other one where its coordinate does not vanish. -/
theorem chart_mem_opensRange_iff (i : Fin 2) (v : Spec (.of (MvPolynomial (Fin 1) k))) :
    projectiveLine.chart k i v ∈ (projectiveLine.chart k (i + 1)).opensRange ↔
      (X 0 : MvPolynomial (Fin 1) k) ∉ v.asIdeal := by
  rw [projectiveLine.opensRange_chart]
  change (Spec.map (projectiveLine.chartEquiv k i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos) v ∈
      Proj.basicOpen (grading 1 k) (X (i + 1)) ↔ _
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen (grading 1 k) (coordinate_mem 1 k i) one_pos
      (coordinate_mem 1 k (i + 1)) one_pos]
  change (projectiveLine.chartEquiv k i).symm (coordinateFraction 1 k i (i + 1)) ∉ v.asIdeal ↔ _
  have e : projectiveLine.chartEquiv k i (X 0) = coordinateFraction 1 k i (i + 1) :=
    eval₂Hom_X' _ _ _
  rw [← e, RingEquiv.symm_apply_apply]

/-- **Change of chart on the projective line.** -/
theorem linePoint_chart_eq {t s : L} (h : t * s = 1) :
    linePoint k t ≫ projectiveLine.chart k 0 = linePoint k s ≫ projectiveLine.chart k 1 := by
  let a (i : Fin 2) := projectiveLine.chartEquiv k i
  let f (i : Fin 2) (t : L) : Away (grading 1 k) (X i : MvPolynomial (Fin 2) k) →+* L :=
    (aeval (R := k) fun _ : Fin 1 => t).toRingHom.comp (a i).symm.toRingHom
  have hf (i t) : linePoint k t ≫ projectiveLine.chart k i = Spec.map (CommRingCat.ofHom (f i t)) ≫
      Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Spec.map_comp _ _).symm)
  have haX (i) : a i (X 0) = coordinateFraction 1 k i (i + 1) := eval₂Hom_X' _ _ _
  have hfX (i t) : f i t (coordinateFraction 1 k i (i + 1)) = t := by
    change aeval _ ((a i).symm _) = t
    rw [← haX, RingEquiv.symm_apply_apply, aeval_X]
  have h0 : f 0 t (Away.isLocalizationElem (coordinate_mem 1 k 0) (coordinate_mem 1 k 1)) = t :=
    hfX 0 t
  let w0 := awayMap (grading 1 k) (coordinate_mem 1 k 1)
    (x := (X 0 * X 1 : MvPolynomial (Fin 2) k)) rfl
  let w1 := awayMap (grading 1 k) (coordinate_mem 1 k 0)
    (x := (X 0 * X 1 : MvPolynomial (Fin 2) k)) (mul_comm _ _)
  let := w0.toAlgebra
  have := Away.isLocalization_mul (coordinate_mem 1 k 0) (coordinate_mem 1 k 1)
    (x := (X 0 * X 1 : MvPolynomial (Fin 2) k)) rfl one_ne_zero
  let χ : Away (grading 1 k) (X 0 * X 1 : MvPolynomial (Fin 2) k) →+* L :=
    IsLocalization.Away.lift (Away.isLocalizationElem (coordinate_mem 1 k 0) (coordinate_mem 1 k 1))
      (g := f 0 t) (by rw [h0]; exact .of_mul_eq_one _ h)
  have hχ0 : χ.comp w0 = f 0 t := IsLocalization.Away.lift_comp ..
  have hw : w0 (coordinateFraction 1 k 0 1) * w1 (coordinateFraction 1 k 1 0) = 1 := by
    refine HomogeneousLocalization.val_injective _ ?_
    simp only [w0, w1, coordinateFraction, Away.isLocalizationElem, awayMap_mk, val_mul, val_one,
      Away.val_mk, pow_one, Localization.mk_mul]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  have haC (i) (c : k) : a i (C c) = fromZeroRingHom (grading 1 k) _ (algebraMap k _ c) :=
    eval₂Hom_C _ _ c
  have hfC (i t) (c : k) : f i t (a i (C c)) = algebraMap k L c := by
    change aeval _ ((a i).symm _) = _
    rw [RingEquiv.symm_apply_apply, algHom_C]
  have hC (c : k) : w1 (a 1 (C c)) = w0 (a 0 (C c)) := by
    rw [haC, haC, awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]
  have hχ (z) : χ (w0 z) = f 0 t z := DFunLike.congr_fun hχ0 z
  have hχ1 : χ.comp w1 = f 1 s := by
    have : (χ.comp w1).comp (a 1).toRingHom = (f 1 s).comp (a 1).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · change χ (w1 (a 1 (C c))) = f 1 s (a 1 (C c))
        rw [hC, hχ, hfC, hfC]
      · rw [Subsingleton.elim i 0]
        change χ (w1 (a 1 (X 0))) = f 1 s (a 1 (X 0))
        have := congrArg χ hw
        rw [map_mul, hχ, map_one, show f 0 t (coordinateFraction 1 k 0 1) = t from hfX 0 t] at this
        rw [haX, hfX]
        change χ (w1 (coordinateFraction 1 k 1 0)) = s
        linear_combination s * this - χ (w1 (coordinateFraction 1 k 1 0)) * h
    exact (RingHom.cancel_right (a 1).surjective).1 this
  rw [hf, hf, ← hχ0, ← hχ1, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp,
    Spec.map_comp, Category.assoc, Category.assoc]
  refine congrArg (Spec.map (CommRingCat.ofHom χ) ≫ ·) ?_
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

/-- In its chart a shear is a translation. -/
theorem chart_shearMap (c : k) (i : Fin 2) :
    projectiveLine.chart k i ≫ projectiveLine.shearMap c i =
      Spec.map (CommRingCat.ofHom (aeval (R := k) fun j : Fin 1 => X j + C c).toRingHom) ≫
        projectiveLine.chart k i := by
  let a := projectiveLine.chartEquiv k i
  have key (y : MvPolynomial (Fin 2) k) (hy : y ∈ grading 1 k 1)
      (e : projectiveLine.shear c i (X i) = y) :
      ∃ ψ : Away (grading 1 k) (X i : MvPolynomial (Fin 2) k) →+* Away (grading 1 k) y,
        Proj.awayι (grading 1 k) y hy one_pos ≫ Proj.map (projectiveLine.shear c i)
            (projectiveLine.irrelevant_le_map_shear c i) = Spec.map (CommRingCat.ofHom ψ) ≫
              Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos ∧
        ∀ n x (hx : x ∈ grading 1 k (n • 1)), ψ (Away.mk _ (coordinate_mem 1 k i) n x hx) =
          Away.mk _ hy n (projectiveLine.shear c i x) ((projectiveLine.shear c i).map_mem hx) := by
    subst e
    exact ⟨Away.map (projectiveLine.shear c i) (X i), Proj.awayι_comp_map _ _ one_pos _ _,
      fun n x hx => Away.map_mk _ _ _ _ _ _⟩
  obtain ⟨ψ, hψ, hψ'⟩ := key (X i) (coordinate_mem 1 k i) (projectiveLine.shear_X_self c i)
  let τ : MvPolynomial (Fin 1) k →+* MvPolynomial (Fin 1) k :=
    (aeval (R := k) fun j : Fin 1 => X j + C c).toRingHom
  have hC (r : k) : a (C r) = fromZeroRingHom (grading 1 k) _ (algebraMap k _ r) :=
    eval₂Hom_C _ _ r
  have hv (r : k) : (fromZeroRingHom (grading 1 k) (Submonoid.powers (X i : MvPolynomial (Fin 2) k))
      (algebraMap k _ r)).val = Localization.mk (C r) 1 := rfl
  have hX : a (X 0) = coordinateFraction 1 k i (i + 1) := eval₂Hom_X' _ _ _
  have h1 : ψ.comp a.toRingHom = a.toRingHom.comp τ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
    · have h0 : a (C r) = Away.mk (grading 1 k) (coordinate_mem 1 k i) 0 (C r)
          (by simp) := by
        rw [hC]
        refine HomogeneousLocalization.val_injective _ ?_
        rw [Away.val_mk, hv]
        exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
      change ψ (a (C r)) = a (τ (C r))
      rw [show τ (C r) = C r from algHom_C _ r]
      conv_lhs => rw [h0, hψ']
      conv_rhs => rw [h0]
      simp only [projectiveLine.shear_C]
    · rw [Subsingleton.elim j 0]
      change ψ (a (X 0)) = a (τ (X 0))
      rw [show τ (X 0) = X 0 + C c from aeval_X _ _, map_add, hX, hC, coordinateFraction,
        Away.isLocalizationElem, hψ']
      refine HomogeneousLocalization.val_injective _ ?_
      rw [val_add, Away.val_mk, Away.val_mk, hv, pow_one, projectiveLine.shear_X_succ,
        Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp; ring⟩
  have h2 : a.symm.toRingHom.comp ψ = τ.comp a.symm.toRingHom := by
    refine RingHom.ext fun z => a.injective ?_
    have := DFunLike.congr_fun h1 (a.symm z)
    simpa using this
  refine (Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) hψ).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ((Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _)))
  exact congrArg Spec.map (CommRingCat.hom_ext h2)

end FurtherNotions.StableMap
