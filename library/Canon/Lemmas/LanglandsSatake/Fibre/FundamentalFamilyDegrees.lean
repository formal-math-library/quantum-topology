/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.GenericGysin
import Canon.Lemmas.LanglandsSatake.Fibre.WeightProductDegrees

/-!
# Gysin maps of fundamental families keep degrees

A family `γ` into an exact functor which has degree `-m` on the part of dimension `m`, as a
fundamental family has, takes families of classes of degree `e` to families of degree `e`. So its
Gysin map commutes with the projections to the degrees and reaches each family of one degree from
one of that degree, also after an inverse image that reaches these.

## Main results

* `LanglandsSatake.degreeProjection_gradedComp_gradedMap`
* `LanglandsSatake.exists_gradedComp_gradedMap_comp_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [CompactSpace X.left] [Smooth Y.hom]
  (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)} (γ : ∀ c, Ext A' (F.obj A) c)
  (hγ : ∀ m : ℕ, gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf X)
    (isClosed_dimensionLocus' X m)).app A)) ∈ degreeClasses (-(m : ℤ)) A' (F.obj A))

include hγ

set_option maxHeartbeats 1000000 in
-- the composites of classes are compared at each component
/-- **The Gysin map of a fundamental family commutes with the projections to the degrees.** -/
theorem degreeProjection_gradedComp_gradedMap (w : ∀ n, Ext A M n) (e : ℤ) :
    degreeProjection e A' (F.obj M) (gradedComp γ (gradedMap F w)) =
      gradedComp γ (gradedMap F (degreeProjection e A M w)) := by
  obtain ⟨S, hS⟩ := exists_sum_clopenProjection_dimensionLocus (X := X) A
  have hpp : ∀ m, (clopenProjection _ (isClosed_dimensionLocus' X m)).app A ≫
      (clopenProjection _ (isClosed_dimensionLocus' X m)).app A =
        (clopenProjection _ (isClosed_dimensionLocus' X m)).app A := fun m => by
    rw [← NatTrans.comp_app, clopenProjection_comp, clopenProjection_congr (inf_idem _)]
  rw [gradedComp_gradedMap_eq_sum F hpp hS γ w, map_sum,
    gradedComp_gradedMap_eq_sum F hpp hS γ (degreeProjection e A M w)]
  refine Finset.sum_congr rfl fun m _ => ?_
  funext n
  simp only [degreeProjection_apply, gradedComp_eq, finset_sum_comp]
  refine Finset.sum_congr rfl fun ⟨c, j⟩ hp => ?_
  have hcj : c + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hW := isClosed_degreeLocus (X := X) e j
  have hV := isClosed_degreeLocus (X := Y) e n
  have hC := isClosed_degreeLocus (X := Y) (-(m : ℤ)) c
  have hx : gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_dimensionLocus' X m)).app A)) c = (gradedPost γ (F.map
        ((clopenProjection (differentialOperatorSheaf X)
          (isClosed_dimensionLocus' X m)).app A)) c).comp (Ext.mk₀ ((clopenProjection
            (differentialOperatorSheaf Y) hC).app (F.obj A))) (add_zero c) :=
    (congrFun (mem_degreeClasses_iff.1 (hγ m)) c).symm.trans (degreeProjection_apply _ _)
  simp only [compIn, dif_pos hcj, gradedMap, gradedPre, degreeProjection_apply]
  rw [hx, Ext.comp_assoc_of_third_deg_zero, ← mk₀_clopenProjection_comp hV,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc]
  simp only [Functor.id_obj]
  rw [show (clopenProjection _ hC).app (F.obj A) ≫ (clopenProjection _ hV).app (F.obj A) =
      (clopenProjection _ (hC.inter hV)).app (F.obj A) from
        (NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun t => t.app (F.obj A)) (clopenProjection_comp hC hV)),
    Ext.comp_assoc_of_second_deg_zero]
  rw [← mk₀_clopenProjection_comp hW (w j), Ext.mk₀_comp_mk₀_assoc,
    show (clopenProjection _ (isClosed_dimensionLocus' X m)).app A ≫
        (clopenProjection _ hW).app A =
      (clopenProjection _ ((isClosed_dimensionLocus' X m).inter hW)).app A from
        (NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun t => t.app A) (clopenProjection_comp _ hW))]
  by_cases hj : (j : ℤ) = (m : ℤ) + e
  · have h₁ : dimensionLocus X m ⊓ degreeLocus X e j = dimensionLocus X m :=
      inf_eq_left.2 fun x hx => (mem_degreeLocus_iff hx).2 hj.symm
    have h₂ : degreeLocus Y (-(m : ℤ)) c ⊓ degreeLocus Y e n = degreeLocus Y (-(m : ℤ)) c :=
      inf_eq_left.2 fun y hy => by
        obtain ⟨d, hd⟩ := exists_mem_dimensionLocus (X := Y) y
        have := (mem_degreeLocus_iff hd).1 hy
        exact (mem_degreeLocus_iff hd).2 (by omega)
    rw [clopenProjection_congr h₁ _ (isClosed_dimensionLocus' X m),
      clopenProjection_congr h₂ _ hC]
  · have h₁ : dimensionLocus X m ⊓ degreeLocus X e j = ⊥ := eq_bot_iff.2 fun x hx =>
      (hj ((mem_degreeLocus_iff hx.1).1 hx.2).symm).elim
    have h₂ : degreeLocus Y (-(m : ℤ)) c ⊓ degreeLocus Y e n = ⊥ := eq_bot_iff.2 fun y hy => by
      obtain ⟨d, hd⟩ := exists_mem_dimensionLocus (X := Y) y
      have := (mem_degreeLocus_iff hd).1 hy.1
      have := (mem_degreeLocus_iff hd).1 hy.2
      exact (hj (by omega)).elim
    rw [clopenProjection_congr h₁ _ (by rw [Opens.coe_bot]; exact isClosed_empty),
      clopenProjection_congr h₂ _ (by rw [Opens.coe_bot]; exact isClosed_empty),
      clopenProjection_bot, clopenProjection_bot]
    simp [Ext.mk₀_zero, Ext.mapExactFunctor_zero]

omit [CompactSpace X.left] hγ in
/-- A family of one degree is the image of the projection of any family going to it. -/
theorem exists_mem_degreeClasses_of_commutes {E E' : SheafOfModules.{u}
    (differentialOperatorSheaf Y)} (Φ : (∀ n, Ext A M n) → ∀ n, Ext E E' n) {e e' : ℤ}
    (hΦ : ∀ w, degreeProjection e' E E' (Φ w) = Φ (degreeProjection e A M w))
    {x : ∀ n, Ext E E' n} (hx : x ∈ degreeClasses e' E E') (h : ∃ w, Φ w = x) :
    ∃ w ∈ degreeClasses e A M, Φ w = x := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨_, degreeProjection_mem w, (hΦ w).symm.trans (mem_degreeClasses_iff.1 hx)⟩

/-- **The Gysin map after an inverse image reaches a family of one degree** where it is bijective
and the inverse image `H` reaches the families of that degree. -/
theorem exists_gradedComp_gradedMap_comp_eq
    (hbij : Function.Surjective fun w : ∀ n, Ext A M n => gradedComp γ (gradedMap F w))
    {Z : Type*} (H : Z → ∀ n, Ext A M n) {e : ℤ}
    (hH : ∀ w ∈ degreeClasses e A M, ∃ z, H z = w) {x : ∀ n, Ext A' (F.obj M) n}
    (hx : x ∈ degreeClasses e A' (F.obj M)) : ∃ z, gradedComp γ (gradedMap F (H z)) = x := by
  obtain ⟨w, hw, rfl⟩ := exists_mem_degreeClasses_of_commutes
    (fun w : ∀ n, Ext A M n => gradedComp γ (gradedMap F w))
    (fun w => degreeProjection_gradedComp_gradedMap F γ hγ w e) hx (hbij x)
  obtain ⟨z, rfl⟩ := hH w hw
  exact ⟨z, rfl⟩

end LanglandsSatake

end
