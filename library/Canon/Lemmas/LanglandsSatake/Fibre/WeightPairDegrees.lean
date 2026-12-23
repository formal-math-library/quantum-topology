/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.DegreeWindows
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamilyDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.WeightFamily
import Canon.Lemmas.LanglandsSatake.Fibre.WeightFamilyClasses

/-!
# The degrees of the products of classes of two levels

The classes of a level are sums of their parts of each degree, and products add degrees. So when
the classes of two levels live in degrees of one parity each, the products of classes, which give
all classes of the pairs, leave no room for the other parity.

## Main results

* `LanglandsSatake.tensorClasses_mem_degreeClasses`
* `LanglandsSatake.iSup_map₂_totalParts_eq_top`
* `LanglandsSatake.degreeClasses_pairs_eq_bot`
* `LanglandsSatake.gradedComp_gradedMap_mem_degreeClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement
open scoped TensorProduct DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a c : ℕ}
  [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]
  (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)))
  (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))

/-- The products of the parts of two degrees of the classes of two levels. -/
abbrev totalPartsProduct (i : ℤ × ℤ) :
    Submodule k (((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)) :=
  Submodule.map₂ (TensorProduct.mk k _ _)
    ((totalPointPushforwardGrading (ρ.latticeAmbient a k)).part A i.1)
    ((totalPointPushforwardGrading (ρ.latticeAmbient c k)).part B i.2)

/-- **Products of classes add degrees.** -/
theorem tensorClasses_mem_degreeClasses {i : ℤ × ℤ}
    {h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)}
    (hh : h ∈ totalPartsProduct A B i) :
    (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
      (levelClasses (ρ.latticeAmbient a k) (M := A))
      (levelClasses (ρ.latticeAmbient c k) (M := B))) h ∈
      degreeClasses (i.1 + i.2) _ _ := by
  suffices hle : totalPartsProduct A B i ≤ (degreeClasses (i.1 + i.2) _ _).comap
    (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
      (levelClasses (ρ.latticeAmbient a k) (M := A))
      (levelClasses (ρ.latticeAmbient c k) (M := B)))
    from hle hh
  refine Submodule.map₂_le.2 fun x hx y hy => ?_
  have := externalClasses_mem_degreeClasses (k := k) (𝟙 _)
    (classesEquiv_mem_degreeClasses (ρ.latticeAmbient a k) A hx)
    (classesEquiv_mem_degreeClasses (ρ.latticeAmbient c k) B hy)
  rw [gradedPre_id] at this
  exact this

omit [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom] in
/-- **The classes of two levels are sums of products of their parts.** -/
theorem iSup_map₂_totalParts_eq_top : ⨆ i : ℤ × ℤ, totalPartsProduct A B i = ⊤ := by
  refine eq_top_iff.2 fun h _ => ?_
  induction h using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul x y =>
    have hx : x ∈ ⨆ e, (totalPointPushforwardGrading (ρ.latticeAmbient a k)).part A e :=
      (totalPointPushforwardGrading _).iSup_eq_top A ▸ Submodule.mem_top
    have hy : y ∈ ⨆ e, (totalPointPushforwardGrading (ρ.latticeAmbient c k)).part B e :=
      (totalPointPushforwardGrading _).iSup_eq_top B ▸ Submodule.mem_top
    have h := Submodule.apply_mem_map₂ (TensorProduct.mk k _ _) hx hy
    rw [Submodule.map₂_iSup_left] at h
    refine (iSup_le fun e => ?_ : (⨆ e, Submodule.map₂ _ _ _) ≤ _) h
    rw [Submodule.map₂_iSup_right]
    exact iSup_le fun e' => le_iSup (totalPartsProduct A B) (e, e')

/-- **No classes of the pairs of the other parity.** -/
theorem degreeClasses_pairs_eq_bot (hpair : Function.Surjective
    (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
      (levelClasses (ρ.latticeAmbient a k) (M := A))
      (levelClasses (ρ.latticeAmbient c k) (M := B))))
    {rA rB : ℤ}
    (hA : ∀ e, (totalPointPushforwardGrading (ρ.latticeAmbient a k)).part A e ≠ ⊥ → Even (e - rA))
    (hB : ∀ e, (totalPointPushforwardGrading (ρ.latticeAmbient c k)).part B e ≠ ⊥ → Even (e - rB))
    {e : ℤ} (he : ¬Even (e - rA - rB)) :
    degreeClasses e
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj
        (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient c k)))
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B) = ⊥ :=
  degreeClasses_eq_bot_of_pieces
    (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
      (levelClasses (ρ.latticeAmbient a k) (M := A))
      (levelClasses (ρ.latticeAmbient c k) (M := B)))
    hpair (totalPartsProduct A B)
    (iSup_map₂_totalParts_eq_top A B) (fun i => i.1 + i.2)
    (fun _ _ hh => tensorClasses_mem_degreeClasses A B hh) fun i hi h => he (by
      have hl : (totalPointPushforwardGrading (ρ.latticeAmbient a k)).part A i.1 ≠ ⊥ :=
        fun h0 => hi (by rw [totalPartsProduct, h0, Submodule.map₂_bot_left])
      have hr : (totalPointPushforwardGrading (ρ.latticeAmbient c k)).part B i.2 ≠ ⊥ :=
        fun h0 => hi (by rw [totalPartsProduct, h0, Submodule.map₂_bot_right])
      rw [← h, show i.1 + i.2 - rA - rB = (i.1 - rA) + (i.2 - rB) by ring]
      exact (hA _ hl).add (hB _ hr))

omit [HopfAlgebra k H] [CharZero k] in
/-- **The Gysin map of a fundamental family keeps the degree of a family.** -/
theorem gradedComp_gradedMap_mem_degreeClasses {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [CompactSpace X.left] [Smooth Y.hom]
    (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y))
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (γ : ∀ c, Ext A' (F.obj M) c)
    (hγ : ∀ m : ℕ, gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_dimensionLocus' X m)).app M)) ∈ degreeClasses (-(m : ℤ)) A' (F.obj M))
    {w : ∀ n, Ext M N n} {e : ℤ} (hw : w ∈ degreeClasses e M N) :
    gradedComp γ (gradedMap F w) ∈ degreeClasses e A' (F.obj N) := by
  rw [mem_degreeClasses_iff, degreeProjection_gradedComp_gradedMap F γ hγ w e,
    mem_degreeClasses_iff.1 hw]

end LanglandsSatake

end
