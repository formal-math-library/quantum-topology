/-
The sheaf of odd functions on a double cover.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemSections
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The sheaf of odd functions on a double cover

The locally constant functions on a double cover which change their sign under the exchange of the
sheets form a sheaf, so they are the sections of its local system.

## Main results

* `FurtherTheory.LagrangianFloer.bijective_localSection`
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {k : Type} [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p)

variable (k) in
/-- Odd functions form a sheaf. -/
theorem isSheaf_oddFunctionPresheaf : (oddFunctionPresheaf k hp).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} k)) _).2
    (TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι V s hs => ?_)
  have hV : ∀ y : p ⁻¹' (iSup V : Opens (TopCat.of U)), ∃ i, p y ∈ V i := fun y =>
    Opens.mem_iSup.1 y.2
  choose c hc using hV
  have hs' (i j : ι) (y : Q) (hi : p y ∈ V i) (hj : p y ∈ V j) :
      (s i).1 ⟨y, hi⟩ = (s j).1 ⟨y, hj⟩ :=
    congrFun (congrArg Subtype.val (hs i j)) ⟨y, hi, hj⟩
  refine ⟨⟨fun y => (s (c y)).1 ⟨y, hc y⟩, (IsLocallyConstant.iff_exists_open _).2 fun y => ?_,
    fun y h h' => ?_⟩, fun i => Subtype.ext (funext fun y => hs' _ _ _ _ _), fun t ht =>
      Subtype.ext (funext fun y => ?_)⟩
  · obtain ⟨_, ⟨A, hA, rfl⟩, hy, h⟩ := (s (c y)).2.1.exists_open ⟨y, hc y⟩
    exact ⟨Subtype.val ⁻¹' (A ∩ p ⁻¹' V (c y)),
      (hA.inter ((V (c y)).2.preimage hp.1.continuous)).preimage continuous_subtype_val,
        ⟨hy, hc y⟩, fun z hz => (hs' _ _ _ _ hz.2).trans (h ⟨z, hz.2⟩ hz.1)⟩
  · have h₁ : p (hp.sheetSwap y) ∈ V (c ⟨y, h⟩) := (hp.apply_otherPoint y).symm ▸ hc ⟨y, h⟩
    exact (hs' _ _ _ _ h₁).trans ((s (c ⟨y, h⟩)).2.2 y (hc ⟨y, h⟩) h₁)
  · exact congrFun (congrArg Subtype.val (ht (c y))) ⟨y, hc y⟩

variable (k) in
theorem map_localSection {V V' : Opens (TopCat.of U)} (e : V' ⟶ V) (s : oddFunctions k hp V) :
    ((localSystem k hp).X 0).obj.map e.op (localSection k hp V s) =
      localSection k hp V' ((oddFunctionPresheaf k hp).map e.op s) :=
  (ConcreteCategory.congr_hom ((toSheafify (Opens.grothendieckTopology (TopCat.of U))
    (oddFunctionPresheaf k hp) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((presheafToSheaf _ _).obj (oddFunctionPresheaf k hp))).inv.hom).naturality e.op) s).symm

variable (k) in
/-- Every section of the local system of a double cover is given by one odd function. -/
theorem bijective_localSection (V : Opens (TopCat.of U)) :
    Function.Bijective (localSection k hp V) := by
  have h₁ := CategoryTheory.isIso_toSheafify _ (isSheaf_oddFunctionPresheaf k hp)
  have h₂ := (ConcreteCategory.isIso_iff_bijective ((toSheafify (Opens.grothendieckTopology
    (TopCat.of U)) (oddFunctionPresheaf k hp)).app (op V))).1 inferInstance
  let S := (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} k)).obj
    (oddFunctionPresheaf k hp)
  have h₃ := (ConcreteCategory.isIso_iff_bijective ((HomologicalComplex.singleObjXSelf
    (ComplexShape.up ℤ) 0 S).inv.hom.app (op V))).1 inferInstance
  exact h₃.comp h₂

end FurtherTheory.LagrangianFloer

end
