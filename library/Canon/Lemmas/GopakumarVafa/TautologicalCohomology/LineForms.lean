import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.CocycleForm
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.FibreChart

/-!
# The coordinates of the tautological line

The two homogeneous coordinates are maps from the pulled back tautological line to the structure
sheaf. Their combination vanishing at a point `[1 : c]` is bijective away from the fibre over it.

## Main definitions

* `GromovWitten.coordinateForm`, `GromovWitten.pointForm`, `GromovWitten.awayFibre`.

## Main results

* `GromovWitten.bijective_pointForm_app`, `GromovWitten.bijective_coordinateForm_app`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ClassicalLanglands
open Scheme.Modules (baseToSections)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GromovWitten

variable {k : Type} [Field k] {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- The preimages of the charts cover. -/
theorem iSup_preimage_standardChart : (⨆ i, φ ⁻¹ᵁ standardChart k i) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_standardChart_eq_top]
  rfl

/-- The coordinate `l` on the frames over the two charts. -/
def coordinateValue (l i : Fin 2) : Γ(C, φ ⁻¹ᵁ standardChart k i) :=
  φ.app (standardChart k i) (coordinateRatio k i l)

/-- The form `x 1 - c x 0` on the frames over the two charts. -/
def pointValue (c : k) (i : Fin 2) : Γ(C, φ ⁻¹ᵁ standardChart k i) :=
  coordinateValue φ 1 i -
    baseToSections (φ ≫ (projectiveLine k).hom) _ c * coordinateValue φ 0 i

theorem isFormValues_coordinateValue (l : Fin 2) :
    IsFormValues (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ)
      (coordinateValue φ l) :=
  fun i j _ hi hj => tautologicalTransition_mul φ i j l hi hj

/-- Restrictions of constants are constants. -/
theorem restrictFun_baseToSections {W V : C.Opens} (h : V ≤ W) (a : k) :
    restrictFun h (baseToSections (φ ≫ (projectiveLine k).hom) W a) =
      baseToSections (φ ≫ (projectiveLine k).hom) V a :=
  Scheme.Modules.baseToSections_res (φ ≫ (projectiveLine k).hom) h (a : CommRingCat.of k)

theorem isFormValues_pointValue (c : k) :
    IsFormValues (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ)
      (pointValue φ c) := fun i j T hi hj => by
  rw [pointValue, pointValue, map_sub, map_sub, map_mul, map_mul]
  refine (congrArg₂ (· - ·) (isFormValues_coordinateValue φ 1 i j T hi hj)
    (congrArg₂ (· * ·) (restrictFun_baseToSections φ hi c)
      (isFormValues_coordinateValue φ 0 i j T hi hj))).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (congrArg (_ - ·)
    (congrArg (· * _) (restrictFun_baseToSections φ hj c)))).symm
  ring

/-- The map of a homogeneous coordinate. -/
def coordinateForm (l : Fin 2) :
    pullbackTautologicalLine φ ⟶ SheafOfModules.unit C.ringCatSheaf :=
  cocycleForm (iSup_preimage_standardChart φ) (isFormValues_coordinateValue φ l)

/-- The map of the form `x 1 - c x 0`. -/
def pointForm (c : k) : pullbackTautologicalLine φ ⟶ SheafOfModules.unit C.ringCatSheaf :=
  cocycleForm (iSup_preimage_standardChart φ) (isFormValues_pointValue φ c)

/-- The complement of the fibre over `[1 : c]`. -/
def awayFibre (c : k) : C.Opens :=
  C.basicOpen (pointValue φ c 0) ⊔ C.basicOpen (pointValue φ c 1)

theorem coordinateValue_self (i : Fin 2) : coordinateValue φ i i = 1 := by
  rw [coordinateValue, coordinateRatio_self_eq_one, map_one]

/-- The transition functions are units. -/
theorem isUnit_tautologicalTransition {T : C.Opens} (i j : Fin 2)
    (hi : T ≤ φ ⁻¹ᵁ standardChart k i) (hj : T ≤ φ ⁻¹ᵁ standardChart k j) :
    IsUnit (restrictFun (le_inf hi hj) (tautologicalTransition φ i j)) := by
  have h := isFormValues_coordinateValue φ i i j T hi hj
  rw [coordinateValue_self, map_one] at h
  exact IsUnit.of_mul_eq_one _ h.symm

/-- The value in the first chart of the form is the function `t - c`. -/
theorem pointValue_zero (c : k) : pointValue φ c 0 = fibreFunction φ c := by
  rw [pointValue, coordinateValue_self, mul_one, fibreFunction, map_sub]
  exact congrArg (φ.app (standardChart k 0) (coordinateRatio k 0 1) - ·)
    (app_baseToSections φ (standardChart k 0) c).symm

/-- The germ of a restricted function. -/
theorem germ_restrictFun {W V : C.Opens} (h : V ≤ W) {x : C} (hx : x ∈ V) (a : Γ(C, W)) :
    C.presheaf.germ V x hx (restrictFun h a) = C.presheaf.germ W x (h hx) a :=
  C.presheaf.germ_res_apply (homOfLE h) x hx a

/-- Off the fibre the form is a unit in both charts. -/
theorem isUnit_pointValue {c : k} {T : C.Opens} (hT : T ≤ awayFibre φ c) (i : Fin 2)
    (hi : T ≤ φ ⁻¹ᵁ standardChart k i) : IsUnit (restrictFun hi (pointValue φ c i)) := by
  refine RingedSpace.isUnit_of_isUnit_germ C.toLocallyRingedSpace.toSheafedSpace _ _ fun x hx => ?_
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, x ∈ C.basicOpen (pointValue φ c j) := by
    rcases hT hx with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  have hxj : x ∈ φ ⁻¹ᵁ standardChart k j := C.basicOpen_le _ hj
  have hSi : T ⊓ φ ⁻¹ᵁ standardChart k j ≤ φ ⁻¹ᵁ standardChart k i := inf_le_left.trans hi
  have hSj : T ⊓ φ ⁻¹ᵁ standardChart k j ≤ φ ⁻¹ᵁ standardChart k j := inf_le_right
  have hxS : x ∈ T ⊓ φ ⁻¹ᵁ standardChart k j := ⟨hx, hxj⟩
  have key := congrArg (C.presheaf.germ (T ⊓ φ ⁻¹ᵁ standardChart k j) x hxS)
    (isFormValues_pointValue φ c i j _ hSi hSj)
  rw [map_mul] at key
  have hu : IsUnit (C.presheaf.germ (T ⊓ φ ⁻¹ᵁ standardChart k j) x hxS (restrictFun hSj (pointValue φ c j))) := by
    rw [germ_restrictFun]
    exact (C.mem_basicOpen _ x hxj).1 hj
  have hall := ((isUnit_tautologicalTransition φ i j hSi hSj).map
    (C.presheaf.germ (T ⊓ φ ⁻¹ᵁ standardChart k j) x hxS).hom).mul hu
  rw [← key, germ_restrictFun] at hall
  rwa [germ_restrictFun]

/-- Off the fibre the form is bijective on sections. -/
theorem bijective_pointForm_app {c : k} {T : C.Opens} (hT : T ≤ awayFibre φ c) :
    Function.Bijective ((pointForm φ c).app T) :=
  bijective_cocycleForm_app _ _ fun i => isUnit_pointValue φ (inf_le_left.trans hT) i inf_le_right

/-- Over a chart its coordinate is bijective on sections. -/
theorem bijective_coordinateForm_app {l : Fin 2} {T : C.Opens}
    (hT : T ≤ φ ⁻¹ᵁ standardChart k l) : Function.Bijective ((coordinateForm φ l).app T) :=
  bijective_cocycleForm_app _ _ fun i => by
    have h := isFormValues_coordinateValue φ l i l _
      (inf_le_right : T ⊓ φ ⁻¹ᵁ standardChart k i ≤ _) (inf_le_left.trans hT)
    rw [coordinateValue_self, map_one, mul_one] at h
    rw [h]
    exact isUnit_tautologicalTransition φ i l inf_le_right (inf_le_left.trans hT)

/-- Over the first chart the form is `t - c` times the first coordinate. -/
theorem pointForm_app_of_le {c : k} {W : C.Opens} (hW : W ≤ φ ⁻¹ᵁ standardChart k 0)
    (z : Γ(pullbackTautologicalLine φ, W)) :
    (show Γ(C, W) from (pointForm φ c).app W z) =
      restrictFun hW (fibreFunction φ c) * (show Γ(C, W) from (coordinateForm φ 0).app W z) := by
  let z' : cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) W := z
  show cocycleFormValue (iSup_preimage_standardChart φ) (isFormValues_pointValue φ c) z' =
    _ * cocycleFormValue (iSup_preimage_standardChart φ) (isFormValues_coordinateValue φ 0) z'
  refine (restrictFun_injective (le_inf le_rfl hW) inf_le_left ?_)
  rw [map_mul]
  refine (cocycleFormValue_spec _ _ z' 0).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (cocycleFormValue_spec _ _ z' 0)).symm
  simp only [restrictFun_restrictFun, pointValue_zero, coordinateValue_self, map_one, mul_one]
  exact mul_comm _ _

/-- The coordinates of a section in the first chart. -/
theorem coordinateForm_app_top (z : Γ(pullbackTautologicalLine φ, ⊤)) :
    restrictFun le_top (show Γ(C, ⊤) from (coordinateForm φ 1).app ⊤ z) =
      coordinateValue φ 1 0 *
        restrictFun le_top (show Γ(C, ⊤) from (coordinateForm φ 0).app ⊤ z) := by
  let z' : cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) ⊤ := z
  show restrictFun le_top (cocycleFormValue (iSup_preimage_standardChart φ) (isFormValues_coordinateValue φ 1) z') =
    _ * restrictFun le_top (cocycleFormValue (iSup_preimage_standardChart φ) (isFormValues_coordinateValue φ 0) z')
  refine restrictFun_injective (le_inf le_top le_rfl) inf_le_right ?_
  rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun]
  refine (cocycleFormValue_spec _ _ z' 0).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (cocycleFormValue_spec _ _ z' 0)).symm
  simp only [coordinateValue_self, map_one, mul_one]
  exact mul_comm _ _

end GromovWitten

end
