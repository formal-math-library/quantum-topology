/-
The complex points of a curve and the surface of its places.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Surface
import Canon.Lemmas.StatementNotions.CompactSupport.ProperPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The complex points of a curve

Let `X` be a smooth projective connected curve over `ℂ`.  The places of its field of rational
functions form a compact connected Riemann surface.  A place is the local ring of one complex
point; this is a homeomorphism onto `X(ℂ)`, and the value of a regular function at the point is the
value of its rational function at the place.

## Main definitions

* `StackVerlinde.Bridge.RationalFunctions X`: the field of rational functions.
* `StackVerlinde.Bridge.toRational`: a regular function as a rational one.
* `StackVerlinde.Bridge.surfaceHomeo`: the surface of the places is `X(ℂ)`.

## Main results

* `StackVerlinde.Bridge.evalHom_pointEquiv`: the values agree.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet ClassicalLanglands
open CurveField CurveField.Complex StatementNotions.SchemePoints

noncomputable section

namespace StackVerlinde.Bridge

variable (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]

/-- A curve is integral. -/
instance isIntegral_left : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom

/-- The field of rational functions of a complex curve. -/
def RationalFunctions : Type := X.left.functionField

instance : Field (RationalFunctions X) := inferInstanceAs (Field X.left.functionField)

instance : Algebra ℂ (RationalFunctions X) := functionFieldAlgebra X.hom

instance : IsCurveField ℂ (RationalFunctions X) := CurveBridge.isCurveField X.hom

/-- The complex point whose local ring is a given place. -/
def pointEquiv : Surface (RationalFunctions X) ≃ analyticPoints X :=
  (CurveBridge.placeEquiv X.hom).symm.trans <| (pointEquivClosedPoint X.hom).symm.trans <|
    Equiv.subtypeEquivRight fun p => by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

variable {X}

/-- A regular function as a rational function. -/
def toRational (U : X.left.Opens) [Nonempty U] : Γ(X.left, U) →+* RationalFunctions X :=
  (X.left.germToFunctionField U).hom

/-- A function is determined by its rational function. -/
theorem toRational_injective (U : X.left.Opens) [Nonempty U] :
    Function.Injective (toRational (X := X) U) :=
  X.left.germToFunctionField_injective U

/-- Constants as rational functions. -/
theorem toRational_constHom (U : X.left.Opens) [Nonempty U] (c : ℂ) :
    toRational U (constHom U c) = algebraMap ℂ (RationalFunctions X) c :=
  CurveBridge.germToFunctionField_constants X.hom U c

/-- The point of the scheme of a place. -/
def closedPoint (y : Surface (RationalFunctions X)) : closedPoints X.left :=
  (CurveBridge.placeEquiv X.hom).symm y

/-- Its local ring is the place. -/
theorem toPlace_closedPoint (y : Surface (RationalFunctions X)) :
    CurveBridge.toPlace X.hom (closedPoint y) = y.place :=
  (CurveBridge.placeEquiv X.hom).apply_symm_apply y

/-- It lies under the complex point. -/
theorem basePoint_pointEquiv (y : Surface (RationalFunctions X)) :
    basePoint (pointEquiv X y) = closedPoint y :=
  pointOfClosedPoint_apply X.hom _ _ _

/-- A function is regular at the places of its open. -/
theorem toRational_mem {y : Surface (RationalFunctions X)} {U : X.left.Opens} [Nonempty U]
    (h : (closedPoint y : X.left) ∈ U) (s : Γ(X.left, U)) : toRational U s ∈ y.place.ring := by
  rw [← toPlace_closedPoint]
  exact (CurveBridge.mem_toPlace_ring_iff X.hom _ _).2 ⟨X.left.presheaf.germ U _ h s,
    TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf h
      (genericPoint_specializes (closedPoint y).1) s⟩

/-- **The values agree.** -/
theorem evalHom_pointEquiv {y : Surface (RationalFunctions X)} {U : X.left.Opens} [Nonempty U]
    (h : pointEquiv X y ∈ pointsIn U) (s : Γ(X.left, U)) :
    evalHom (pointEquiv X y) h s = value y (toRational U s) := by
  have hU : (closedPoint y : X.left) ∈ U := basePoint_pointEquiv y ▸ mem_pointsIn_iff.1 h
  set c := evalHom (pointEquiv X y) h s with hc
  set g := s - constHom U c with hg
  have hg0 : evalHom (pointEquiv X y) h g = 0 := by
    rw [hg, map_sub, ← hc]
    exact sub_eq_zero.2 (DFunLike.congr_fun (evalHom_comp_constHom (pointEquiv X y) h) c).symm
  have hno : (closedPoint y : X.left) ∉ X.left.basicOpen g := fun hm => by
    have hp : pointEquiv X y ∈ pointsIn (X.left.basicOpen g) :=
      mem_pointsIn_iff.2 (basePoint_pointEquiv y ▸ hm)
    have hu := (X.left.toRingedSpace.isUnit_res_basicOpen g).map (evalHom _ hp)
    exact hu.ne_zero ((evalHom_res (X.left.basicOpen_le g) _ hp g).trans hg0)
  rw [CurveBridge.mem_basicOpen_iff_ord X.hom g _ hU, toPlace_closedPoint, not_and] at hno
  have hgm := toRational_mem hU g
  have h0 : value y (toRational U g) = 0 := (value_eq_zero_iff hgm).2 <| or_iff_not_imp_left.2
    fun hne => lt_of_le_of_ne ((mem_ring_iff y.place hne).1 hgm) (Ne.symm (hno hne))
  rw [hg, map_sub, toRational_constHom, value_sub (toRational_mem hU s) (y.place.algebraMap_mem c),
    value_algebraMap] at h0
  exact (sub_eq_zero.1 h0).symm

/-- The places in an open of the curve form an open set. -/
theorem isOpen_setOf_closedPoint_mem (U : X.left.Opens) :
    IsOpen {y : Surface (RationalFunctions X) | (closedPoint y : X.left) ∈ U} := by
  rcases isEmpty_or_nonempty U with hU | hU
  · convert isOpen_empty
    exact Set.eq_empty_of_forall_notMem fun y hy => hU.elim ⟨_, hy⟩
  rw [← isClosed_compl_iff]
  have h := (CurveBridge.finite_closedPoints_diff X.hom ⊤ U).preimage
    (CurveBridge.placeEquiv X.hom).symm.injective.injOn
  exact Set.Finite.isClosed (h.subset fun y hy => ⟨trivial, hy⟩)

variable (X) in
/-- Complex points vary continuously with their places. -/
theorem continuous_pointEquiv : Continuous (pointEquiv X) := by
  refine continuous_of_isOpen fun U s O hO => ?_
  rcases isEmpty_or_nonempty U with hU | hU
  · convert isOpen_empty
    exact Set.eq_empty_of_forall_notMem fun y hy => hU.elim ⟨_, mem_pointsIn_iff.1 hy.choose⟩
  have hmem : ∀ y, pointEquiv X y ∈ pointsIn U ↔ (closedPoint y : X.left) ∈ U := fun y => by
    rw [mem_pointsIn_iff, basePoint_pointEquiv]
  convert ((continuousOn_value (toRational U s)).mono fun y hy => toRational_mem hy s
    ).isOpen_inter_preimage (isOpen_setOf_closedPoint_mem U) hO using 1
  ext y
  exact ⟨fun ⟨h, hy⟩ => ⟨(hmem y).1 h, by rwa [Set.mem_preimage, ← evalHom_pointEquiv h s]⟩,
    fun ⟨h, hy⟩ => ⟨(hmem y).2 h, by rwa [evalHom_pointEquiv ((hmem y).2 h) s]⟩⟩

variable (X) in
/-- **The surface of the places is the space of complex points.** -/
def surfaceHomeo : Surface (RationalFunctions X) ≃ₜ analyticPoints X :=
  haveI : T2Space (analyticPoints X) := t2Space_analyticPoints
  (continuous_pointEquiv X).homeoOfEquivCompactToT2

end StackVerlinde.Bridge
