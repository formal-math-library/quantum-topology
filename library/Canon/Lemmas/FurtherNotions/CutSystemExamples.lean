/-
Cut systems of the torus and of the surface of genus two.
-/
import Canon.Lemmas.Surface.CutSystemCurves
import Canon.Surface.CutSystem

/-!
# Cut systems of the torus and of the surface of genus two

On the torus the circle of each slope is a cut system.  On the standard surface of genus two the
sections by the plane `y = 0`, the boundary circles of the holes and one more curve make cut systems
of two curves.

## Main definitions

* `Surface.CutSystemSanity.slopeSystem n`, `Surface.CutSystemSanity.longSystem`: the slopes of the
  torus.
* `Surface.CutSystemSanity.sysLR` and others: pairs of the left (`L`), middle (`M`) and right (`R`)
  section, the holes (`H`) and the fifth curve (`X`).
-/

namespace Surface.CutSystemSanity

open Topology Set Function GenusTwo

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- The system of one curve that does not separate. -/
def single (hX : IsOfType X 1 0 0) (C : Set X) (hC : IsSimpleClosedCurve C)
    (hconn : IsConnected Cᶜ) : CutSystem X 1 where
  curves := {CurveClass.mk C hC}
  isOfType := hX
  ncard_curves := ncard_singleton _
  exists_curves := ⟨fun _ => C, fun _ => hC, Subsingleton.pairwise, by rwa [iUnion_const],
    by rw [range_const]⟩

/-- The system of two disjoint curves that together do not separate and are not isotopic. -/
def pair (hX : IsOfType X 2 0 0) (C D : Set X) (hC : IsSimpleClosedCurve C)
    (hD : IsSimpleClosedCurve D)
    (hd : Disjoint C D) (hconn : IsConnected (C ∪ D)ᶜ)
    (hne : CurveClass.mk C hC ≠ CurveClass.mk D hD) : CutSystem X 2 where
  curves := {CurveClass.mk C hC, CurveClass.mk D hD}
  isOfType := hX
  ncard_curves := ncard_pair hne
  exists_curves := ⟨![C, D], fun i => by fin_cases i <;> assumption,
    fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hd | exact hd.symm,
    by
      rwa [show (⋃ i, ![C, D] i) = C ∪ D by
        ext x
        simp [Fin.exists_fin_two]],
    by
      ext a
      simp [Fin.exists_fin_two, eq_comm]⟩

/-- The cut system of slope `n`. -/
def slopeSystem (n : ℤ) : CutSystem (Circle × Circle) 1 :=
  single isOfType_torus _ (isSimpleClosedCurve_slopeCircle n) (isConnected_compl_slopeCircle n)

/-- The cut system of infinite slope. -/
def longSystem : CutSystem (Circle × Circle) 1 :=
  single isOfType_torus _ isSimpleClosedCurve_longitude isConnected_compl_longitude

/-- Left and right section. -/
def sysLR : CutSystem (standard 2) 2 :=
  pair isOfType_standard_two _ _
    isSimpleClosedCurve_leftSection isSimpleClosedCurve_rightSection disjoint_left_right
    (isConnected_compl_handles (union_subset (fun _ h => Or.inl (Or.inl (Or.inl h)))
      fun _ h => Or.inl (Or.inl (Or.inr h)))
      ((isClosed_axisSection _ _).union (isClosed_axisSection _ _))) left_ne_right

/-- Left hole and right section. -/
def sysHR : CutSystem (standard 2) 2 :=
  pair isOfType_standard_two _ _
    (isSimpleClosedCurve_range_holeLoop 0) isSimpleClosedCurve_rightSection
    disjoint_hole_right
    (isConnected_compl_handles (union_subset (fun _ h => Or.inl (Or.inr h))
      fun _ h => Or.inl (Or.inl (Or.inr h)))
      ((isCompact_range (holeLoop 2 0).continuous).isClosed.union (isClosed_axisSection _ _)))
    hole_ne_right

/-- The two holes. -/
def sysHH : CutSystem (standard 2) 2 :=
  pair isOfType_standard_two _ _
    (isSimpleClosedCurve_range_holeLoop 0) (isSimpleClosedCurve_range_holeLoop 1)
    (disjoint_range_holeLoop (by decide))
    (isConnected_compl_handles (union_subset (fun _ h => Or.inl (Or.inr h)) fun _ h => Or.inr h)
      ((isCompact_range (holeLoop 2 0).continuous).isClosed.union
        (isCompact_range (holeLoop 2 1).continuous).isClosed))
    hole_ne_hole

/-- Left section and right hole. -/
def sysLH : CutSystem (standard 2) 2 :=
  pair isOfType_standard_two _ _
    isSimpleClosedCurve_leftSection (isSimpleClosedCurve_range_holeLoop 1)
    disjoint_left_hole
    (isConnected_compl_handles (union_subset (fun _ h => Or.inl (Or.inl (Or.inl h)))
      fun _ h => Or.inr h)
      ((isClosed_axisSection _ _).union (isCompact_range (holeLoop 2 1).continuous).isClosed))
    left_ne_hole

/-- Left and middle section. -/
def sysLM : CutSystem (standard 2) 2 :=
  pair isOfType_standard_two _ _ isSimpleClosedCurve_leftSection isSimpleClosedCurve_middleSection
    (disjoint_axisSection (by norm_num))
    (isConnected_compl_left_pair (isClosed_axisSection _ _) (fun _ hp hy => absurd hp.1 hy)
      (fun hp => by
        have := hp.2.2
        norm_num [outerLoop, outerParam] at this))
    left_ne_middle

/-- Left hole and fifth curve. -/
def sysHX : CutSystem (standard 2) 2 :=
  pair isOfType_standard_two _ _
    (isSimpleClosedCurve_range_holeLoop 0) isSimpleClosedCurve_range_fifthLoop
    disjoint_fifthLoop_leftHole.symm
    (by
      rw [union_comm]
      exact isConnected_compl_fifthLoop_leftHole isSimpleClosedCurve_middleSection)
    hole_ne_fifth

/-- Middle section and fifth curve. -/
def sysMX : CutSystem (standard 2) 2 :=
  pair isOfType_standard_two _ _
    isSimpleClosedCurve_middleSection isSimpleClosedCurve_range_fifthLoop
    disjoint_fifthLoop_middleSection.symm
    (by
      rw [union_comm]
      exact isConnected_compl_fifthLoop_middleSection isSimpleClosedCurve_middleSection)
    middle_ne_fifth

end

end Surface.CutSystemSanity
