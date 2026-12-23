/-
The moduli space of the crossing of two lines in the plane is cut out transversally.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# Transversality at a crossing of two lines

For multiplication by `i` the only disk between the real and the imaginary axis of the plane is
the constant one at the origin, and the linearised equation there is onto.

## Main results

* `HeegaardFloer.eq_zero_of_isHolomorphicDisk_crossing`: the disk is constant.
* `HeegaardFloer.exists_surjOn_operator_crossing`: at each disk of a moduli space between the two
  axes some representative has a linearised operator that is onto.
-/

open Set Metric HeegaardFloer.PlaneModel FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

/-- A disk with boundary on the two axes that is holomorphic for multiplication by `i` is
constantly zero: the square of it is real on the whole boundary circle. -/
theorem eq_zero_of_isHolomorphicDisk_crossing {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk realAxis imaginaryAxis (0 : Fin 1 → ℂ) 0 U)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure U) : ∀ z, U z = 0 := by
  rw [← planeDisk_eval U] at hh
  obtain ⟨h1, -, h3, h4⟩ := hU
  set u : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩ with hu
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one
    (f := fun z => diskExtension u z * diskExtension u z)
    ((continuousOn_diskExtension u).mul (continuousOn_diskExtension u))
    (((isHolomorphicDisk_planeDisk_iff _).1 hh).mul ((isHolomorphicDisk_planeDisk_iff _).1 hh))
    fun z hz => by
      rw [diskExtension_of_mem u (mem_closedBall_zero_iff.2 hz.le)]
      rcases le_total 0 z.re with h | h
      · have : (u ⟨z, mem_closedBall_zero_iff.2 hz.le⟩).im = 0 := h3 _ hz h
        simp [this]
      · have : (u ⟨z, mem_closedBall_zero_iff.2 hz.le⟩).re = 0 := h4 _ hz h
        simp [this]
  have hI : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := by simp
  have hbase : U ⟨-Complex.I, hI⟩ = 0 := h1 _ rfl
  intro z
  funext k
  rw [Subsingleton.elim k 0]
  have hz := (key z.1 z.2).trans (key _ hI).symm
  rw [diskExtension_of_mem u z.2, diskExtension_of_mem u hI] at hz
  have h0 : u ⟨-Complex.I, hI⟩ = 0 := congrFun hbase 0
  rw [h0, mul_zero] at hz
  exact mul_self_eq_zero.1 hz

/-- At every disk of the moduli space of a class between the two axes the linearised equation,
in some frame, is onto. -/
theorem exists_surjOn_operator_crossing {Tα Tβ : Set (Fin 1 → ℂ)} (ha : Tα = realAxis)
    (hb : Tβ = imaginaryAxis) (φ : WhitneyClass Tα Tβ (0 : Fin 1 → ℂ) 0)
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure Tα Tβ 0 0 φ) :
    ∃ r : StripRep 1 (Fin 1 → ℂ), r.IsOver φ ∧
      (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧
      r.IsLinearization standardStructure ∧
      Set.SurjOn (r.operator standardStructure) (stripSections 1) (stripTargets 1) := by
  subst ha hb
  have hconv : Convex ℝ realAxis ∧ Convex ℝ imaginaryAxis :=
    ⟨convex_hyperplane (f := fun w : Fin 1 → ℂ => (w 0).im)
        ⟨fun _ _ => Complex.add_im _ _, fun c w => by simp⟩ 0,
      convex_hyperplane (f := fun w : Fin 1 → ℂ => (w 0).re)
        ⟨fun _ _ => Complex.add_re _ _, fun c w => by simp⟩ 0⟩
  obtain rfl : φ = crossingClass :=
    (WhitneyClass.subsingleton_of_convex hconv.1 hconv.2 0 0).elim _ _
  obtain ⟨-, hW, -, hh⟩ := hu
  have hu0 : ∀ z, diskExtension u z = 0 := fun z => by
    unfold diskExtension
    split <;> exact eq_zero_of_isHolomorphicDisk_crossing hW hh _
  refine ⟨crossingRep, isSmoothlyOver_crossingRep.1, fun p _ => ?_, isLinearization_crossingRep,
    (isScalarRep_planeRep fun _ _ => Complex.exp_ne_zero _ :
      IsScalarRep crossingRep standardStructure crossingCoefficient.toFun).surjOn
        crossingCoefficient⟩
  rw [hu0]
  simp [crossingRep, StripRep.map, planeRep]

end HeegaardFloer

end
