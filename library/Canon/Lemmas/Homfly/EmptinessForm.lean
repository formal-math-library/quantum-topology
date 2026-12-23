/-
A linear form on the skein of a surface that tells the empty diagram from the others.
-/
import Canon.Homfly.ClosedSkein
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Knot.StandardCurves

/-!
# The emptiness form

## Main results

* `Homfly.exists_emptinessForm`: for `v⁻¹ = v` a linear form on the skein is `1` on the empty
  diagram and `0` on every link with a component.
-/

noncomputable section

namespace Homfly

open Set Real AxisStrands

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) (F : Set ℂ)

open Classical in
/-- For `v⁻¹ = v` a linear form on the skein is `1` on the framed links without points and `0` on
all others. -/
theorem exists_emptinessForm (hv : v⁻¹ = v) :
    ∃ φ : ClosedSkein F x v z →ₗ[R] R, ∀ L : ClosedLink F,
      φ (ClosedSkein.mk x v z L) = if L.1.points = ∅ then 1 else 0 := by
  let e : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) → R :=
    Quot.lift (fun L => if L.1.points = ∅ then (1 : R) else 0) (by
      rintro L L' ⟨m, n, a, af, c', cf, -, -, -, h0, h1⟩
      simp only [← h0, ← h1, points_eq_empty_iff])
  have hcirc : ∀ q ∈ trivialCircle, q.1 ∈ Skein.standardBall := by
    rintro q ⟨t, -, a, e, b, -, -, rfl⟩ k
    show |Knot.unknotCurve t k| ≤ 3
    fin_cases k <;> simp [Knot.unknotCurve] <;>
      linarith [abs_cos_le_one t, abs_sin_le_one t]
  have hle : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪
      circleRelators F v z) ≤ LinearMap.ker (Finsupp.linearCombination R e) := by
    refine Submodule.span_le.2 ?_
    rintro w ((⟨φ, Tp, Tm, Tz, -, hp, hm, hz, -, -, rfl⟩ | ⟨φ, T, T', -, h, h', -, rfl⟩) |
      ⟨φ, T, T', -, -, h', -, rfl⟩)
    · have hov : Knot.overArc 3 ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp [Knot.overArc, Skein.hill_of_one_le]
      have hun : Knot.mirrorMap (Knot.overArc 3) ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp [Knot.overArc, Knot.mirrorMap_apply, Skein.hill_of_one_le]
      have hsm : smoothingArc 1 0 ∈ Skein.standardBall := fun k => by
        have h1 := Skein.smoothAbs_pos 0
        have h2 := Skein.smoothAbs_le 0
        rw [abs_zero] at h2
        fin_cases k <;> simp [smoothingArc, abs_div, abs_of_pos h1] <;> linarith
      have e1 := points_ne_empty_of_shows hp
        ⟨_, Or.inl ⟨3, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hov⟩
      have e2 := points_ne_empty_of_shows hm
        ⟨_, Or.inl ⟨3, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hun⟩
      have e3 := points_ne_empty_of_shows hz
        ⟨_, Or.inl ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hsm⟩
      simp [e, e1, e2, e3]
    · have hl : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp
      have e1 := points_ne_empty_of_shows h
        ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hl⟩
      have e2 := points_ne_empty_of_shows h'
        ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hl⟩
      simp [e, e1, e2]
    · have e2 := points_ne_empty_of_shows h' ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩,
        hcirc _ ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩⟩
      simp [e, e2, hv]
  exact ⟨Submodule.liftQ _ _ hle, fun L => (Submodule.liftQ_apply _ _ _).trans (by simp [e])⟩

end Homfly
