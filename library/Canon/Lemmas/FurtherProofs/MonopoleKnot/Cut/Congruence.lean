/-
Sections of the line bundle of a basepoint with the same zeros cut out the same numbers.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Sections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.KernelDecay

/-!
# Sections with the same zeros

A section of the line bundle of the basepoint cuts points out of the moduli spaces of trajectories
of dimension two.  These points and their signs depend only on the zeros of the section on the
moduli spaces and on its derivatives there.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.HasSameZeros D σ σ'`: the same zeros and derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.HasSameZeros.signedCount_eq`: the signed counts of the
  trajectories that the two sections cut out agree.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer
open SeibergWitten (direction)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Signed counts with the same signs agree. -/
theorem signedCount_congr {α : Type*} {S : Set α} {R R' : α → ℤ → Prop}
    (h : ∀ P ∈ S, ∀ s, R P s ↔ R' P s) : signedCount S R = signedCount S R' := by
  unfold signedCount
  congr 1
  exact finsum_mem_congr rfl fun P hP => by rw [funext fun s => propext (h P hP s)]

namespace SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ σ' : BlownUp D.Slice → ℂ}
  {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- A solution of the linearised equation on the blow-up lies over one for pairs.  The derivatives
of all sections along it are those along the solution for pairs. -/
theorem exists_sectionDeriv_eq (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {w : ExtendedPath D.Slice}
    (hw : w ∈ weightedPaths D.Slice) (hw0 : pathOperator D.isLocalFrameOn D.field D.perturbation
      (fun t => blowUp D.frame (z t)) (fun _ => 0) w = 0) :
    ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
      pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 ∧
        ∀ σ, IsBasepointSection D.frame (direction D.isLocalFrameOn D.field) p σ →
          sectionDeriv σ (fun t => blowUp D.frame (z t))
            (fun t => toTangent D.frame (blowUp D.frame (z t)) (w t).2) =
              deriv (fun s : ℝ => σ (blowUp D.frame (z 0 + s • h 0))) 0 := by
  obtain ⟨h, hh, hh0, hhw⟩ := hz.exists_decaysBetween_of_pathOperator D.contMDiff_field
    D.field_ne_zero D.isTame hx hy hw hw0
  refine ⟨h, hh, hh0, fun σ hσ => ?_⟩
  obtain ⟨-, hc, hr, -, -⟩ := hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame hx.1 hy.1
  have h1 := isTangent_toTangent D.isLocalFrameOn (hc 0) (isSmoothField_slice hw.2.1 0)
  have h2 := liftTangent_pushTangent D.isLocalFrameOn (hc 0) (hr 0) h1.1.2.continuous h1.2
  rw [← hhw] at h2
  rw [← sectionDeriv_liftTangent hσ (isSmoothField_slice hz.smooth 0)
    (hz.spinor_ne_zero D.contMDiff_field D.field_ne_zero D.isTame hx.1.spinor_ne_zero 0)
    (isSmoothField_slice hh.1 0), sectionDeriv, sectionDeriv, h2]

variable (D) in
/-- The sections `σ` and `σ'` vanish at the same members of the moduli spaces of trajectories of
dimension two, and there they have the same derivatives along the moduli space. -/
def HasSameZeros (σ σ' : BlownUp D.Slice → ℂ) : Prop :=
  ∀ x y z, D.IsGenerator x → D.IsGenerator y →
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → D.flow x y = 2 →
      (σ (blowUp D.frame (z 0)) = 0 ↔ σ' (blowUp D.frame (z 0)) = 0) ∧
      (σ (blowUp D.frame (z 0)) = 0 → ∀ h, DecaysBetween D.isLocalFrameOn D.field x y h →
        pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 →
          deriv (fun s : ℝ => σ (blowUp D.frame (z 0 + s • h 0))) 0 =
            deriv (fun s : ℝ => σ' (blowUp D.frame (z 0 + s • h 0))) 0)

namespace HasSameZeros

variable (h : D.HasSameZeros σ σ') (hD : D.IsRegular)
include h hD

/-- The sections cut out the same trajectories. -/
theorem cutTrajectories_eq (a b : D.CriticalClass) :
    cutTrajectories D.isLocalFrameOn D.field D.perturbation σ a b =
      cutTrajectories D.isLocalFrameOn D.field D.perturbation σ' a b := by
  refine Set.ext fun P => exists_congr fun γ => and_congr_right fun hγ => and_congr_right
    fun hd => and_congr_left fun _ => ?_
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := isTrajectory_iff.1 hγ
  exact (h x y z hx.isGenerator hy.isGenerator hz
    ((hD.hasDimension_iff hx.isGenerator hy.isGenerator hz).1 hd).symm).1

variable (hσ : IsBasepointSection D.frame (direction D.isLocalFrameOn D.field) p σ)
  (hσ' : IsBasepointSection D.frame (direction D.isLocalFrameOn D.field) p σ')
include hσ hσ'

/-- The sections orient the solutions at a common zero in the same way. -/
theorem isPlaneBorder_iff (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (h2 : D.flow x y = 2)
    (hz0 : σ (blowUp D.frame (z 0)) = 0)
    (β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) :
    IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ (fun t => blowUp D.frame (z t)) β ↔
      IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ' (fun t => blowUp D.frame (z t))
        β := by
  have h3 {w : ExtendedPath D.Slice} (hw : w ∈ weightedPaths D.Slice ∧
      pathOperator D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t))
        (fun _ => 0) w = 0) :
      sectionDeriv σ (fun t => blowUp D.frame (z t))
          (fun t => toTangent D.frame (blowUp D.frame (z t)) (w t).2) =
        sectionDeriv σ' (fun t => blowUp D.frame (z t))
          (fun t => toTangent D.frame (blowUp D.frame (z t)) (w t).2) := by
    obtain ⟨k, hk, hk0, h3⟩ := exists_sectionDeriv_eq (p := p)
      (hD.isNondegenerate hx.toIsMonopole) (hD.isNondegenerate hy.toIsMonopole) hz hw.1 hw.2
    rw [h3 σ hσ, h3 σ' hσ', (h x y z hx hy hz h2).2 hz0 k hk hk0]
  refine and_congr_right fun _ => exists_congr fun _ => exists_congr fun w =>
    and_congr_right fun hw => ?_
  rw [h3 (hw 0), h3 (hw 1)]

/-- The sections give the same signs to the trajectories they cut out. -/
theorem isSignOf_iff (d : D.OrientationData) {a b : D.CriticalClass}
    {P : Set (ℝ → BlownUp D.Slice)}
    (hP : P ∈ cutTrajectories D.isLocalFrameOn D.field D.perturbation σ a b) (s : ℤ) :
    d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧ β.m = 0)
        a b P s ↔
      d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ' γ β ∧
        β.m = 0) a b P s := by
  obtain ⟨_, hγ, hd, hγ0, rfl⟩ := hP
  obtain ⟨x, y, z, hxa, hyb, hz, rfl⟩ := isTrajectory_iff.1 hγ
  have hx := hxa.isGenerator
  have hy := hyb.isGenerator
  refine exists_congr fun γ => and_congr_right ?_
  rintro ⟨g, hg, rfl⟩
  simp only [← blowUp_gaugeField D.field_ne_zero hg]
  refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun β => and_congr_left fun _ => and_congr_left
      fun _ => h.isPlaneBorder_iff hD hσ hσ' (hx.gaugeField hg) (hy.gaugeField hg)
        (hz.gaugeField D.contMDiff_field D.field_ne_zero D.isTame hx.smooth hy.smooth hg)
        ?_ ?_ β
  · rw [flow_gaugeField_gaugeField hg hx.smooth hy.smooth]
    exact ((hD.hasDimension_iff hx hy hz).1 hd).symm
  · obtain ⟨-, hc, -⟩ := hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame
      hx.toIsMonopole hy.toIsMonopole
    rw [blowUp_gaugeField D.field_ne_zero hg, hσ.apply_gauge hg (hc 0).1, hγ0, mul_zero]

/-- **Sections with the same zeros** cut out the same numbers. -/
theorem signedCount_eq (d : D.OrientationData) (a b : D.CriticalClass) :
    signedCount (cutTrajectories D.isLocalFrameOn D.field D.perturbation σ a b)
        (d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧
          β.m = 0) a b) =
      signedCount (cutTrajectories D.isLocalFrameOn D.field D.perturbation σ' a b)
        (d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ' γ β ∧
          β.m = 0) a b) := by
  rw [← h.cutTrajectories_eq hD]
  exact signedCount_congr fun P hP => h.isSignOf_iff hD hσ hσ' d hP

end HasSameZeros

end SliceDatum

end FurtherProofs.MonopoleKnot
