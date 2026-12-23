/-
Equivariant maps of the half-plane with poles at one orbit.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Pole
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue

/-!
# Maps with poles at one orbit

A group acts freely on the half-plane with compact quotient.  A map with the periods of a cocycle of
a representation of the group is smooth off the orbit of `i`.  It is changed near the orbit into a
smooth map with the same periods.  The integral over the quotient of a density that is zero off the
translates of a small disc round `i` is the integral over the disc.

## Main definitions

* `FurtherProofs.LaszloSection.IsMarkedDisc`: discs round `i` with disjoint translates.
* `FurtherProofs.LaszloSection.smoothing`: the change near the orbit of `i`.

## Main results

* `FurtherProofs.LaszloSection.IsMarkedDisc.contDiffOn_smoothing` and
  `FurtherProofs.LaszloSection.IsMarkedDisc.isAffineEquivariant_smoothing`
* `FurtherProofs.LaszloSection.IsMarkedDisc.integral_eq_setIntegral`: unfolding.
-/

open Complex MeasureTheory Metric Set Filter Topology
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {r : ℝ}

/-- A disc round `i` whose translates are disjoint. -/
structure IsMarkedDisc (ι : Γ →* SL(2, ℝ)) (r : ℝ) : Prop where
  pos : 0 < r
  subset : closedBall I r ⊆ upperHalfPlaneSet
  eq_one : ∀ γ, ∀ z ∈ closedBall I r, moebius (ι γ) z ∈ closedBall I r → γ = 1

variable (ι) in
/-- The half-plane without the orbit of `i`. -/
def offMarked : Set ℂ :=
  {z | z ∈ upperHalfPlaneSet ∧ ∀ γ, moebius (ι γ) z ≠ I}

/-- The half-plane without the orbit is open. -/
theorem isOpen_offMarked (h : IsProperCocompact ι) : IsOpen (offMarked ι) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ I) ↔ ∀ γ, moebius (ι γ) I ≠ z :=
    fun z hz => ⟨fun hn γ hγ => hn γ⁻¹ (by rw [← hγ, map_inv, moebius_inv_moebius _ hI]),
      fun hn γ hγ => hn γ⁻¹ (by rw [← hγ, map_inv, moebius_inv_moebius _ hz])⟩
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz.1, eventually_forall_moebius_ne (F := {I}) h
    (by simp) hz.1 (by simpa using (h1 z hz.1).1 hz.2)] with w hw hw'
  exact ⟨hw, (h1 w hw).2 (by simpa using hw')⟩

/-- Small discs have disjoint translates. -/
theorem eventually_isMarkedDisc (h : IsProperCocompact ι)
    (hfree : ∀ γ, moebius (ι γ) I = I → γ = 1) : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsMarkedDisc ι r := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  filter_upwards [eventually_closedBall_disjoint (F := {I}) h (by simp)
    (by simpa using hfree), self_mem_nhdsWithin] with r hr hr0
  obtain ⟨h1, h2⟩ := hr I (Finset.mem_singleton_self I)
  exact ⟨hr0, h1, fun γ z hz hz' => (h2 I (Finset.mem_singleton_self I) γ z hz hz').1⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}
  {c c' : Γ → V} {P Q : ℂ → V} {κ : ℂ → ℂ} {z : ℂ}

variable (ι) in
/-- The map `P` with the periods `c`, moved to `c γ` near the translate of `i` by `γ`. -/
def smoothing (κ : ℂ → ℂ) (c : Γ → V) (P : ℂ → V) (z : ℂ) : V :=
  P z - ∑ᶠ γ, κ (moebius (ι γ) z) • (P z - c γ⁻¹)

namespace IsMarkedDisc

variable (hr : IsMarkedDisc ι r)
include hr

/-- Two translates of a point of the disc in the disc are one. -/
theorem eq_of_mem {γ δ : Γ} (hz : z ∈ upperHalfPlaneSet) (hγ : moebius (ι γ) z ∈ ball I r)
    (hδ : moebius (ι δ) z ∈ ball I r) : γ = δ := by
  refine mul_inv_eq_one.1 (hr.eq_one _ _ (ball_subset_closedBall hδ) ?_)
  rw [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]
  exact ball_subset_closedBall hγ

/-- The map at the points of a translate of the disc. -/
theorem smoothing_of_mem (hκ : Function.support κ ⊆ ball I r) {γ : Γ} (hz : z ∈ upperHalfPlaneSet)
    (hγ : moebius (ι γ) z ∈ ball I r) :
    smoothing ι κ c P z = P z - κ (moebius (ι γ) z) • (P z - c γ⁻¹) := by
  rw [smoothing, finsum_eq_single _ γ fun δ hδ => ?_]
  rw [Function.notMem_support.1 fun h => hδ (hr.eq_of_mem hz (hκ h) hγ), zero_smul]

omit hr in
/-- The map at the other points. -/
theorem smoothing_of_notMem (hκ : Function.support κ ⊆ ball I r)
    (hz : ∀ γ, moebius (ι γ) z ∉ ball I r) : smoothing ι κ c P z = P z := by
  rw [smoothing, finsum_eq_zero_of_forall_eq_zero fun γ => ?_, sub_zero]
  rw [Function.notMem_support.1 fun h => hz γ (hκ h), zero_smul]

/-- Off the translates of the disc the map is not changed. -/
theorem smoothing_eventuallyEq (h : IsProperCocompact ι) (hκ : tsupport κ ⊆ ball I r)
    (hz : z ∈ upperHalfPlaneSet)
    (hzr : ∀ γ, moebius (ι γ) z ∉ ball I r) : smoothing ι κ c P =ᶠ[𝓝 z] P := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h (isCompact_closedBall I r) hr.subset hz
  have h1 : ∀ᶠ w in 𝓝 z, ∀ γ ∈ S, moebius (ι γ) w ∉ tsupport κ :=
    (eventually_all_finset S).2 fun γ _ =>
      ((differentiableAt_moebius (ι γ) hz).continuousAt.eventually_mem
        ((isClosed_tsupport κ).isOpen_compl.mem_nhds fun hn => hzr γ (hκ hn)))
  filter_upwards [hS, h1] with w hw hw'
  rw [smoothing, finsum_eq_zero_of_forall_eq_zero fun γ => ?_, sub_zero]
  rw [Function.notMem_support.1 fun hn => hw' γ (hw γ (ball_subset_closedBall
    (hκ (subset_tsupport _ hn)))) (subset_tsupport _ hn), zero_smul]

/-- **The changed map is smooth.** -/
theorem contDiffOn_smoothing (h : IsProperCocompact ι) (hκd : ContDiff ℝ ∞ κ)
    (hκ : tsupport κ ⊆ ball I r) (hκ1 : κ =ᶠ[𝓝 I] fun _ => 1)
    (hP : ContDiffOn ℝ ∞ P (offMarked ι)) :
    ContDiffOn ℝ ∞ (smoothing ι κ c P) upperHalfPlaneSet := fun z hz => by
  refine ContDiffAt.contDiffWithinAt ?_
  have hκs := (subset_tsupport κ).trans hκ
  by_cases hzr : ∃ γ, moebius (ι γ) z ∈ ball I r
  · obtain ⟨γ, hγ⟩ := hzr
    have hm := (contDiffOn_moebius (ι γ)).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have h1 : smoothing ι κ c P =ᶠ[𝓝 z] fun w => P w - κ (moebius (ι γ) w) • (P w - c γ⁻¹) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz,
        hm.continuousAt.eventually_mem (isOpen_ball.mem_nhds hγ)] with w hw hw'
      exact hr.smoothing_of_mem hκs hw hw'
    by_cases hzI : moebius (ι γ) z = I
    · refine (contDiffAt_const (c := c γ⁻¹)).congr_of_eventuallyEq ?_
      filter_upwards [h1, hm.continuousAt.eventually (by rwa [hzI])] with w hw hw'
      rw [hw, hw', one_smul, sub_sub_cancel]
    · have h2 := hP.contDiffAt ((isOpen_offMarked h).mem_nhds ⟨hz, fun δ hδ => hzI (by
        rw [hr.eq_of_mem hz hγ (by rw [hδ]; exact mem_ball_self hr.pos), hδ])⟩)
      exact (h2.sub ((hκd.contDiffAt.comp z hm).smul
        (h2.sub contDiffAt_const))).congr_of_eventuallyEq h1
  · push Not at hzr
    exact (hP.contDiffAt ((isOpen_offMarked h).mem_nhds ⟨hz, fun δ hδ => hzr δ (by
      rw [hδ]; exact mem_ball_self hr.pos)⟩)).congr_of_eventuallyEq
        (hr.smoothing_eventuallyEq h hκ hz hzr)

/-- **The changed map has the same periods.** -/
theorem isAffineEquivariant_smoothing (hκ : Function.support κ ⊆ ball I r) (hκI : κ I = 1)
    (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ))
    (hP : ∀ γ, ∀ z ∈ offMarked ι, P (moebius (ι γ) z) = c γ + R γ (P z)) :
    IsAffineEquivariant ι R c (smoothing ι κ c P) := by
  intro γ z hz
  by_cases hzr : ∃ δ, moebius (ι δ) z ∈ ball I r
  · obtain ⟨δ, hδ⟩ := hzr
    have h1 : moebius (ι (δ * γ⁻¹)) (moebius (ι γ) z) = moebius (ι δ) z := by
      rw [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]
    rw [hr.smoothing_of_mem hκ (moebius_mem _ hz) (h1 ▸ hδ), hr.smoothing_of_mem hκ hz hδ, h1,
      mul_inv_rev, inv_inv, hc]
    by_cases hzI : moebius (ι δ) z = I
    · rw [hzI, hκI, one_smul, one_smul, sub_sub_cancel, sub_sub_cancel]
    · rw [hP γ z ⟨hz, fun δ' hδ' => hzI (by
        rw [hr.eq_of_mem hz hδ (by rw [hδ']; exact mem_ball_self hr.pos), hδ'])⟩,
        add_sub_add_left_eq_sub, ← map_sub, ← map_smul, add_sub_assoc, ← map_sub]
  · push Not at hzr
    rw [smoothing_of_notMem hκ hzr, smoothing_of_notMem hκ fun δ hδ => hzr (δ * γ) (by
      rwa [map_mul, moebius_mul _ _ hz]), hP γ z ⟨hz, fun δ hδ => hzr δ (by
        rw [hδ]; exact mem_ball_self hr.pos)⟩]

omit [InnerProductSpace ℂ V] in
/-- **Unfolding** for an invariant density that is zero off the translates of the disc. -/
theorem integral_eq_setIntegral [NormedSpace ℝ V] (h : IsProperCocompact ι) {χ : ℂ → ℝ}
    (hχ : IsCutoff ι χ) {D : ℂ → V} (hD : IntegrableOn D (ball I r))
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      ‖deriv (moebius (ι γ)) z‖ ^ 2 • D (moebius (ι γ) z) = D z)
    (h0 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ ball I r) → D z = 0) :
    ∫ z, χ z • D z = ∫ z in ball I r, D z := by
  rw [← integral_indicator measurableSet_ball, ← (hχ.integral_finsum h (isCompact_closedBall I r)
    hr.subset ((integrable_indicator_iff measurableSet_ball).2 hD)
    (support_indicator_subset.trans ball_subset_closedBall)).2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · refine congrArg (χ z • ·) ?_
    by_cases hzr : ∃ γ, moebius (ι γ) z ∈ ball I r
    · obtain ⟨γ, hγ⟩ := hzr
      rw [finsum_eq_single _ γ fun δ hδ => ?_, indicator_of_mem hγ, hinv γ z hz]
      rw [indicator_of_notMem fun hn => hδ (hr.eq_of_mem hz hn hγ), smul_zero]
    · push Not at hzr
      rw [h0 z hz hzr, finsum_eq_zero_of_forall_eq_zero fun γ => by
        rw [indicator_of_notMem (hzr γ), smul_zero]]
  · have h1 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hn => hz (hχ.tsupport_subset hn)
    simp only [h1, zero_smul]

end IsMarkedDisc

end FurtherProofs.LaszloSection
