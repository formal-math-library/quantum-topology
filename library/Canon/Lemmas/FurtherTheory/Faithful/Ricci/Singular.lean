/-
Twisted holomorphic one-forms with removable singularities along an orbit.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Moebius
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Frame
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Kernel
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Forms defined off an orbit

A twisted holomorphic one-form that is defined off the orbit of a point of the half-plane, and has a
limit at the point, is a combination of the members of a frame.

## Main result

* `FurtherTheory.Faithful.FormFrame.exists_eq_comp_of_offOrbit`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups InnerProduct

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- The points that are not translates of a point are invariant under the group. -/
theorem OffOrbit.moebius_right {z w : ℂ} (h : OffOrbit ι z w) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (γ : Γ) : OffOrbit ι z (moebius (ι γ) w) := fun δ hδ =>
  h (γ⁻¹ * δ) (by rw [map_mul, moebius_mul _ _ hz, hδ, map_inv, moebius_inv_moebius _ hw])

/-- The condition does not depend on the point of the orbit. -/
theorem OffOrbit.moebius_left {z w : ℂ} (h : OffOrbit ι z w) (hz : z ∈ upperHalfPlaneSet) (γ : Γ) :
    OffOrbit ι (moebius (ι γ) z) w := fun δ hδ =>
  h (δ * γ) (by rw [map_mul, moebius_mul _ _ hz, hδ])

/-- The orbit of a point is discrete and closed. -/
theorem eventually_offOrbit (h : IsProperCocompact ι) {z w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) : ∀ᶠ u in 𝓝[≠] w, OffOrbit ι z u := by
  obtain ⟨K, hK, hwK, hKU⟩ := exists_compact_between (isCompact_singleton (x := w))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hw)
  obtain ⟨S, hS⟩ := h.exists_finset (isCompact_singleton (x := z)) (by simpa using hz) hK hKU
  have hfin : ((fun γ => moebius (ι γ) z) '' S).Finite := S.finite_toSet.image _
  have hcl : ((fun γ => moebius (ι γ) z) '' S ∩ {w}ᶜ)ᶜ ∈ 𝓝 w :=
    (hfin.subset inter_subset_left).isClosed.compl_mem_nhds fun hn => hn.2 rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hwK rfl)),
    nhdsWithin_le_nhds hcl] with u hu huK hun γ hγ
  exact hun ⟨⟨γ, hS z rfl γ (hγ ▸ huK), hγ⟩, hu⟩

/-- The condition is symmetric. -/
theorem OffOrbit.symm {z w : ℂ} (h : OffOrbit ι z w) (hw : w ∈ upperHalfPlaneSet) :
    OffOrbit ι w z := fun γ hγ => h γ⁻¹ (by rw [← hγ, map_inv, moebius_inv_moebius _ hw])

/-- The condition is open. -/
theorem OffOrbit.eventually_right (h : IsProperCocompact ι) {z w : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hzw : OffOrbit ι z w) : ∀ᶠ u in 𝓝 w, OffOrbit ι z u := by
  rw [← nhdsNE_sup_pure, eventually_sup]
  exact ⟨eventually_offOrbit h hz hw, by simpa using hzw⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The frame spans the twisted holomorphic one-forms with removable singularities** along the
orbit of a point. -/
theorem FormFrame.exists_eq_comp_of_offOrbit (F : FormFrame ι U κ V W) (h : IsProperCocompact ι)
    {s : E} (hs : s ∈ U) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] {φ : ℂ → V →L[ℂ] X} {L : V →L[ℂ] X}
    (hd : ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w → DifferentiableAt ℂ φ w)
    (hφ : ∀ γ, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
      deriv (moebius (ι γ)) w • φ (moebius (ι γ) w) ∘L repMap F.rep γ s = φ w)
    (hP : ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w → φ w ∘L F.proj = φ w)
    (hL : Tendsto φ (𝓝[≠] z) (𝓝 L)) :
    ∃ T : W →L[ℂ] X, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w → φ w = T ∘L F.frame (s, w) := by
  have hoff := fun w hw => eventually_offOrbit h hz hw (w := w)
  have hH : ∀ w ∈ upperHalfPlaneSet, ∀ᶠ u in 𝓝[≠] w, u ∈ upperHalfPlaneSet := fun w hw =>
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have hder : ∀ γ, ∀ w ∈ upperHalfPlaneSet,
      Tendsto (deriv (moebius (ι γ))) (𝓝[≠] w) (𝓝 (deriv (moebius (ι γ)) w)) := fun γ w hw =>
    (((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd isOpen_upperHalfPlaneSet).deriv w
      hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- the limits
  have hlim : ∀ w ∈ upperHalfPlaneSet, ∃ l, Tendsto φ (𝓝[≠] w) (𝓝 l) := fun w hw => by
    by_cases hw' : OffOrbit ι z w
    · exact ⟨_, (hd w hw hw').continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    obtain ⟨γ, rfl⟩ : ∃ γ, moebius (ι γ) z = w := by simpa [OffOrbit] using hw'
    refine ⟨deriv (moebius (ι γ⁻¹)) (moebius (ι γ) z) • L ∘L repMap F.rep γ⁻¹ s, ?_⟩
    have ht := tendsto_moebius_nhdsNE (ι γ⁻¹) hw
    rw [map_inv, moebius_inv_moebius _ hz, ← map_inv] at ht
    refine ((hder γ⁻¹ _ hw).smul ((((ContinuousLinearMap.compL ℂ V V X).flip
      (repMap F.rep γ⁻¹ s)).continuous.tendsto L).comp (hL.comp ht))).congr' ?_
    filter_upwards [hoff _ hw, hH _ hw] with u hu huH
    exact hφ γ⁻¹ u huH hu
  set ψ : ℂ → V →L[ℂ] X := fun w => limUnder (𝓝[≠] w) φ with hψ
  have hψl : ∀ w ∈ upperHalfPlaneSet, Tendsto φ (𝓝[≠] w) (𝓝 (ψ w)) := fun w hw =>
    tendsto_nhds_limUnder (hlim w hw)
  have hψe : ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w → ψ w = φ w := fun w hw hw' =>
    tendsto_nhds_unique (hψl w hw)
      ((hd w hw hw').continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hψn : ∀ w ∈ upperHalfPlaneSet, ∀ᶠ u in 𝓝[≠] w, ψ u = φ u := fun w hw => by
    filter_upwards [hoff w hw, hH w hw] with u hu huH using hψe u huH hu
  refine (F.exists_eq_comp hs (φ := ψ) (fun w hw => ?_) (fun γ w hw => ?_) fun w hw => ?_).imp
    fun T hT w hw hw' => by rw [← hψe w hw hw', hT w hw]
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ?_).differentiableAt.differentiableWithinAt
    · filter_upwards [hoff w hw, hH w hw] with u hu huH
      refine (hd u huH hu).congr_of_eventuallyEq ?_
      rw [← nhdsNE_sup_pure, EventuallyEq, eventually_sup]
      exact ⟨hψn u huH, by simpa using hψe u huH hu⟩
    · rw [continuousAt_iff_punctured_nhds]
      exact (hψl w hw).congr' ((hψn w hw).mono fun _ hu => hu.symm)
  · have h1 := (hder γ w hw).smul ((((ContinuousLinearMap.compL ℂ V V X).flip
      (repMap F.rep γ s)).continuous.tendsto _).comp ((hψl _ (moebius_mem (ι γ) hw)).comp
        (tendsto_moebius_nhdsNE (ι γ) hw)))
    refine tendsto_nhds_unique h1 ((hψl w hw).congr' ?_)
    filter_upwards [hoff w hw, hH w hw] with u hu huH using (hφ γ u huH hu).symm
  · have h1 := (((ContinuousLinearMap.compL ℂ V V X).flip F.proj).continuous.tendsto _).comp
      (hψl w hw)
    refine tendsto_nhds_unique h1 ((hψl w hw).congr' ?_)
    filter_upwards [hoff w hw, hH w hw] with u hu huH using (hP u huH hu).symm

/-- A combination of the members of the frame is determined by its values off an orbit. -/
theorem FormFrame.eq_of_comp_frame_offOrbit (F : FormFrame ι U κ V W) (h : IsProperCocompact ι)
    {s : E} (hs : s ∈ U) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T T' : W →L[ℂ] X} (hT : ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
      T ∘L F.frame (s, w) = T' ∘L F.frame (s, w)) : T = T' := by
  have hall : ∀ w ∈ upperHalfPlaneSet, (T - T') ∘L F.frame (s, w) = 0 := fun w hw => by
    have hc := (((ContinuousLinearMap.compL ℂ V W X (T - T')).continuous.tendsto _).comp
      ((F.continuousOn_frame hs).continuousAt (isOpen_upperHalfPlaneSet.mem_nhds
        hw)).tendsto).mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))
    refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_offOrbit h hz hw,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hw)] with u hu huH
    rw [Function.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_comp,
      hT u huH hu, sub_self]
  refine sub_eq_zero.1 (ContinuousLinearMap.ext fun x =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun c => ?_)
  exact DFunLike.congr_fun (F.eq_zero_of_comp_frame s hs (c ∘L (T - T')) fun w hw => by
    rw [ContinuousLinearMap.comp_assoc, hall w hw, ContinuousLinearMap.comp_zero]) x

end FurtherTheory.Faithful
