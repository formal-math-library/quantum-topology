/-
A punctured surface as a surface with cylindrical ends.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndCylinders
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIntegrable
import Canon.Lemmas.FloerApplications.Taubes.Surface.TurnedFrames

/-!
# The ends of a punctured surface

A punctured surface is a compact piece with one half of the cylinder over the circle of length one
for each puncture.  If the vector field of the surface is turned so that it is the direction of the
line on the ends, then the functions of class `L²_1` stay the same, and the operator
`f ↦ df(X) + i df(iX)` is multiplied by the turns.

## Main definition

* `FarFloer.Taubes.SurfaceEnds hX R₀`: the ends, and functions and operators in the turned frame.

## Main results

* `FarFloer.Taubes.exists_endTime`: the time on the ends, extended to the surface.
* `FarFloer.Taubes.exists_surfaceEnds`: the ends may begin at each late time.
-/

universe u

open Complex EmbeddedContact MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ}

variable (v σ) in
/-- **The time on the ends**, extended to the surface. -/
theorem exists_endTime : ∃ (H : v.Domain → ℝ) (R : ℝ),
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H v.interior ∧
      (∀ C, IsCompact {z : surface v | H z ≤ C}) ∧
      (∀ p ∈ v.punctures, ∀ ζ : ℂ, R < σ p * ζ.re → H (endMap v p (σ p) ζ) = σ p * ζ.re) ∧
      (∀ z ∈ v.interior, R < H z → ∃ p ∈ v.punctures, ∃ ζ : ℂ, R < σ p * ζ.re ∧
        endMap v p (σ p) ζ = z) ∧
      ∀ p ∈ v.punctures, ∀ q ∈ v.punctures, ∀ ζ ζ' : ℂ, R < σ p * ζ.re → R < σ q * ζ'.re →
        endMap v p (σ p) ζ = endMap v q (σ q) ζ' → p = q := by
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun p => ((σ p : ℤ) : ℝ)
  obtain ⟨U, hU, hUd⟩ := v.punctures.finite_toSet.t2_separation
  have h1 (p : v.Domain) : ∃ R : ℝ, p ∈ v.punctures → ∀ ζ : ℂ, R < σ p * ζ.re →
      endMap v p (σ p) ζ ∈ U p ∧ H (endMap v p (σ p) ζ) = σ p * ζ.re := by
    by_cases hp : p ∈ v.punctures
    · obtain ⟨R, hR⟩ := exists_endMap (σ p) (Filter.Eventually.and
        (nhdsWithin_le_nhds ((hU p).2.mem_nhds (hU p).1)) (hH.eventually_eq p hp))
      refine ⟨R, fun _ ζ hζ => ?_⟩
      obtain ⟨h1, -, h2, h3⟩ := hR ζ hζ
      obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h1
      refine ⟨h2, h3.trans ?_⟩
      rw [hn]
      simp
    · exact ⟨0, fun h => absurd h hp⟩
  choose r hr using h1
  obtain ⟨R₁, hR₁⟩ := (v.punctures.finite_toSet.image r).bddAbove
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) (ζ : ℂ) (hζ : R₁ < σ p * ζ.re) :=
    hr p hp ζ ((hR₁ (mem_image_of_mem r hp)).trans_lt hζ)
  have hc : ContinuousOn H v.interior := hH.contMDiffOn.continuousOn
  have h3 (C : ℝ) : IsCompact {z | z ∈ v.interior ∧ H z ≤ C} := by
    refine (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)).isCompact
    by_cases hz' : z ∈ v.interior
    · filter_upwards [(hc.continuousAt (isOpen_punctured.mem_nhds hz')).eventually_const_lt
        (not_le.1 fun h => hz ⟨hz', h⟩)] with y hy h
      exact hy.not_ge h.2
    · have hzp : z ∈ v.punctures := not_not.1 hz'
      filter_upwards [eventually_nhdsWithin_iff.1 (((tendsto_re_endCoordinate z
        (σ z)).eventually_gt_atTop C).and (hH.eventually_eq z hzp))] with y hy h
      obtain ⟨h3, h4⟩ := hy fun e : y = z => hz' (e ▸ h.1)
      exact (h4 ▸ h3).not_ge h.2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z ∈ v.interior, B < H z → ∃ p ∈ v.punctures,
      z ∈ endMap v p (σ p) '' endStrip (σ p) R₁ := by
    have h4 := isCompact_univ.induction_on (p := fun S : Set v.Domain => ∃ B : ℝ, ∀ z ∈ S,
      z ∈ v.interior → B < H z → ∃ p ∈ v.punctures, z ∈ endMap v p (σ p) '' endStrip (σ p) R₁)
      ⟨0, fun z hz => hz.elim⟩ (fun S S' h ⟨B, hB⟩ => ⟨B, fun z hz => hB z (h hz)⟩)
      (fun S S' ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun z hz hz' h => hz.elim
        (fun hz => hB z hz hz' ((le_max_left _ _).trans_lt h))
          fun hz => hB' z hz hz' ((le_max_right _ _).trans_lt h)⟩) fun z _ => ?_
    · exact h4.imp fun B hB z => hB z (mem_univ z)
    rw [nhdsWithin_univ]
    by_cases hz : z ∈ v.interior
    · exact ⟨_, (hc.continuousAt (isOpen_punctured.mem_nhds hz)).eventually_lt_const (lt_add_one _),
        H z + 1, fun y hy _ h => absurd hy h.not_gt⟩
    · exact ⟨_, eventually_nhdsWithin_iff.1 (eventually_mem_endStrip z (σ z) R₁), 0,
        fun y hy hy' _ => ⟨z, not_not.1 hz, hy fun e : y = z => hz (e ▸ hy')⟩⟩
  refine ⟨H, max R₁ B, hH.contMDiffOn, fun C => ?_, fun p hp ζ hζ =>
    (h2 p hp ζ ((le_max_left _ _).trans_lt hζ)).2, fun z hz hz' => ?_,
    fun p hp q hq ζ ζ' hζ hζ' h => ?_⟩
  · refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert h3 C
    ext z
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩⟩
  · obtain ⟨p, hp, ζ, hζ, rfl⟩ := hB z hz ((le_max_right _ _).trans_lt hz')
    refine ⟨p, hp, ζ, ?_, rfl⟩
    rwa [← (h2 p hp ζ hζ.1).2]
  · by_contra hpq
    exact disjoint_left.1 (hUd hp hq hpq) (h2 p hp ζ ((le_max_left _ _).trans_lt hζ)).1
      (h ▸ (h2 q hq ζ' ((le_max_left _ _).trans_lt hζ')).1)

set_option genInjectivity false in
/-- **The ends of a punctured surface**, which begin at the distance `R₀`, and the functions and
operators in a frame that is the one of the cylinder there. -/
structure SurfaceEnds (hX : IsSurfaceField v σ l X) (R₀ : ℝ) where
  /-- The frame. -/
  metric : MetricFrame 𝓘(ℝ, ℂ) (surface v) 2
  /-- The time on the ends. -/
  time : surface v → ℝ
  /-- The ends as parts of the cylinder. -/
  map (k : v.punctures) : OpenPartialHomeomorph (ℝ × Circle) (surface v)
  mem_source (k : v.punctures) (p : ℝ × Circle) :
    p ∈ (map k).source ↔ 0 < ((σ k.1 : ℤ) : ℝ) * p.1
  isIdentification (k : v.punctures) : circleMetric.cylinder.IsIdentification metric (map k)
  isEndSystem : IsEndSystem time fun k => circularEnd (σ k.1) (mem_source k) (isIdentification k)
  map_apply (k : v.punctures) (s t : ℝ) : 0 < ((σ k.1 : ℤ) : ℝ) * s →
    (map k (s, Circle.exp (2 * Real.pi * t)) : v.Domain) =
      endMap v k.1 (σ k.1) (s + (σ k.1 : ℤ) * R₀ + t * I)
  mem_target (k : v.punctures) (ζ : ℂ) : R₀ < σ k.1 * ζ.re →
    chartAt ℂ k.1 k.1 + exp (-(2 * Real.pi * (σ k.1 : ℤ) * ζ)) ∈ (chartAt ℂ k.1).target
  volume_eq : metric.volume = (surfaceMetric hX).volume
  /-- The functions of class `L²_1`. -/
  jets : SobolevField hX ≃L[ℝ] (MetricBundle.trivial metric ℂ).jets
  jetValue_jets (K : SobolevField hX) : (MetricBundle.trivial metric ℂ).jetValue (jets K)
    =ᵐ[metric.volume] (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K
  norm_jetGradient_jets (K : SobolevField hX) : ∀ᵐ z ∂metric.volume,
    ‖(MetricBundle.trivial metric ℂ).jetGradient (jets K) z‖ =
      ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetGradient K z‖
  /-- The derivatives along `X` and `i X`, read in the frame. -/
  derivs : surface v → (PiLp 2 fun _ : Fin 2 => ℂ) →L[ℝ] ℂ × ℂ
  norm_derivs_apply_le (z : surface v) (P : PiLp 2 fun _ : Fin 2 => ℂ) : ‖derivs z P‖ ≤ ‖P‖
  weakJet_eq (K : SobolevField hX) : ∀ᵐ z ∂metric.volume, weakJet hX K z =
    ((MetricBundle.trivial metric ℂ).jetValue (jets K) z,
      derivs z ((MetricBundle.trivial metric ℂ).jetGradient (jets K) z))
  /-- The turns of the frame. -/
  turn : surface v → ℂ
  norm_turn (z : surface v) : ‖turn z‖ = 1
  turn_eq (k : v.punctures) (z : surface v) :
    z ∈ (map k).target → turn z = endTurn v k.1 (σ k.1) (l k.1) z
  /-- The square integrable functions are turned. -/
  squares : SquareField hX ≃L[ℝ] Lp ℂ 2 metric.volume
  squares_apply (f : SquareField hX) : squares f =ᵐ[metric.volume] fun z => turn z * f z
  squares_diracOperator (K : SobolevField hX) :
    squares ((MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 K) =
      (MetricBundle.trivial metric ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 (jets K)

/-- **The ends of a punctured surface** may begin at each late time. -/
theorem exists_surfaceEnds (hX : IsSurfaceField v σ l X) :
    ∃ R : ℝ, ∀ R₀ ≥ R, Nonempty (SurfaceEnds hX R₀) := by
  classical
  obtain ⟨H, R₁, hH, hHc, h1, h2, h3⟩ := exists_endTime v σ
  choose r hr using fun k : v.punctures => exists_circularCylinder hX k.2
  choose r' hr' using fun k : v.punctures => exists_endMap (p := k.1) (σ k.1) (.of_forall fun _ =>
    trivial)
  obtain ⟨R₂, hR₂⟩ := (finite_range fun k => max (r k) (r' k)).bddAbove
  refine ⟨max R₁ R₂, fun R₀ hR₀ => ?_⟩
  let w (k : v.punctures) : ℂ := (σ k.1 : ℤ) * R₀
  have hw (k : v.punctures) : ((σ k.1 : ℤ) : ℝ) * (w k).re = R₀ := by
    have hσ : ((σ k.1 : ℤ) : ℝ) * (σ k.1 : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    simp [w, ← mul_assoc, hσ]
  choose j hs hj hj1 hj2 hjc hj3 using fun k => hr k (w k)
    (((le_max_left _ _).trans (hR₂ (mem_range_self k))).trans
      ((le_max_right _ _).trans (hR₀.le.trans_eq (hw k).symm)))
  have h4 (k : v.punctures) {ζ : ℂ} (hζ : 0 < σ k.1 * ζ.re) : R₀ < σ k.1 * (ζ + w k).re := by
    rw [add_re, mul_add, hw]
    linarith
  have h5 (k : v.punctures) {ζ : ℂ} (hζ : 0 < σ k.1 * ζ.re) : R₁ < σ k.1 * (ζ + w k).re :=
    ((le_max_left _ _).trans hR₀).trans_lt (h4 k hζ)
  have h6 (k : v.punctures) (z : surface v) (hz : z ∈ (j k).target) : ∃ ζ : ℂ, 0 < σ k.1 * ζ.re ∧
      (z : v.Domain) = endMap v k.1 (σ k.1) (ζ + w k) := by
    obtain ⟨ζ, hζ⟩ := circularPoint_surjective ((j k).symm z)
    have h7 : 0 < σ k.1 * ζ.re := (hs k _).1 (hζ ▸ (j k).map_target hz)
    exact ⟨ζ, h7, by rw [← hj k ζ h7, hζ, (j k).right_inv hz]⟩
  have h7 : Pairwise (Function.onFun Disjoint fun k => (j k).target) := fun k k' hk =>
    disjoint_left.2 fun z hz hz' => hk <| by
      obtain ⟨ζ, hζ, h8⟩ := h6 k z hz
      obtain ⟨ζ', hζ', h9⟩ := h6 k' z hz'
      exact Subtype.ext (h3 _ k.2 _ k'.2 _ _ (h5 k hζ) (h5 k' hζ') (h8.symm.trans h9))
  let V (z : surface v) : Circle := ∏ k, if z ∈ (j k).target then
    ⟨endTurn v k.1 (σ k.1) (l k.1) z, mem_sphere_zero_iff_norm.2 (norm_endTurn _ _)⟩ else 1
  have hV (z : surface v) : (V z : ℂ) = ∏ k, if z ∈ (j k).target then
      endTurn v k.1 (σ k.1) (l k.1) z else 1 :=
    (map_prod Circle.coeHom _ _).trans
      (Finset.prod_congr rfl fun k _ => apply_ite Circle.coeHom _ _ _)
  have hVm : Measurable fun z => (V z : ℂ) := by
    simp only [hV]
    exact Finset.measurable_fun_prod _ fun k _ => (hjc k).measurable_piecewise continuousOn_const
      (j k).open_target.measurableSet
  have hVk (k : v.punctures) (z : surface v) (hz : z ∈ (j k).target) :
      (V z : ℂ) = endTurn v k.1 (σ k.1) (l k.1) z := by
    rw [hV, Finset.prod_eq_single k (fun k' _ hk => if_neg fun h => disjoint_left.1 (h7 hk) h hz)
      (fun h => absurd (Finset.mem_univ k) h), if_pos hz]
  obtain ⟨T, hT, hTv, a, b, ha1, ha2, ⟨U, hU, haU⟩, hb, hab⟩ := exists_turnedFrame hX hVm
  have hjT (k : v.punctures) : circleMetric.cylinder.IsIdentification T (j k) :=
    ⟨hj1 k, hj2 k, fun i q hq => by rw [hj3 k i q hq, hT, hVk k _ ((j k).map_source hq)]⟩
  have hE : IsEndSystem (fun z : surface v => H z - R₀) fun k =>
      circularEnd (σ k.1) (hs k) (hjT k) := by
    refine ⟨?_, fun C => ?_, fun k q hq => ?_, ?_, h7⟩
    · exact (hH.comp_contMDiff contMDiff_subtype_val fun z => z.2).sub contMDiff_const
    · simpa only [sub_le_iff_le_add] using hHc (C + R₀)
    · obtain ⟨ζ, rfl⟩ := circularPoint_surjective q
      have hζ : 0 < σ k.1 * ζ.re := (hs k _).1 hq
      show H (j k (circularPoint ζ)) - R₀ = σ k.1 * ζ.re
      rw [hj k ζ hζ, h1 _ k.2 _ (h5 k hζ), add_re, mul_add, hw, add_sub_cancel_right]
    · refine subset_antisymm (iUnion_subset fun k z hz => ?_) fun z hz => mem_iUnion.2 ?_
      · obtain ⟨ζ, hζ, h8⟩ := h6 k z hz
        show 0 < H z - R₀
        rw [h8, h1 _ k.2 _ (h5 k hζ), sub_pos]
        exact h4 k hζ
      · have hz' : R₀ < H z := sub_pos.1 hz
        obtain ⟨p, hp, ζ, hζ, h8⟩ := h2 z z.2 (((le_max_left _ _).trans hR₀).trans_lt hz')
        rw [← h8, h1 p hp ζ hζ] at hz'
        have h9 : 0 < σ p * (ζ - w ⟨p, hp⟩).re := by
          rw [sub_re, mul_sub, hw ⟨p, hp⟩]
          exact sub_pos.2 hz'
        have h10 : j ⟨p, hp⟩ (circularPoint (ζ - w ⟨p, hp⟩)) = z :=
          Subtype.ext ((hj ⟨p, hp⟩ _ h9).trans (by rw [sub_add_cancel, h8]))
        exact ⟨⟨p, hp⟩, h10 ▸ (j ⟨p, hp⟩).map_source ((hs ⟨p, hp⟩ _).2 h9)⟩
  have hm (k : v.punctures) (s t : ℝ) (hst : 0 < ((σ k.1 : ℤ) : ℝ) * s) :
      (j k (s, Circle.exp (2 * Real.pi * t)) : v.Domain) =
        endMap v k.1 (σ k.1) (s + (σ k.1 : ℤ) * R₀ + t * I) := by
    have h8 : circularPoint (s + t * I) = (s, Circle.exp (2 * Real.pi * t)) := by
      simp [circularPoint]
    rw [← h8, hj k (s + t * I) (by simpa using hst)]
    congr 1
    simp only [w]
    ring
  exact ⟨⟨T, _, j, hs, hjT, hE, hm, fun k ζ hζ => (hr' k ζ ((((le_max_right _ _).trans
    (hR₂ (mem_range_self k))).trans ((le_max_right _ _).trans hR₀.le)).trans_lt hζ)).1, hTv, a, ha1,
    ha2, U, hU, fun K => by
      filter_upwards [ha1 K, haU K] with z h8 h9
      rw [h8, ← h9]
      rfl, fun z => V z, fun z => Circle.norm_coe _, hVk, b, hb, hab⟩⟩

end FarFloer.Taubes
