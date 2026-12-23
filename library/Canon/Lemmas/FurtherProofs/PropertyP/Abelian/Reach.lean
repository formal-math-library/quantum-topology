/-
Paths along which maps to the circle turn by given angles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Span

/-!
# Paths with given angles

Let finitely many maps of a manifold to the circle be given.  The points of the manifold with angles
for the values of the maps form a covering.  If it is connected, then smooth systems of paths lead
to every point, along which the maps turn by angles which we choose.

## Main definitions

* `FurtherProofs.PropertyP.HasAngles c p ℓ`: along the path `p` the maps turn by the angles `ℓ`.
* `FurtherProofs.PropertyP.PathSystem.HasTurn γ c a`: along the path to `x` they turn by `a x`.
* `FurtherProofs.PropertyP.angleCover O c x₀`: the covering.

## Main results

* `FurtherProofs.PropertyP.exists_hasTurn`: the paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Complex

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ x y : M} {O : Set M}
  {κ : Type*} {c : κ → M → ℂ}

/-- Along the path `p` the maps `c i` to the circle turn by the angles `ℓ i`. -/
structure HasAngles (c : κ → M → ℂ) (p : ℝ → M) (ℓ : κ → ℝ → ℝ) : Prop where
  continuous (i : κ) : Continuous (ℓ i)
  apply_zero (i : κ) : ℓ i 0 = 0
  apply_eq (i : κ) (s : ℝ) : c i (p s) = c i (p 0) * exp (ℓ i s * Complex.I)

/-- The paths of the system run to the points themselves, and along the path to `x` the maps `c i`
turn by the angles `a x i`. -/
structure PathSystem.HasTurn [Fintype κ] (γ : PathSystem e G x₀) (c : κ → M → ℂ) (a : M → κ → ℝ) :
    Prop where
  element_eq : γ.element = 1
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, κ → ℝ) ∞ a γ.source
  exists_hasAngles {x : M} (hx : x ∈ γ.source) :
    ∃ ℓ : κ → ℝ → ℝ, HasAngles c (fun s => γ.point (s, x)) ℓ ∧ ∀ i, ℓ i 1 = a x i

/-- The points of `O` with angles by which the maps `c i` differ there from their values at `x₀`. -/
def angleCover (O : Set M) (c : κ → M → ℂ) (x₀ : M) : Set ((κ → ℝ) × M) :=
  {z | z.2 ∈ O ∧ ∀ i, c i z.2 = c i x₀ * exp (z.1 i * Complex.I)}

/-- Two close angles of the same number are equal. -/
theorem eq_of_exp_eq {a b : ℝ} (h : exp (a * Complex.I) = exp (b * Complex.I))
    (hab : |a - b| < 2 * Real.pi) : a = b := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have h1 : a - b = n * (2 * Real.pi) := by
    have h2 : ((a - b : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  rw [h1, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h2 : |(n : ℝ)| < 1 := by
    by_contra! h3
    nlinarith [Real.two_pi_pos]
  have h3 : n = 0 := by
    rw [← Int.cast_abs] at h2
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3] at h1
  simp only [Int.cast_zero, zero_mul] at h1
  linarith

/-- Near a point finitely many smooth maps to the circle have small angles. -/
theorem exists_nhds_angle [Finite κ] (hc : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (c i))
    (hc1 : ∀ i x, ‖c i x‖ = 1) (x : M) : ∃ (U : Set M) (η : M → κ → ℝ), IsOpen U ∧ x ∈ U ∧
      (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => η y i) U) ∧
        ∀ y ∈ U, ∀ i, |η y i| < 1 ∧ c i y = c i x * exp (η y i * Complex.I) := by
  have h0 : ∀ i, c i x ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [hc1])
  let g : κ → M → ℂ := fun i y => (c i x)⁻¹ * c i y
  have hg : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g i) := fun i =>
    (ContinuousLinearMap.mul ℝ ℂ (c i x)⁻¹).contDiff.contMDiff.comp (hc i)
  have hs : ∀ {z : ℂ}, z ∈ slitPlane → ContDiffAt ℝ ∞ (fun w : ℂ => (log w).im) z := fun hz =>
    imCLM.contDiff.contDiffAt.comp _ ((contDiffAt_log hz (n := ∞)).restrict_scalars ℝ)
  have hU : ∀ i, IsOpen {y | g i y ∈ slitPlane ∧ |(log (g i y)).im| < 1} := fun i => by
    refine ContinuousOn.isOpen_inter_preimage (f := fun y => |(log (g i y)).im|)
      (fun y hy => ?_) (isOpen_slitPlane.preimage (hg i).continuous) isOpen_Iio
    exact ((hs hy).continuousAt.comp (f := g i)
      (hg i).continuous.continuousAt).abs.continuousWithinAt
  refine ⟨⋂ i, {y | g i y ∈ slitPlane ∧ |(log (g i y)).im| < 1}, fun y i => (log (g i y)).im,
    isOpen_iInter_of_finite hU, mem_iInter.2 fun i => ?_, fun i y hy => ?_, fun y hy i => ?_⟩
  · have h1 : g i x = 1 := inv_mul_cancel₀ (h0 i)
    refine ⟨h1 ▸ one_mem_slitPlane, ?_⟩
    rw [h1, log_one, zero_im, abs_zero]
    exact one_pos
  · exact ((hs (mem_iInter.1 hy i).1).contMDiffAt.comp y (hg i y)).contMDiffWithinAt
  · refine ⟨(mem_iInter.1 hy i).2, ?_⟩
    have h1 : ‖g i y‖ = 1 := by rw [norm_mul, norm_inv, hc1, hc1, inv_one, one_mul]
    have h2 := norm_mul_exp_arg_mul_I (g i y)
    rw [h1, ofReal_one, one_mul, ← log_im] at h2
    rw [h2, mul_inv_cancel_left₀ (h0 i)]

variable [Fintype κ]

/-- The angles on the path to a point are angles for the values. -/
theorem PathSystem.HasTurn.apply_eq {γ : PathSystem e G x₀} {a : M → κ → ℝ} (h : γ.HasTurn c a)
    (hx : x ∈ γ.source) (i : κ) : c i x = c i x₀ * exp (a x i * Complex.I) := by
  obtain ⟨ℓ, hℓ, ha⟩ := h.exists_hasAngles hx
  have h1 := hℓ.apply_eq i 1
  rwa [γ.point_zero hx, γ.point_one hx, h.element_eq, one_smul, ha] at h1

/-- **The angles are added** when paths are composed. -/
theorem PathSystem.HasTurn.append {γ : PathSystem e G x₀} {a : M → κ → ℝ} (h : γ.HasTurn c a)
    (ht : IsTwist e q) (hy : y ∈ γ.source) {ε : PathSystem e G y} {b : M → κ → ℝ}
    (hε : ε.HasTurn c b) :
    (PathSystem.append (γ.path hy) ε ht).HasTurn c fun x i => a y i + b x i := by
  obtain ⟨ℓ, hℓ, hℓ1⟩ := h.exists_hasAngles hy
  refine ⟨by rw [← one_mul (1 : G)]; exact congrArg₂ (· * ·) h.element_eq hε.element_eq,
    contMDiffOn_pi_space.2 fun i => contMDiffOn_const.add (contMDiffOn_pi_space.1 hε.contMDiffOn i),
    fun {x} (hx : x ∈ ε.source) => ?_⟩
  obtain ⟨m, hm, hm1⟩ := hε.exists_hasAngles hx
  refine ⟨fun i s => ℓ i (firstStep s) + m i (lastStep s), ⟨fun i =>
    ((hℓ.continuous i).comp contDiff_firstStep.continuous).add
      ((hm.continuous i).comp contDiff_lastStep.continuous), fun i => ?_, fun i s => ?_⟩,
    fun i => ?_⟩
  · simp only [firstStep_zero, hℓ.apply_zero, lastStep_eq_zero (show (0 : ℝ) ≤ 2 / 3 by norm_num),
      hm.apply_zero, add_zero]
  · show c i (appendPoint (γ.path hy) ε (s, x)) =
      c i ((PathSystem.append (γ.path hy) ε ht).point (0, x)) * _
    rw [(PathSystem.append (γ.path hy) ε ht).point_zero hx]
    rcases lt_or_ge s (2 / 3) with h4 | h4
    · rw [appendPoint_of_lt h4 hx, lastStep_eq_zero h4.le, hm.apply_zero, add_zero]
      exact (hℓ.apply_eq i (firstStep s)).trans (by rw [γ.point_zero hy])
    · have h5 : 1 / 3 < s := by linarith
      have h6 := hm.apply_eq i (lastStep s)
      rw [ε.point_zero hx, h.apply_eq hy, ← hℓ1, mul_assoc, ← exp_add] at h6
      rw [appendPoint_of_gt h5 hx, h.element_eq, one_smul, h6, firstStep_eq_one h5.le, ofReal_add,
        add_mul]
  · show ℓ i (firstStep 1) + m i (lastStep 1) = _
    rw [firstStep_eq_one (by norm_num), lastStep_one, hℓ1, hm1]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Segments in a part of a chart on which the maps have angles. -/
theorem PathSystem.hasTurn_segment (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {U : Set M}
    {η : M → κ → ℝ} (hη : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => η y i) U)
    (hηc : ∀ z ∈ U, ∀ i, c i z = c i x * exp (η z i * Complex.I)) {B : Set E}
    (hB : IsConvexPart I x B) (hBU : chartPart I x B ⊆ U) (hy : y ∈ chartPart I x B) :
    (segment he ht hB hy (1 : G)).HasTurn c fun z i => η z i - η y i := by
  have hs : ∀ {z}, z ∈ (segment he ht hB hy (1 : G)).source → z ∈ chartPart I x B :=
    fun {z} hz => (one_smul G z) ▸ hz
  have hU : (segment he ht hB hy (1 : G)).RunsIn U := runsIn_segment he ht hB hy hBU 1
  refine ⟨rfl, contMDiffOn_pi_space.2 fun i => ((hη i).mono fun z hz => hBU (hs hz)).sub
    contMDiffOn_const, fun {z} hz => ⟨fun i s =>
      η ((segment he ht hB hy (1 : G)).point (s, z)) i - η y i, ⟨fun i => ?_, fun i => ?_,
        fun i s => ?_⟩, fun i => ?_⟩⟩
  · exact ((hη i).continuousOn.comp_continuous (continuous_point hz) fun s => hU z hz s).sub
      continuous_const
  · simp only [(segment he ht hB hy (1 : G)).point_zero hz, sub_self]
  · simp only [(segment he ht hB hy (1 : G)).point_zero hz]
    rw [hηc _ (hU z hz s), hηc y (hBU hy), mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  · simp only [(segment he ht hB hy (1 : G)).point_one hz]
    show η ((1 : G) • z) i - _ = _
    rw [one_smul]

/-- **Paths with given angles.**  If the covering is connected, there are smooth systems of paths to
all its points. -/
theorem exists_hasTurn (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hc : ∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (c i)) (hc1 : ∀ i x, ‖c i x‖ = 1) (hx₀ : x₀ ∈ O)
    (hO : IsPreconnected (angleCover O c x₀)) {z : (κ → ℝ) × M} (hz : z ∈ angleCover O c x₀) :
    ∃ (γ : PathSystem e G x₀) (a : M → κ → ℝ), γ.HasTurn c a ∧ z.2 ∈ γ.source ∧ a z.2 = z.1 := by
  let V : Set ((κ → ℝ) × M) := {z | ∃ (γ : PathSystem e G x₀) (a : M → κ → ℝ), γ.HasTurn c a ∧
    z.2 ∈ γ.source ∧ ∀ i, |z.1 i - a z.2 i| < 1}
  have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hc0 : ∀ i x, c i x ≠ 0 := fun i x => norm_ne_zero_iff.1 (by simp [hc1])
  have key : ∀ {z} {γ : PathSystem e G x₀} {a : M → κ → ℝ}, z ∈ angleCover O c x₀ →
      γ.HasTurn c a → z.2 ∈ γ.source → (∀ i, |z.1 i - a z.2 i| < 4) → a z.2 = z.1 :=
    fun {z γ a} hz h hx hi => funext fun i => (eq_of_exp_eq (mul_left_cancel₀ (hc0 i x₀)
      ((hz.2 i).symm.trans (h.apply_eq hx i))) ((hi i).trans_le hpi)).symm
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨γ, a, h, hx, hi⟩ => ?_
    have h1 : ∀ i, ContinuousAt (fun z : (κ → ℝ) × M => |z.1 i - a z.2 i|) z := fun i =>
      (((continuous_apply i).comp continuous_fst).continuousAt.sub (ContinuousAt.comp
        (f := fun z : (κ → ℝ) × M => z.2) (g := fun x => a x i)
          (((contMDiffOn_pi_space.1 h.contMDiffOn i).continuousOn).continuousAt
            (γ.isOpen_source.mem_nhds hx)) continuousAt_snd)).abs
    filter_upwards [continuousAt_snd.eventually_mem (γ.isOpen_source.mem_nhds hx),
      eventually_all.2 fun i => (h1 i).eventually (gt_mem_nhds (hi i))] with w hw hw'
    exact ⟨γ, a, h, hw, hw'⟩
  have h0 : ((0, x₀) : (κ → ℝ) × M) ∈ V := by
    obtain ⟨U, η, hU, hxU, hη, hηc⟩ := exists_nhds_angle hc hc1 x₀
    obtain ⟨B, hB, hxB, hBU⟩ := exists_isConvexPart (I := I) hU hxU
    refine ⟨_, _, PathSystem.hasTurn_segment he ht hη (fun z hz i => (hηc z hz i).2) hB hBU hxB, ?_,
      fun i => ?_⟩
    · show (1 : G) • x₀ ∈ chartPart I x₀ B
      rwa [one_smul]
    · simp
  have hcl : closure V ∩ angleCover O c x₀ ⊆ V := by
    rintro ⟨b, x⟩ ⟨hV', hx⟩
    obtain ⟨U, η, hU, hxU, hη, hηc⟩ := exists_nhds_angle hc hc1 x
    obtain ⟨B, hB, hxB, hBU⟩ := exists_isConvexPart (I := I) hU hxU
    have h1 : ∀ i, ContinuousAt (fun z : (κ → ℝ) × M => |z.1 i - b i|) (b, x) := fun i =>
      (((continuous_apply i).comp continuous_fst).sub continuous_const).abs.continuousAt
    obtain ⟨⟨b', y⟩, ⟨hb, hyB⟩, γ, a, h, hy, hi⟩ := mem_closure_iff_nhds.1 hV' _ (inter_mem
      (eventually_all.2 fun i => (h1 i).eventually (gt_mem_nhds (show |b i - b i| < 1 by simp)))
      (continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_preimage' x hB.isOpen).mem_nhds hxB)))
    have h2 := h.append ht hy (PathSystem.hasTurn_segment he ht hη (fun z hz i => (hηc z hz i).2) hB
      hBU hyB)
    have hx' : x ∈ (PathSystem.append (γ.path hy) (PathSystem.segment he ht hB hyB 1)
        ht).source := by
      show (1 : G) • x ∈ chartPart I x B
      rwa [one_smul]
    refine ⟨_, _, h2, hx', fun i => ?_⟩
    rw [congrFun (key hx h2 hx' fun i => ?_) i, sub_self, abs_zero]
    · exact one_pos
    · have h3 := abs_lt.1 (hb i)
      have h4 := abs_lt.1 (hi i)
      have h5 := abs_lt.1 (hηc y (hBU hyB) i).1
      have h6 := abs_lt.1 (hηc x hxU i).1
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨γ, a, h, hx, hi⟩ := hO.subset_of_closure_inter_subset hV
    ⟨(0, x₀), ⟨hx₀, fun i => by simp⟩, h0⟩ hcl hz
  exact ⟨γ, a, h, hx, key hz h hx fun i => (hi i).trans (by norm_num)⟩

end FurtherProofs.PropertyP
