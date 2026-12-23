/-
Frames of a pulled back line bundle off a finite set.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineExistence
import Canon.Lemmas.GromovWitten.FixedMaps.PowerMap
import Canon.Lemmas.RiemannSurface.FibreCount
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Frames of a pulled back line bundle

A section of the pull back of `O(l)` to a Riemann surface has coefficients in the two frames.  On a
compact surface there is a frame off a finite set, with simple poles or zeros there, and the set may
be chosen off a given one.

## Main definitions

* `GromovWitten.FixedMaps.frameRatio`: the factor between the coefficients in the two frames.
* `GromovWitten.FixedMaps.IsLineFrame`: frames off a finite set.

## Main results

* `GromovWitten.FixedMaps.exists_isLineFrame`: frames off a finite set.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {φ : Y → OnePoint ℂ} {l : ℤ} {b b' : Bool}

/-- The factor between the coefficients of a section of `O(l)` in the frames `b` and `b'`. -/
def frameRatio (l : ℤ) (b b' : Bool) (q : OnePoint ℂ) : ℂ :=
  if b = b' then 1 else frameCoord b q ^ l

theorem exists_coe_eq_of_ne {q : OnePoint ℂ} (hbb : b ≠ b') (hb : q ≠ framePole b)
    (hb' : q ≠ framePole b') : ∃ z : ℂ, z ≠ 0 ∧ q = z := by
  have h : ∀ c, q ≠ framePole c := fun c => by
    cases b <;> cases b' <;> cases c <;> simp_all
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (h false)
  exact ⟨z, fun hz => h true (congrArg _ hz), rfl⟩

/-- The coefficients in one frame are those in another, times the factor. -/
theorem eq_frameRatio_mul {u : Bool → ℂ} {q : OnePoint ℂ}
    (hu : ∀ z : ℂ, z ≠ 0 → q = z → u false = z ^ l * u true) (hb : q ≠ framePole b)
    (hb' : q ≠ framePole b') : u b = frameRatio l b b' q * u b' := by
  obtain rfl | hbb := eq_or_ne b b'
  · rw [frameRatio, if_pos rfl, one_mul]
  obtain ⟨z, hz, rfl⟩ := exists_coe_eq_of_ne hbb hb hb'
  have h := hu z hz rfl
  rw [frameRatio, if_neg hbb, frameCoord_coe hz]
  cases b <;> cases b'
  · exact absurd rfl hbb
  · exact h
  · rw [if_pos rfl, h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hz, one_zpow, one_mul]
  · exact absurd rfl hbb

theorem frameRatio_mul_neg {q : OnePoint ℂ} (hb : q ≠ framePole b) (hb' : q ≠ framePole b') :
    frameRatio l b b' q * frameRatio (-l) b b' q = 1 := by
  obtain rfl | hbb := eq_or_ne b b'
  · simp [frameRatio]
  obtain ⟨z, hz, rfl⟩ := exists_coe_eq_of_ne hbb hb hb'
  have h0 : frameCoord b (z : OnePoint ℂ) ≠ 0 := by
    rw [frameCoord_coe hz]
    cases b
    exacts [hz, inv_ne_zero hz]
  rw [frameRatio, if_neg hbb, frameRatio, if_neg hbb, ← zpow_add₀ h0, add_neg_cancel, zpow_zero]

omit [RiemannSurface Y] in
theorem mdifferentiableAt_frameRatio (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {y : Y}
    (hb : φ y ≠ framePole b) (hb' : φ y ≠ framePole b') :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => frameRatio l b b' (φ x)) y := by
  obtain rfl | hbb := eq_or_ne b b'
  · simp only [frameRatio, if_true]
    exact mdifferentiableAt_const
  obtain ⟨z, hz, hy⟩ := exists_coe_eq_of_ne hbb hb hb'
  simp only [frameRatio, if_neg hbb]
  refine ((differentiableAt_zpow.2 (.inl ?_)).mdifferentiableAt).comp y
    (mdifferentiableAt_frameCoord hφ hb)
  rw [hy, frameCoord_coe hz]
  cases b
  exacts [hz, inv_ne_zero hz]

/-- The section `s` of `φ^* O(l)` is a **frame off `Q`**: a pair of functions, as in
`GromovWitten.FixedMaps.lineSections`, that are holomorphic without zeros off the set `Q`, where
their frames are defined, and have at most simple poles in `Q`. -/
structure IsLineFrame (φ : Y → OnePoint ℂ) (l : ℤ) (s : Bool → Y → ℂ) (Q : Finset Y) : Prop where
  /-- The functions are holomorphic and have no zeros off `Q`. -/
  mdifferentiableAt : ∀ b, ∀ y ∉ Q, φ y ≠ framePole b →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s b) y ∧ s b y ≠ 0
  /-- The first function is `φ ^ l` times the second. -/
  eq_zpow_mul : ∀ y (z : ℂ), z ≠ 0 → φ y = z → s false y = z ^ l * s true y
  /-- The poles in `Q` are simple. -/
  exists_analyticAt : ∀ y ∈ Q, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (chartAt ℂ y y) ∧
    ∀ᶠ z in 𝓝[≠] chartAt ℂ y y,
      (z - chartAt ℂ y y) * s (frameAt φ y) ((chartAt ℂ y).symm z) = G z

/-- **Frames off a finite set.** -/
theorem exists_isLineFrame [CompactSpace Y] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (l : ℤ) {E : Set Y}
    (hE : E.Finite) : ∃ s Q, IsLineFrame φ l s Q ∧ Disjoint (Q : Set Y) E := by
  obtain rfl | hl := eq_or_ne l 0
  · exact ⟨fun _ _ => 1, ∅, ⟨fun b y _ _ => ⟨mdifferentiableAt_const, one_ne_zero⟩,
      fun _ _ _ _ => by simp, fun y hy => absurd hy (Finset.notMem_empty y)⟩, by simp⟩
  set N := l.natAbs with hN
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.2 hl
  set ψ : Y → OnePoint ℂ := fun y => OnePoint.map (fun z : ℂ => z ^ N) (φ y) with hψdef
  have hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := (mdifferentiable_map_pow hN0).comp hφ
  obtain ⟨a, ha⟩ : ∃ a : ℂ, (a : OnePoint ℂ) ∉
      {q | ∃ x, ψ x = q ∧ ∀ U ∈ 𝓝 x, ¬ InjOn ψ U} ∪ ψ '' E ∪ {((0 : ℂ) : OnePoint ℂ)} := by
    have := (((RiemannSurfaceFibre.finite_not_simple_value hψ).union (hE.image ψ)).union
      (finite_singleton ((0 : ℂ) : OnePoint ℂ))).preimage
        (OnePoint.coe_injective (X := ℂ)).injOn
    exact this.infinite_compl.nonempty
  simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, not_or, not_exists, not_and, not_forall,
    not_not] at ha
  obtain ⟨⟨ha1, haE⟩, ha0⟩ := ha
  have hQ : (ψ ⁻¹' {(a : OnePoint ℂ)}).Finite := by
    refine (isClosed_singleton.preimage hψ.continuous).isCompact.finite
      (isDiscrete_iff_nhdsWithin.2 fun x hx => ?_)
    obtain ⟨U, hU, hinj⟩ := ha1 x hx
    refine le_antisymm (le_pure_iff.2 ?_) (pure_le_nhdsWithin hx)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with y hy hyU
    exact hinj hyU (mem_of_mem_nhds hU) (hy.trans hx.symm)
  set σ : Bool → Y → ℂ := fun b y =>
    if b then 1 - a * frameCoord b (φ y) ^ N else frameCoord b (φ y) ^ N - a
  have hσ0 : ∀ b y, φ y ≠ framePole b → (σ b y = 0 ↔ ψ y = a) := fun b y hy => by
    simp only [σ, ψ]
    generalize φ y = q at hy ⊢
    induction q using OnePoint.rec with
    | infty =>
      cases b
      · exact absurd rfl hy
      · simp [frameCoord, chartInfty_apply, hN0]
    | coe z =>
      have h1 : OnePoint.map (fun z : ℂ => z ^ N) (z : OnePoint ℂ) = ((z ^ N : ℂ) : OnePoint ℂ) :=
        rfl
      rw [h1, OnePoint.coe_injective.eq_iff]
      cases b
      · simp [frameCoord, sub_eq_zero]
      · have hz : z ≠ 0 := fun h => hy (congrArg _ h)
        rw [frameCoord_coe hz]
        simp only [if_true, inv_pow]
        rw [sub_eq_zero, eq_comm, mul_inv_eq_one₀ (pow_ne_zero _ hz), eq_comm]
  have hσt : ∀ y (z : ℂ), z ≠ 0 → φ y = z → σ false y = z ^ N * σ true y := fun y z hz hy => by
    simp only [σ, hy, frameCoord_coe hz, if_true, Bool.false_eq_true, if_false, inv_pow]
    rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
  have hσd : ∀ b y, φ y ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (σ b) y := fun b y hy => by
    have h := (mdifferentiableAt_frameCoord hφ hy).pow N
    cases b
    · exact h.sub mdifferentiableAt_const
    · exact mdifferentiableAt_const.sub (h.const_smul a)
  have hQφ : ∀ y ∈ hQ.toFinset, φ y ≠ ∞ := fun y hy h => by
    have h1 : ψ y = a := (hQ.mem_toFinset.1 hy)
    simp [ψ, h] at h1
  have hψσ : ∀ y, φ y ≠ ∞ → ψ y = ((σ false y + a : ℂ) : OnePoint ℂ) := fun y hy => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hy
    simp only [ψ, σ, ← hz, Bool.false_eq_true, if_false, sub_add_cancel]
    exact congrArg (fun v : ℂ => ((v ^ N : ℂ) : OnePoint ℂ)) (chartZero_coe z).symm
  have hF : ∀ y ∈ hQ.toFinset, AnalyticAt ℂ (σ false ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    fun y hy => analyticAt_comp_symm (chartMem y) (mem_chart_target ℂ y) (by
      rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
      exact (eventually_ne_framePole hφ.continuous (b := false) (hQφ y hy)).mono
        fun x hx => hσd false x hx)
  have hframe : ∀ y ∈ hQ.toFinset, frameAt φ y = false := fun y hy => by
    simp [frameAt, hQφ y hy]
  have hdisj : Disjoint (hQ.toFinset : Set Y) E := by
    rw [hQ.coe_toFinset]
    exact disjoint_left.2 fun y hy hyE => haE ⟨y, hyE, hy⟩
  obtain h0 | h0 := le_or_gt 0 l
  · refine ⟨σ, hQ.toFinset, ⟨fun b y hy hb => ⟨hσd b y hb, fun h => hy (hQ.mem_toFinset.2
      ((hσ0 b y hb).1 h))⟩, fun y z hz hy => ?_, fun y hy => ⟨fun z => (z - chartAt ℂ y y) *
        (σ false ∘ (chartAt ℂ y).symm) z, (analyticAt_id.sub analyticAt_const).mul (hF y hy),
          .of_forall fun z => by rw [hframe y hy]; rfl⟩⟩, hdisj⟩
    rw [hσt y z hz hy, ← zpow_natCast, hN, Int.natAbs_of_nonneg h0]
  · refine ⟨fun b y => (σ b y)⁻¹, hQ.toFinset, ⟨fun b y hy hb => ?_, fun y z hz hy => ?_,
      fun y hy => ?_⟩, hdisj⟩
    · have h1 : σ b y ≠ 0 := fun h => hy (hQ.mem_toFinset.2 ((hσ0 b y hb).1 h))
      exact ⟨(hσd b y hb).inv h1, inv_ne_zero h1⟩
    · rw [hσt y z hz hy, mul_inv, ← zpow_natCast, ← zpow_neg, hN, Int.ofNat_natAbs_of_nonpos h0.le,
        neg_neg]
    · rw [hframe y hy]
      set c := chartAt ℂ y y
      have hc : (chartAt ℂ y).symm c = y := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
      have hψy : ψ y = a := hQ.mem_toFinset.1 hy
      set F := σ false ∘ (chartAt ℂ y).symm
      have hF0 : F c = 0 := by
        simp only [F, Function.comp_apply, hc]
        exact (hσ0 false y (hQφ y hy)).2 hψy
      -- the zero is simple
      have hF1 : deriv F c ≠ 0 := by
        obtain ⟨U, hU, hinj⟩ := ha1 y hψy
        obtain ⟨V, hV, hVo, hcV⟩ := mem_nhds_iff.1 (inter_mem (inter_mem
          ((hF y hy).eventually_analyticAt) ((chartAt ℂ y).open_target.mem_nhds
            (mem_chart_target ℂ y))) (((chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
              ).preimage_mem_nhds (hc.symm ▸ inter_mem hU (eventually_ne_framePole hφ.continuous
                (b := false) (hQφ y hy)))))
        refine deriv_ne_zero_of_injOn hVo (fun z hz =>
          (hV hz).1.1.differentiableAt.differentiableWithinAt) (fun z hz w hw hzw => ?_) hcV
        refine (chartAt ℂ y).symm.injOn (hV hz).1.2 (hV hw).1.2
          (hinj (hV hz).2.1 (hV hw).2.1 ?_)
        rw [hψσ _ (hV hz).2.2, hψσ _ (hV hw).2.2]
        exact congrArg (fun v : ℂ => ((v + a : ℂ) : OnePoint ℂ)) hzw
      refine ⟨fun z => (dslope F c z)⁻¹, ?_, ?_⟩
      · obtain ⟨p, hp⟩ := hF y hy
        exact AnalyticAt.inv ⟨_, hp.has_fpower_series_dslope_fslope⟩ (by rwa [dslope_same])
      · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ c)
        have h1 : F z = (z - c) * dslope F c z := by
          rw [← smul_eq_mul, sub_smul_dslope, hF0, sub_zero]
        change (z - c) * (F z)⁻¹ = _
        rw [h1, mul_inv, mul_inv_cancel_left₀ (sub_ne_zero.2 hz)]

end GromovWitten.FixedMaps
