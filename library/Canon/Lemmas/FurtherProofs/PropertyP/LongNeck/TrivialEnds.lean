/-
Connections on a manifold with a long neck which tend to the trivial connection on the torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ClassFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedForm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAnalysis
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlicingUnion

/-!
# Trivial ends on long necks

A connection on a twisted space with a long neck has trivial ends if and only if the connections on
the halves have.

## Main results

* `FurtherProofs.PropertyP.HasTrivialEnds.comp`: trivial ends and identifications of ends.
* `FurtherProofs.PropertyP.TwistedHalf.hasTrivialEnds_iff`: both halves.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {A : Fin 4 → M → ℍ[ℝ]} {τ τ₁ τ₂ : M → ℝ}

private theorem memLp_union {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] {μ : Measure X}
    {F : X → V} {s t : Set X} (hs : MemLp F 2 (μ.restrict s)) (ht : MemLp F 2 (μ.restrict t)) :
    MemLp F 2 (μ.restrict (s ∪ t)) := by
  have h1 := aestronglyMeasurable_union_iff.2 ⟨hs.1, ht.1⟩
  exact (memLp_two_iff_integrable_sq_norm h1).2
    (IntegrableOn.union ((memLp_two_iff_integrable_sq_norm hs.1).1 hs)
      ((memLp_two_iff_integrable_sq_norm ht.1).1 ht))

namespace HasTrivialEnds

/-- **Trivial ends** of a manifold whose ends are identified with ends of another one. -/
theorem comp {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
    [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L]
    [MulAction G L] {e' : Fin 4 → (x : L) → TangentSpace I x} {j : OpenPartialHomeomorph L M}
    {t : L → ℝ} {a : Fin 4 → L → ℍ[ℝ]} (h : HasTrivialEnds e q τ A)
    (hj : IsFrameIdentification e' e j) (hτ : Continuous τ) (ht : Continuous t)
    (hjG : ∀ (g : G) x, 0 < t x → j (g • x) = g • j x)
    (hjt : ∀ R, ∃ r, ∀ x, r < t x → x ∈ j.source ∧ R < τ (j x))
    (ha : ∀ x, 0 < t x → ∀ l, A l (j x) = a l x) : HasTrivialEnds e' q t a := by
  obtain ⟨u, R, hu, h2, C, hC⟩ := h
  obtain ⟨r, hr⟩ := hjt R
  have hr' : ∀ x ∈ {x | max 0 r < t x}, x ∈ j.source ∧ R < τ (j x) := fun x hx =>
    hr x ((le_max_right _ _).trans_lt hx)
  have key : ∀ x ∈ {x | max 0 r < t x},
      toForm (PropertyP.gaugeTransform e' (fun x => u (j x)) a) x =
        toForm (PropertyP.gaugeTransform e u A) (j x) := fun x hx => by
    ext l : 1
    simp only [toForm_apply, PropertyP.gaugeTransform, ha x ((le_max_left _ _).trans_lt hx)]
    rw [← hj.frameDeriv_comp (hr' x hx).1 l ((hu _ (hr' x hx).2).1.mdifferentiableAt (by simp))]
    rfl
  refine ⟨fun x => u (j x), max 0 r, fun x hx => ?_, ?_, C, fun x hx => ?_⟩
  · obtain ⟨h5, h6, h7⟩ := hu _ (hr' x hx).2
    exact ⟨h5.comp x (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds (hr' x hx).1)), h6,
      fun g => (congrArg (u · * q g) (hjG g x ((le_max_left _ _).trans_lt hx))).trans (h7 g)⟩
  · have h3 : MeasurableSet {x | R < τ x} := (isOpen_lt continuous_const hτ).measurableSet
    have h4 := hj.aemeasurable (frameVolume e')
    have h5 : (frameVolume e').restrict {x | max 0 r < t x} ≤
        ((frameVolume e').restrict j.source).restrict (j ⁻¹' {x | R < τ x}) := by
      rw [Measure.restrict_restrict' j.open_source.measurableSet]
      exact Measure.restrict_mono (show {x | max 0 r < t x} ⊆ j ⁻¹' {x | R < τ x} ∩ j.source from
        fun x hx => ⟨(hr' x hx).2, (hr' x hx).1⟩) le_rfl
    have h6 : MemLp (toForm (PropertyP.gaugeTransform e u A)) 2
        ((((frameVolume e').restrict j.source).restrict (j ⁻¹' {x | R < τ x})).map j) := by
      rw [← Measure.restrict_map_of_aemeasurable h4 h3, hj.map_restrict,
        Measure.restrict_restrict h3]
      exact h2.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    exact (memLp_congr_ae (ae_restrict_of_forall_mem
      (isOpen_lt continuous_const ht).measurableSet key)).2
        ((h6.comp_of_map h4.restrict).mono_measure h5)
  · rw [key x hx]
    exact hC _ (hr' x hx).2

/-- Trivial ends, some where `τ₁` is large, the others where `τ₂` is large. -/
theorem of_or (h₁ : HasTrivialEnds e q τ₁ A) (h₂ : HasTrivialEnds e q τ₂ A) (hτ₁ : Continuous τ₁)
    (hτ₂ : Continuous τ₂) (hG : ∀ (g : G) x, τ₁ (g • x) = τ₁ x)
    (hG' : ∀ (g : G) x, τ₂ (g • x) = τ₂ x) (hd : ∀ x, 0 < τ₂ x → τ₁ x ≤ 0)
    (hτ : ∀ r, ∃ r', ∀ x, r' < τ x → r < τ₁ x ∨ r < τ₂ x) : HasTrivialEnds e q τ A := by
  classical
  obtain ⟨u₁, R₁, hu₁, h₁, C₁, hC₁⟩ := h₁
  obtain ⟨u₂, R₂, hu₂, h₂, C₂, hC₂⟩ := h₂
  set r₀ := max 0 (max R₁ R₂)
  obtain ⟨r, hr⟩ := hτ r₀
  set u : M → ℍ[ℝ] := fun x => if 0 < τ₁ x then u₁ x else u₂ x
  have h3 : ∀ x, r₀ < τ₁ x → u =ᶠ[𝓝 x] u₁ := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hτ₁).mem_nhds
      (show 0 < τ₁ x from (le_max_left _ _).trans_lt hx)] with y hy using if_pos hy
  have h4 : ∀ x, r₀ < τ₂ x → u =ᶠ[𝓝 x] u₂ := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hτ₂).mem_nhds
      (show 0 < τ₂ x from (le_max_left _ _).trans_lt hx)] with y hy using if_neg (hd y hy).not_gt
  have h5 {v : M → ℍ[ℝ]} {x : M} (h : u =ᶠ[𝓝 x] v) :
      toForm (PropertyP.gaugeTransform e u A) x = toForm (PropertyP.gaugeTransform e v A) x := by
    ext l : 1
    have h6 : frameDeriv e l u x = frameDeriv e l v x := by
      unfold frameDeriv
      rw [h.mfderiv_eq]
      rfl
    simp only [toForm_apply, PropertyP.gaugeTransform, h6, h.eq_of_nhds]
  have hR₁ : R₁ ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂ : R₂ ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨u, r, fun x hx => ?_, ?_, max C₁ C₂, fun x hx => ?_⟩
  · rcases hr x hx with hx | hx
    · obtain ⟨h6, h7, h8⟩ := hu₁ x (hR₁.trans_lt hx)
      refine ⟨h6.congr_of_eventuallyEq (h3 x hx), by rwa [(h3 x hx).eq_of_nhds], fun g => ?_⟩
      rw [(h3 x hx).eq_of_nhds, (h3 (g • x) (by rwa [hG])).eq_of_nhds, h8]
    · obtain ⟨h6, h7, h8⟩ := hu₂ x (hR₂.trans_lt hx)
      refine ⟨h6.congr_of_eventuallyEq (h4 x hx), by rwa [(h4 x hx).eq_of_nhds], fun g => ?_⟩
      rw [(h4 x hx).eq_of_nhds, (h4 (g • x) (by rwa [hG'])).eq_of_nhds, h8]
  · have h6 : MemLp (toForm (PropertyP.gaugeTransform e u A)) 2
        ((frameVolume e).restrict {x | r₀ < τ₁ x}) :=
      (memLp_congr_ae (ae_restrict_of_forall_mem (isOpen_lt continuous_const hτ₁).measurableSet
        fun x hx => h5 (h3 x hx))).2
          (h₁.mono_measure (Measure.restrict_mono (fun x hx => hR₁.trans_lt hx) le_rfl))
    have h7 : MemLp (toForm (PropertyP.gaugeTransform e u A)) 2
        ((frameVolume e).restrict {x | r₀ < τ₂ x}) :=
      (memLp_congr_ae (ae_restrict_of_forall_mem (isOpen_lt continuous_const hτ₂).measurableSet
        fun x hx => h5 (h4 x hx))).2
          (h₂.mono_measure (Measure.restrict_mono (fun x hx => hR₂.trans_lt hx) le_rfl))
    exact (memLp_union h6 h7).mono_measure (Measure.restrict_mono hr le_rfl)
  · rcases hr x hx with hx | hx
    · rw [h5 (h3 x hx)]
      exact (hC₁ x (hR₁.trans_lt hx)).trans (le_max_left _ _)
    · rw [h5 (h4 x hx)]
      exact (hC₂ x (hR₂.trans_lt hx)).trans (le_max_right _ _)

end HasTrivialEnds

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Far out on a half is far out on the manifold. -/
theorem IsNeckHalf.exists_forall_lt {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
    [MulAction G L] {e' : Fin 4 → (x : L) → TangentSpace I x} {i : OpenPartialHomeomorph L M}
    {s t : L → ℝ} {σ : M → ℝ} {T : ℝ} (h : IsNeckHalf G e' e i s σ T) (hT : 0 < T)
    (ht : Continuous t) (hst : ∀ x, 0 < t x → s x = -1) (hσ : Continuous σ)
    (hτ : ∀ r, IsCompact {x | τ x ≤ r}) (r : ℝ) :
    ∃ r', ∀ x, r' < t x → x ∈ i.source ∧ r < τ (i x) := by
  have h1 : IsCompact ({x | τ x ≤ r} ∩ {x | σ x ≤ 0}) :=
    (hτ r).inter_right (isClosed_le hσ continuous_const)
  have h2 : {x | τ x ≤ r} ∩ {x | σ x ≤ 0} ⊆ i.target := fun x hx => by
    rw [h.target_eq]
    exact lt_of_le_of_lt hx.2 hT
  obtain ⟨r', hr'⟩ := h1.bddAbove_image (f := fun x => t (i.symm x))
    (ht.comp_continuousOn (i.continuousOn_symm.mono h2))
  refine ⟨max 0 r', fun x hx => ?_⟩
  have h3 := hst x ((le_max_left _ _).trans_lt hx)
  have h4 : x ∈ i.source := by
    rw [h.source_eq]
    show s x < 2 * T
    linarith
  refine ⟨h4, not_le.1 fun h5 => hx.not_ge (le_trans ?_ (le_max_right _ _))⟩
  have h6 : σ (i x) ≤ 0 := by
    rw [h.apply_eq x (by linarith)]
    linarith
  simpa only [i.left_inv h4] using hr' (mem_image_of_mem (fun x => t (i.symm x)) ⟨h5, h6⟩)

end General

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {T : ℝ} {D : Fin 4 → X → ℍ[ℝ]} {a : Fin 4 → L.toPiece → ℍ[ℝ]} {b : Fin 4 → R.toPiece → ℍ[ℝ]}

/-- Trivial ends of a half. -/
private theorem hasTrivialEnds_neckGlue {t : X → ℝ}
    (h : IsNeckHalf (Fin 2 → ℤˣ) L.toPiece.frame X.frame i L.neckTime σ T)
    (ha : ∀ x, 0 < L.time x → ∀ l, D l (i x) = a l x)
    (h0 : HasTrivialEnds L.toPiece.frame pairTwist L.time a) (ht : Continuous t)
    (htL : ∀ x, 0 < t x → σ x < T ∧ t x = L.time (i.symm x)) :
    HasTrivialEnds X.frame pairTwist t D := by
  have h1 : ∀ x, 0 < t x → x ∈ i.target := fun x hx => by
    rw [h.target_eq]
    exact (htL x hx).1
  refine h0.comp h.identification.symm L.contMDiff_time.continuous ht
    (fun g x hx => h.symm_smul L.isNeckTimeFunction g (htL x hx).1) (fun r => ⟨max 0 r, fun x hx =>
      ⟨h1 x ((le_max_left _ _).trans_lt hx), ?_⟩⟩) fun x hx l => ?_
  · rw [← (htL x ((le_max_left _ _).trans_lt hx)).2]
    exact (le_max_right _ _).trans_lt hx
  · rw [← ha _ ((htL x hx).2 ▸ hx), i.right_inv (h1 x hx)]

/-- **Trivial ends of a union**: a connection has trivial ends if and only if both parts have. -/
theorem hasTrivialEnds_iff (h : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k
      L.neckTime R.neckTime σ T) (hT : 1 ≤ T) (ha : ∀ x, 0 < L.time x → ∀ l, D l (i x) = a l x)
    (hb : ∀ x, 0 < R.time x → ∀ l, D l (k x) = b l x) :
    HasTrivialEnds X.frame pairTwist X.time D ↔
      HasTrivialEnds L.toPiece.frame pairTwist L.time a ∧
        HasTrivialEnds R.toPiece.frame pairTwist R.time b := by
  have hσ := h.time.contMDiff.continuous
  have hXc := X.isEndSystem.contMDiff.continuous
  have hT0 : 0 < T := one_pos.trans_le hT
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact h0.comp h.left.identification hXc L.contMDiff_time.continuous
      (fun g x hx => h.left.map_smul g x (by rw [L.neckTime_eq_of_time x hx]; linarith))
      (h.left.exists_forall_lt hT0 L.contMDiff_time.continuous L.neckTime_eq_of_time hσ
        X.isEndSystem.isCompact_le) ha
  · exact h0.comp h.right.identification hXc R.contMDiff_time.continuous
      (fun g x hx => h.right.map_smul g x (by rw [R.neckTime_eq_of_time x hx]; linarith))
      (h.right.exists_forall_lt hT0 R.contMDiff_time.continuous R.neckTime_eq_of_time hσ.neg
        X.isEndSystem.isCompact_le) hb
  set τ₁ : X → ℝ := neckGlue i k σ L.time fun _ => -1
  set τ₂ : X → ℝ := neckGlue i k σ (fun _ => -1) R.time
  have h3 : ∀ x, 0 < τ₁ x → σ x ≤ 0 ∧ τ₁ x = L.time (i.symm x) := fun x hx => by
    have h4 : σ x ≤ 0 := by
      by_contra h4
      simp only [τ₁, neckGlue, if_neg h4] at hx
      linarith
    exact ⟨h4, if_pos h4⟩
  have h4 : ∀ x, 0 < τ₂ x → 0 < σ x ∧ τ₂ x = R.time (k.symm x) := fun x hx => by
    have h4 : ¬σ x ≤ 0 := fun h4 => by
      simp only [τ₂, neckGlue, if_pos h4] at hx
      linarith
    exact ⟨not_le.1 h4, if_neg h4⟩
  have hL : AgreeOnNeck i k σ L.time fun _ => -1 := fun z hz => by
    obtain ⟨h5, -⟩ := h.times_eq (hz.trans_le hT)
    exact L.time_eq_of_neckTime _ (by linarith [neg_lt_of_abs_lt hz])
  have hR : AgreeOnNeck i k σ (fun _ => -1) R.time := fun z hz => by
    obtain ⟨-, h5⟩ := h.times_eq (hz.trans_le hT)
    exact (R.time_eq_of_neckTime _ (by linarith [lt_of_abs_lt hz])).symm
  have c₁ := (h.contMDiff_neckGlue hT hL L.contMDiff_time contMDiff_const).continuous
  have c₂ := (h.contMDiff_neckGlue hT hR contMDiff_const R.contMDiff_time).continuous
  refine .of_or (hasTrivialEnds_neckGlue h.left ha h1 c₁ fun x hx =>
    ⟨(h3 x hx).1.trans_lt hT0, (h3 x hx).2⟩) (hasTrivialEnds_neckGlue h.right hb h2 c₂ fun x hx =>
      ⟨by linarith [(h4 x hx).1], (h4 x hx).2⟩) c₁ c₂ (fun g x => ?_) (fun g x => ?_)
      (fun x hx => ?_) fun r => ?_
  · simp only [neckGlue, h.time.smul]
    split_ifs with h5
    · rw [h.left.symm_smul h.time_left g (h5.trans_lt hT0), L.time_smul]
    · rfl
  · simp only [neckGlue, h.time.smul]
    split_ifs with h5
    · rfl
    · rw [h.right.symm_smul h.time_right g (by linarith), R.time_smul]
  · exact not_lt.1 fun h5 => (h3 x h5).1.not_gt (h4 x hx).1
  · obtain ⟨u₁, h5⟩ := h.left.exists_le L.continuous_neckTime hT0 hXc L.isCompact_le (max 0 r)
    obtain ⟨u₂, h6⟩ := h.right.exists_le R.continuous_neckTime hT0 hXc R.isCompact_le (max 0 r)
    refine ⟨max u₁ u₂, fun z hz => (h.exists_apply_eq hT0 z).imp ?_ ?_⟩
    · rintro ⟨w, hw, hwT, rfl⟩
      have h7 : max 0 r < L.time w :=
        not_le.1 fun h7 => hz.not_ge ((h5 w h7 hwT).trans (le_max_left _ _))
      have h8 := L.neckTime_eq_of_time w ((le_max_left _ _).trans_lt h7)
      have h9 : σ (i w) ≤ 0 := by
        rw [h.left.apply_eq w (by linarith)]
        linarith
      simp only [neckGlue, if_pos h9, i.left_inv hw]
      exact (le_max_right _ _).trans_lt h7
    · rintro ⟨w, hw, hwT, rfl⟩
      have h7 : max 0 r < R.time w :=
        not_le.1 fun h7 => hz.not_ge ((h6 w h7 hwT).trans (le_max_right _ _))
      have h8 := R.neckTime_eq_of_time w ((le_max_left _ _).trans_lt h7)
      have h9 : ¬σ (k w) ≤ 0 := by
        have h10 := h.right.apply_eq w (by linarith)
        linarith
      simp only [neckGlue, if_neg h9, k.left_inv hw]
      exact (le_max_right _ _).trans_lt h7

end TwistedHalf

end FurtherProofs.PropertyP
