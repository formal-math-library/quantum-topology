/-
Ends of discs for targets that are pulled back near the end.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ExponentialEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LiftedEnds

/-!
# Ends of discs for pulled back targets

Near infinity or a real point a disc may be a curve for a cylindrical target pulled back by a
diffeomorphism of space.  Then its image under the cotangent lift is a curve for the cylindrical
target there, and so the disc converges exponentially to a cylinder if it does so in values, and its
actions converge.

## Main definitions

* `KnotContact.Compactness.IsEnd`: infinity or a real point.

## Main results

* `KnotContact.Compactness.IsEnd.tendsto_halfAction`: actions at an end.
* `KnotContact.Compactness.IsEnd.isAsymptoticToCylinder_lift`: exponential convergence.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace KnotContact.Compactness

/-- The end `σ` of the strip in the coordinate `log (z - a)` is infinity or the real point `a`; its
neighbourhoods are `l`, and the radii of the half circles about `a` that tend to it are `l'`. -/
inductive IsEnd : ℝ → ℝ → Filter ℂ → Filter ℝ → Prop
  | infinity : IsEnd 0 1 (cobounded ℂ) atTop
  | point (a : ℝ) : IsEnd a (-1) (𝓝[≠] (a : ℂ)) (𝓝[>] 0)

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R a σ s : ℝ} {T : Target}
  {l : Filter ℂ} {l' : Filter ℝ} {u : ℂ → Phase} {D : Set ℂ}

theorem nhdsNE_inf_upperHalf (a : ℝ) :
    𝓝[≠] (a : ℂ) ⊓ 𝓟 upperHalf = 𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ) := by
  rw [nhdsWithin, inf_assoc, inf_principal, nhdsWithin, inter_comm, sdiff_eq]

namespace IsEnd

theorem sign (h : IsEnd a σ l l') : σ = 1 ∨ σ = -1 := by
  cases h
  exacts [Or.inl rfl, Or.inr rfl]

theorem tendsto_log (h : IsEnd a σ l l') :
    Tendsto (fun z => Complex.log (z - a)) (l ⊓ 𝓟 upperHalf) (stripEnd σ) := by
  cases h
  · simpa using tendsto_log_infinity
  · rw [nhdsNE_inf_upperHalf]
    exact tendsto_log_sub a

theorem tendsto_exp (h : IsEnd a σ l l') :
    Tendsto (fun w => (a + Complex.exp w : ℂ)) (stripEnd σ) (l ⊓ 𝓟 upperHalf) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · cases h
    · simpa using tendsto_exp_infinity
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun w => ?_⟩
      · simpa using tendsto_exp_zero.const_add (a : ℂ)
      · simp
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
      using exp_mem_upperHalf hw a

theorem eventually_ne (h : IsEnd a σ l l') : ∀ᶠ z in l, z ≠ (a : ℂ) := by
  cases h
  · exact eventually_ne_cobounded _
  · exact eventually_mem_nhdsWithin

theorem eventually_pos (h : IsEnd a σ l l') : ∀ᶠ r in l', 0 < r := by
  cases h
  exacts [eventually_gt_atTop 0, self_mem_nhdsWithin]

theorem tendsto_mul_log (h : IsEnd a σ l l') : Tendsto (fun r => σ * Real.log r) l' atTop := by
  cases h
  · simpa using Real.tendsto_log_atTop
  · simpa using Real.tendsto_log_nhdsGT_zero

/-- The neighbourhoods of an end contain open ones. -/
theorem exists_isOpen (h : IsEnd a σ l l') {E : Set ℂ} (hE : E ∈ l) :
    ∃ D ∈ l, IsOpen D ∧ D ⊆ E := by
  cases h
  · obtain ⟨r, -, hr⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 hE
    exact ⟨_, (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem trivial,
      isClosed_closedBall.isOpen_compl, hr⟩
  · obtain ⟨U, hU, haU, h⟩ := mem_nhdsWithin.1 hE
    exact ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU)) self_mem_nhdsWithin,
      hU.inter isOpen_compl_singleton, h⟩

/-- What holds near an end holds on the half circles that tend to it. -/
theorem eventually_halfCircle (h : IsEnd a σ l l') {P : ℂ → Prop}
    (hP : ∀ᶠ z in l ⊓ 𝓟 upperHalf, P z) :
    ∀ᶠ r : ℝ in l', ∀ t ∈ Icc 0 Real.pi, P (a + r * Complex.exp (t * Complex.I)) := by
  have hq : Tendsto (fun p : ℝ × ℝ => (Real.log p.1 + p.2 * Complex.I : ℂ))
      (l' ×ˢ 𝓟 (Icc 0 Real.pi)) (stripEnd σ) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · exact (h.tendsto_mul_log.comp tendsto_fst).congr fun p => by simp
    · filter_upwards [tendsto_snd.eventually (mem_principal_self _)] with p hp
      simpa [endStrip] using hp
  filter_upwards [h.eventually_pos, eventually_prod_principal_iff.1
    ((h.tendsto_exp.comp hq).eventually hP)] with r hr hr' t ht
  have h1 := hr' t ht
  rwa [Function.comp_apply, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr] at h1

/-- A map that is smooth near an end is smooth in the coordinate of the strip. -/
theorem exists_contDiffOn (h : IsEnd a σ l l') (hD : D ∈ l)
    (hu : ContDiffOn ℝ ∞ u (D ∩ upperHalf)) :
    ∃ R : ℝ, ContDiffOn ℝ ∞ (fun w => u (a + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re} := by
  have h1 := h.tendsto_exp.eventually (mem_inf_of_left hD)
  rw [stripEnd, eventually_inf_principal, eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  exact ⟨R, hu.comp (contDiff_const.add (Complex.contDiff_exp (𝕜 := ℝ))).contDiffOn
    fun w hw => ⟨hR _ hw.2 w rfl hw.1, exp_mem_upperHalf hw.1 a⟩⟩

/-- Convergence in values to a cylinder over a nondegenerate chord is exponential. -/
theorem isAsymptoticToCylinder (h : IsEnd a σ l l') (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    {i : Chord L × Bool} (hi : i.1.IsNondegenerate) (hT : T ∈ cylindricalTargets J) (hs : 0 < s)
    (hD : D ∈ l) (hu : IsBoundedCurve T L R upperHalf D u)
    (hui : Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a))))
      (l ⊓ 𝓟 upperHalf) (𝓝 0)) : IsAsymptoticToCylinder u a σ (stripCylinder i) := by
  cases h
  · obtain ⟨r, -, hr⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 hD
    exact isAsymptoticToCylinder_of_tendsto_infinity hJ hL hi hT hs
      (hu.mono isClosed_closedBall.isOpen_compl hr) (by simpa using hui)
  · obtain ⟨r, hr, h⟩ := mem_nhdsWithin_iff.1 hD
    exact isAsymptoticToCylinder_of_tendsto hJ hL hi hT hr hs
      (hu.mono (isOpen_ball.sdiff isClosed_singleton) h) (nhdsNE_inf_upperHalf a ▸ hui)

theorem isCountablyGenerated (h : IsEnd a σ l l') : l'.IsCountablyGenerated := by
  cases h <;> infer_instance

end IsEnd

theorem norm_start_flow (i : Chord L × Bool) :
    ‖(bif i.2 then reebFlow i.1.length i.1.start else i.1.start).2‖ = 1 := by
  obtain ⟨i, b⟩ := i
  cases b <;> exact i.norm_start

namespace IsEnd

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {i : Chord L × Bool} {κ : ℝ}

/-- Exponential convergence is convergence in values. -/
theorem exists_tendsto_relDist (h : IsEnd a σ l l')
    (hu : IsAsymptoticToCylinder u a σ (cotangentLift φ.symm ∘ stripCylinder i)) :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (u z) (scaleFibre s
      (cotangentLift φ.symm ((chordCylinders L).map i (z - a))))) (l ⊓ 𝓟 upperHalf) (𝓝 0) := by
  obtain ⟨s, hs, h1⟩ := Compactness.exists_tendsto_relDist hu
  refine ⟨s, hs, (h1.comp h.tendsto_log).congr' ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _), mem_inf_of_left h.eventually_ne]
    with z hz hza
  have h0 : z - a ≠ 0 := sub_ne_zero.2 hza
  have h1 : halfLog (z - a) = Complex.log (z - a) :=
    halfLog_eq_log (by simpa [upperHalf] using hz) h0
  rw [Function.comp_apply, Complex.exp_log h0, add_sub_cancel, ← h1]
  rfl

/-- The covectors at an end grow or shrink as those of the cylinder. -/
theorem tendsto_norm_snd (h : IsEnd a σ l l') (hs : 0 < s)
    (hu : Tendsto (fun z => relDist (u z) (scaleFibre s
      (cotangentLift φ.symm ((chordCylinders L).map i (z - a))))) (l ⊓ 𝓟 upperHalf) (𝓝 0)) :
    (0 < σ * (chordCylinders L).action i →
      Tendsto (fun z => ‖(u z).2‖) (l ⊓ 𝓟 upperHalf) atTop) ∧
    (σ * (chordCylinders L).action i < 0 →
      Tendsto (fun z => ‖(u z).2‖) (l ⊓ 𝓟 upperHalf) (𝓝 0)) := by
  set A := (chordCylinders L).action i with hA
  set x := bif i.2 then reebFlow i.1.length i.1.start else i.1.start with hx
  set E : ℂ → ℝ := fun z => Real.exp (σ * A / Real.pi * (σ * (Complex.log (z - a)).re)) with hE
  set g : ℝ → ℝ := fun t => ‖(cotangentLift φ.symm (chordLine x A t)).2‖ with hg
  have hσ : σ * σ = 1 := by rcases h.sign with h | h <;> simp [h]
  have hgc : ContinuousOn g (Icc 0 Real.pi) := by
    refine ((contDiff_cotangentLift φ.symm).continuous.comp ?_).snd.norm.continuousOn
    unfold chordLine
    fun_prop
  have hg0 : ∀ t, 0 < g t := fun t => norm_pos_iff.2 (cotangentLift_snd_ne_zero φ.symm
    (norm_ne_zero_iff.1 (norm_start_flow i ▸ one_ne_zero)))
  obtain ⟨t₀, -, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, Real.pi_pos.le⟩ hgc
  obtain ⟨t₁, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, Real.pi_pos.le⟩ hgc
  have key : ∀ᶠ z in l ⊓ 𝓟 upperHalf, s * g t₀ / 2 * E z ≤ ‖(u z).2‖ ∧
      ‖(u z).2‖ ≤ 2 * s * g t₁ * E z := by
    filter_upwards [mem_inf_of_right (mem_principal_self _), mem_inf_of_left h.eventually_ne,
      h.tendsto_log.eventually (mem_inf_of_right (mem_principal_self _)),
      hu.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with z hz hza hw h1
    set w := Complex.log (z - a) with hwdef
    set y := scaleFibre s (cotangentLift φ.symm ((chordCylinders L).map i (z - a))) with hy
    have h2 : (chordCylinders L).map i (z - a) =
        scaleFibre (Real.exp (A / Real.pi * w.re)) (chordLine x A w.im) :=
      (congrArg (stripCylinder i) (halfLog_eq_log (by simpa [upperHalf] using hz)
        (sub_ne_zero.2 hza))).trans (congrFun (stripCylinder_eq i) w)
    have h3 : ‖y.2‖ = s * (E z * g w.im) := by
      rw [hy, h2, cotangentLift_scaleFibre]
      simp only [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg
        (Real.exp_pos _).le, hE, hg]
      rw [show σ * A / Real.pi * (σ * w.re) = A / Real.pi * w.re by
        linear_combination (A / Real.pi * w.re) * hσ]
    have h4 : 0 < ‖y.2‖ := h3 ▸ mul_pos hs (mul_pos (Real.exp_pos _) (hg0 _))
    have h5 := norm_snd_sub_le (norm_pos_iff.1 h4) (u z)
    have h6 := norm_snd_le (norm_pos_iff.1 h4) (u z)
    have h7 := norm_sub_norm_le y.2 (u z).2
    have h8 := mul_le_mul_of_nonneg_left (hm hw : g t₀ ≤ g w.im)
      (mul_pos hs (Real.exp_pos _ : 0 < E z)).le
    have h9 := mul_le_mul_of_nonneg_left (hM hw : g w.im ≤ g t₁)
      (mul_pos hs (Real.exp_pos _ : 0 < E z)).le
    rw [norm_sub_rev] at h7
    constructor <;> nlinarith
  have ht : Tendsto (fun z => σ * (Complex.log (z - a)).re) (l ⊓ 𝓟 upperHalf) atTop :=
    (tendsto_comap.mono_left inf_le_left : Tendsto (fun w : ℂ => σ * w.re) (stripEnd σ) atTop).comp
      h.tendsto_log
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · exact tendsto_atTop_mono' _ (key.mono fun z h => h.1) ((Real.tendsto_exp_atTop.comp
      (ht.const_mul_atTop (div_pos h0 Real.pi_pos))).const_mul_atTop (by positivity [hg0 t₀]))
  · refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (key.mono fun z h => h.2) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (ht.const_mul_atTop_of_neg (div_neg_of_neg_of_pos h0 Real.pi_pos))).const_mul (2 * s * g t₁)

/-- **Actions at an end** where the weight is that of a pulled back target. -/
theorem tendsto_halfAction (h : IsEnd a σ l l') (hD : D ∈ l) (hDo : IsOpen D)
    (hu : ContDiffOn ℝ ∞ u (D ∩ upperHalf)) (h0 : MapsTo u (D ∩ upperHalf) punctured)
    (hT : ∀ᶠ z in l ⊓ 𝓟 upperHalf, T.weight (u z) = κ * ‖(cotangentLift φ (u z)).2‖⁻¹)
    (hi : IsAsymptoticToCylinder u a σ (cotangentLift φ.symm ∘ stripCylinder i)) :
    Tendsto (T.halfAction u a) l' (𝓝 (κ * (chordCylinders L).action i)) := by
  have hl' := h.isCountablyGenerated
  have hx := norm_start_flow i
  obtain ⟨R, hR⟩ := h.exists_contDiffOn hD hu
  rw [stripCylinder_eq] at hi
  set T₁ : Target := ⟨0, fun x => ‖x.2‖⁻¹⟩
  have h1 := tendsto_halfAction_end (T := T₁) (J := 0) ⟨eqOn_refl _ _, eqOn_refl _ _⟩
    ((contDiff_cotangentLift φ).comp_contDiffOn hu) hDo
    (fun z hz => cotangentLift_snd_ne_zero φ (h0 hz)) hx
    (h.tendsto_exp.eventually (mem_inf_of_left hD))
    ((isAsymptoticToCylinder_lift_iff φ h.sign (norm_ne_zero_iff.1 (hx ▸ one_ne_zero)) hR).1 hi)
    h.eventually_pos h.tendsto_mul_log
  refine (h1.const_mul κ).congr' ?_
  filter_upwards [h.eventually_halfCircle hT,
    h.eventually_halfCircle (mem_inf_of_left hD : ∀ᶠ z in l ⊓ 𝓟 upperHalf, z ∈ D),
    h.eventually_halfCircle (mem_inf_of_right (mem_principal_self upperHalf) :
      ∀ᶠ z in l ⊓ 𝓟 upperHalf, z ∈ upperHalf)] with r hr hrD hrU
  have hd (t : ℝ) (ht : t ∈ Icc 0 Real.pi) : DifferentiableWithinAt ℝ u upperHalf
      (a + r * Complex.exp (t * Complex.I)) :=
    ((hu _ ⟨hrD t ht, hrU t ht⟩).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
      (hDo.mem_nhds (hrD t ht))) self_mem_nhdsWithin)).differentiableWithinAt (by simp)
  rw [← Target.halfAction_pullBack φ hd hrU]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  simp only [Target.form, hr t ht]
  rfl

/-- **Ends of curves** for a structure that is pulled back near the end: convergence in values to a
cylinder over a nondegenerate chord is exponential. -/
theorem isAsymptoticToCylinder_lift (h : IsEnd a σ l l') (hJ : IsCylindrical J)
    (hL : IsLagrangianCone L) (hi : i.1.IsNondegenerate) (hs : 0 < s) (hD : D ∈ l)
    (hu : IsBoundedCurve T (cotangentLift φ ⁻¹' L) R upperHalf D u)
    (hT : ∀ᶠ z in l ⊓ 𝓟 upperHalf, T.acs (u z) = pullBack (cotangentLift φ) J (u z))
    (hui : Tendsto (fun z => relDist (u z) (scaleFibre s
      (cotangentLift φ.symm ((chordCylinders L).map i (z - a))))) (l ⊓ 𝓟 upperHalf) (𝓝 0)) :
    IsAsymptoticToCylinder u a σ (cotangentLift φ.symm ∘ stripCylinder i) := by
  obtain ⟨D', hD', hDo, hsub⟩ := h.exists_isOpen (inter_mem hD (mem_inf_principal.1 hT))
  obtain ⟨R', hR'⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    (contDiff_diffeomorph φ).continuous.continuousOn
  have hu' := hu.mono hDo fun z hz => (hsub hz).1
  have h1 : IsCurve (pullBack (cotangentLift φ) J) (cotangentLift φ ⁻¹' L) upperHalf D' u :=
    { hu'.toIsCurve with holomorphic := fun z hz => (hsub hz.1).2 hz.2 ▸ hu'.holomorphic z hz }
  set T₁ : Target := ⟨J, fun x => ‖x.2‖⁻¹⟩
  have h2 : IsBoundedCurve T₁ L R' upperHalf D' (cotangentLift φ ∘ u) :=
    ⟨(isCurve_pullBack_iff φ uniqueDiffOn_upperHalf).1 h1, fun z hz =>
      hR' _ (mem_closedBall_zero_iff.2 (hu'.norm_le z hz))⟩
  obtain ⟨S, hS⟩ := h.exists_contDiffOn hD' h1.contDiffOn
  rw [stripCylinder_eq, isAsymptoticToCylinder_lift_iff φ h.sign
    (norm_ne_zero_iff.1 (norm_start_flow i ▸ one_ne_zero)) hS, ← stripCylinder_eq]
  refine h.isAsymptoticToCylinder hJ hL hi (T := T₁) ⟨eqOn_refl _ _, eqOn_refl _ _⟩ hs hD' h2 ?_
  obtain ⟨C, hC, h3⟩ := exists_relDist_cotangentLift_le φ (R + 1)
  refine squeeze_zero' (.of_forall fun _ => relDist_nonneg _ _) ?_ (by simpa using hui.const_mul C)
  filter_upwards [mem_inf_of_left hD', mem_inf_of_right (mem_principal_self _),
    hui.eventually_le_const one_pos] with z hz hz' h4
  set y := scaleFibre s (cotangentLift φ.symm ((chordCylinders L).map i (z - a))) with hy
  have h5 := hu'.norm_le z ⟨hz, hz'⟩
  have h6 : ‖(u z).1 - y.1‖ ≤ 1 := (le_add_of_nonneg_right (by positivity)).trans h4
  have h7 := h3 (u z) y (h5.trans (by linarith))
    (by linarith [norm_sub_norm_le y.1 (u z).1, norm_sub_rev y.1 (u z).1])
  rwa [hy, cotangentLift_scaleFibre, cotangentLift_apply_symm] at h7

end IsEnd

end KnotContact.Compactness
