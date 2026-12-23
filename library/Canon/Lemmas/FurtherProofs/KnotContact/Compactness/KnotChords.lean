/-
The chords of the cone over the conormal of a knot, with or without a fibre.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily

/-!
# Chords of the cones of a knot and of a point

The chords of these cones are those of the link, so they are finitely many if they are
nondegenerate.  Then the lines through the points near the two ends of a chord differ as the
parameters of these points do: the equations for the parameters and the unit covectors have an
injective derivative.

## Main results

* `KnotContact.Compactness.finite_chord`, `KnotContact.Compactness.finite_chord_union`
* `KnotContact.Compactness.Chord.isNondegenerate`,
  `KnotContact.Compactness.Chord.isNondegenerate_union`,
  `KnotContact.Compactness.Chord.isNondegenerate_of_linkChord`
-/

open Set Filter Topology Asymptotics
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact.Compactness

/-- The line through a point of a curve along a unit covector, and equations for the parameter and
the covector. -/
def frontMap (γ : ℝ → Space) (a s : ℝ) (y : ℝ × Space) : Phase × ℝ × ℝ :=
  ((γ y.1 - ⟪γ y.1, y.2⟫ • y.2, y.2), ⟪y.2, deriv γ y.1⟫ + a * (y.1 - s), ⟪y.2, y.2⟫)

theorem hasFDerivAt_frontMap {γ : ℝ → Space} (hγ : ContDiff ℝ 2 γ) (a s : ℝ) (e : Space) :
    ∃ D : ℝ × Space →L[ℝ] Phase × ℝ × ℝ, HasFDerivAt (frontMap γ a s) D (s, e) ∧ ∀ δ, D δ =
      ((δ.1 • deriv γ s - (⟪γ s, δ.2⟫ + δ.1 * ⟪deriv γ s, e⟫) • e - ⟪γ s, e⟫ • δ.2, δ.2),
        ⟪δ.2, deriv γ s⟫ + δ.1 * (⟪e, deriv (deriv γ) s⟫ + a), 2 * ⟪e, δ.2⟫) := by
  have h1 : HasFDerivAt γ _ s := (hγ.differentiable two_ne_zero s).hasDerivAt.hasFDerivAt
  have h2 : HasFDerivAt (deriv γ) _ s := (hγ.differentiable_deriv_two s).hasDerivAt.hasFDerivAt
  have hf : HasFDerivAt (Prod.fst : ℝ × Space → ℝ) (ContinuousLinearMap.fst ℝ ℝ Space) (s, e) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℝ × Space → Space) (ContinuousLinearMap.snd ℝ ℝ Space) (s, e) :=
    hasFDerivAt_snd
  have h3 := h1.comp (s, e) hf
  have h4 := h2.comp (s, e) hf
  refine ⟨_, ((h3.sub ((h3.inner ℝ hs).smul hs)).prodMk hs).prodMk
    (((hs.inner ℝ h4).add ((hf.sub_const s).const_mul a)).prodMk (hs.inner ℝ hs)), fun δ => ?_⟩
  simp [real_inner_comm e, inner_smul_right]
  exact ⟨by abel, by ring, by ring⟩

variable {γ₁ γ₂ : ℝ → Space} {s t ℓ a b : ℝ} {e : Space}

/-- **Lines near a chord.** If the equations for the parameters and the unit covectors at the ends
of a segment are nondegenerate, the distance of two lines bounds that from the line of the
segment. -/
theorem isBigO_frontMap (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂) (he : ‖e‖ = 1) (hℓ : ℓ ≠ 0)
    (hst : γ₂ t = γ₁ s + ℓ • e) (hs : ⟪e, deriv γ₁ s⟫ = 0) (ht : ⟪e, deriv γ₂ t⟫ = 0)
    (hdet : (⟪deriv γ₁ s, deriv γ₁ s⟫ - ℓ * (⟪e, deriv (deriv γ₁) s⟫ + a)) *
      (⟪deriv γ₂ t, deriv γ₂ t⟫ + ℓ * (⟪e, deriv (deriv γ₂) t⟫ + b)) ≠
        ⟪deriv γ₁ s, deriv γ₂ t⟫ ^ 2) :
    (fun y : (ℝ × Space) × ℝ × Space => (frontMap γ₁ a s y.1).1 - (frontMap γ₁ a s (s, e)).1)
      =O[𝓝 ((s, e), t, e) ⊓
          𝓟 {y | (frontMap γ₁ a s y.1).2 = (0, 1) ∧ (frontMap γ₂ b t y.2).2 = (0, 1)}]
        fun y => (frontMap γ₁ a s y.1).1 - (frontMap γ₂ b t y.2).1 := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_frontMap hγ₁ a s e
  obtain ⟨D', hD', hDv'⟩ := hasFDerivAt_frontMap hγ₂ b t e
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h1 := HasFDerivAt.comp (f := Prod.fst) ((s, e), t, e) hD hasFDerivAt_fst
  have h2 := HasFDerivAt.comp (f := Prod.snd) ((s, e), t, e) hD' hasFDerivAt_snd
  have hF := (h1.fst.sub h2.fst).prodMk (h1.snd.prodMk h2.snd)
  have hO := (hF.isTheta_sub (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun δ hδ => ?_)).isInducing).isBigO_symm
  · refine ((h1.fst.isBigO_sub.trans hO).mono inf_le_left).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with y hy
    have h0 : frontMap γ₁ a s (s, e) = frontMap γ₂ b t (t, e) := by
      simp only [frontMap, sub_self, mul_zero, hs, ht, hst, inner_add_left, real_inner_smul_left,
        hee]
      congr 2
      module
    have h3 : (frontMap γ₂ b t (t, e)).2 = (0, 1) := by simp [frontMap, ht, he]
    simp only [Function.comp_apply, Pi.sub_apply, hy.1, hy.2, h0, h3, sub_self, sub_zero,
      Prod.mk_sub_mk, Prod.norm_mk, norm_zero, one_mul]
    exact max_le le_rfl (norm_nonneg _)
  · obtain ⟨h3, h4, h5⟩ : (D δ.1).1 - (D' δ.2).1 = 0 ∧ (D δ.1).2 = 0 ∧ (D' δ.2).2 = 0 := by
      simpa using hδ
    obtain ⟨⟨x, f⟩, y, g⟩ := δ
    simp only [hDv, hDv', Prod.mk_eq_zero, sub_eq_zero, Prod.mk.injEq, real_inner_comm e, hs, ht,
      mul_zero, add_zero, mul_eq_zero, two_ne_zero, false_or] at h3 h4 h5
    obtain ⟨h3, rfl⟩ := h3
    rw [hst] at h3
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h4.2,
      hee] at h3
    have h6 : ℓ • f = y • deriv γ₂ t - x • deriv γ₁ s := by linear_combination (norm := module) h3
    have h7 := congrArg (⟪·, deriv γ₁ s⟫) h6
    have h8 := congrArg (⟪·, deriv γ₂ t⟫) h6
    simp only [inner_sub_left, real_inner_smul_left,
      real_inner_comm (deriv γ₁ s) (deriv γ₂ t)] at h7 h8
    have h9 := sub_ne_zero.2 hdet
    have hx : x = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right h9
      linear_combination (⟪deriv γ₂ t, deriv γ₂ t⟫ + ℓ * (⟪e, deriv (deriv γ₂) t⟫ + b)) *
        (h7 - ℓ * h4.1) + ⟪deriv γ₁ s, deriv γ₂ t⟫ * (ℓ * h5.1 - h8)
    have hy : y = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right h9
      linear_combination (⟪deriv γ₁ s, deriv γ₁ s⟫ - ℓ * (⟪e, deriv (deriv γ₁) s⟫ + a)) *
        (ℓ * h5.1 - h8) + ⟪deriv γ₁ s, deriv γ₂ t⟫ * (h7 - ℓ * h4.1)
    rw [hx, hy, zero_smul, zero_smul, sub_zero, smul_eq_zero, or_iff_right hℓ] at h6
    rw [hx, hy, h6]
    rfl

/-- A chord is nondegenerate if near its ends the Lagrangian consists of the covectors normal to
curves that satisfy the condition of `isBigO_frontMap`. -/
theorem Chord.isNondegenerate_of_front {L : Set Phase} (c : Chord L) (hγ₁ : ContDiff ℝ 2 γ₁)
    (hγ₂ : ContDiff ℝ 2 γ₂) {σ τ : Phase → ℝ} (hσ : ContinuousWithinAt σ L c.start)
    (hτ : ContinuousWithinAt τ L (reebFlow c.length c.start))
    (h₁ : ∀ᶠ x in 𝓝[L] c.start, γ₁ (σ x) = x.1 ∧ ⟪x.2, deriv γ₁ (σ x)⟫ = 0 ∧
      a * (σ x - σ c.start) = 0)
    (h₂ : ∀ᶠ x in 𝓝[L] (reebFlow c.length c.start), γ₂ (τ x) = x.1 ∧ ⟪x.2, deriv γ₂ (τ x)⟫ = 0 ∧
      b * (τ x - τ (reebFlow c.length c.start)) = 0)
    (hs : σ c.start = s) (ht : τ (reebFlow c.length c.start) = t)
    (hdet : (⟪deriv γ₁ s, deriv γ₁ s⟫ - c.length * (⟪c.start.2, deriv (deriv γ₁) s⟫ + a)) *
      (⟪deriv γ₂ t, deriv γ₂ t⟫ + c.length * (⟪c.start.2, deriv (deriv γ₂) t⟫ + b)) ≠
        ⟪deriv γ₁ s, deriv γ₂ t⟫ ^ 2) : c.IsNondegenerate := by
  subst hs ht
  set e := c.start.2
  set y := reebFlow c.length c.start with hy
  have he : ‖e‖ = 1 := c.norm_start
  obtain ⟨hs₀, hs₁, -⟩ := h₁.self_of_nhdsWithin c.start_mem
  obtain ⟨ht₀, ht₁, -⟩ := h₂.self_of_nhdsWithin c.finish_mem
  have hO := isBigO_frontMap hγ₁ hγ₂ he c.length_pos.ne' (by rw [ht₀, hs₀]; rfl) hs₁ ht₁ hdet
  let u : Phase → Space := fun x => ‖x.2‖⁻¹ • x.2
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have hu : ∀ x : Phase, x.2 = e → Tendsto u (𝓝[L] x) (𝓝 e) ∧ ∀ᶠ z in 𝓝[L] x, z.2 ≠ 0 := by
    intro x hx
    have h0 : x.2 ≠ 0 := hx ▸ he0
    have hc : ContinuousAt u x :=
      (continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul continuousAt_snd
    have hux : u x = e := by simp [u, hx, he]
    exact ⟨hux ▸ hc.tendsto.mono_left nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (continuousAt_snd.eventually_ne h0)⟩
  have key : ∀ {γ : ℝ → Space} {a s r : ℝ} {x : Phase}, x.2 ≠ 0 →
      γ r = x.1 ∧ ⟪x.2, deriv γ r⟫ = 0 ∧ a * (r - s) = 0 →
        frontMap γ a s (r, u x) = (orientedLine x, 0, 1) := by
    rintro γ a s r x hx ⟨h1, h2, h3⟩
    have h4 : ‖‖x.2‖⁻¹ • x.2‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    simp only [frontMap, u, orientedLine, h1, h3, real_inner_smul_left _ (deriv γ r), h2, mul_zero,
      add_zero, real_inner_self_eq_norm_sq, h4, one_pow]
  have h1 := (hu c.start rfl).2.and h₁
  have h2 := (hu y rfl).2.and h₂
  have hY := ((hσ.tendsto.prodMk_nhds (hu c.start rfl).1).comp tendsto_fst).prodMk_nhds
    ((hτ.tendsto.prodMk_nhds (hu y rfl).1).comp tendsto_snd)
  have hl : ∀ᶠ z : Phase × Phase in 𝓝[L] c.start ×ˢ 𝓝[L] y,
      frontMap γ₁ a (σ c.start) (σ z.1, u z.1) = (orientedLine z.1, 0, 1) ∧
      frontMap γ₂ b (τ y) (τ z.2, u z.2) = (orientedLine z.2, 0, 1) :=
    ((h1.prod_inl _).and (h2.prod_inr _)).mono fun z hz => ⟨key hz.1.1 hz.1.2, key hz.2.1 hz.2.2⟩
  have hO' := hO.comp_tendsto (tendsto_inf.2 ⟨hY, tendsto_principal.2
    (hl.mono fun z hz => ⟨congrArg Prod.snd hz.1, congrArg Prod.snd hz.2⟩)⟩)
  obtain ⟨C, hC⟩ := hO'.bound
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hC.and hl)
  obtain ⟨ε₁, hε₁, hP'⟩ := Metric.mem_nhdsWithin_iff.1 hP
  obtain ⟨ε₂, hε₂, hQ'⟩ := Metric.mem_nhdsWithin_iff.1 hQ
  refine ⟨C, min ε₁ ε₂ / 2, by positivity, fun x hx z hz hxε hzε => ?_⟩
  have hd : ∀ {x x₀ : Phase}, x₀.2 = e → relDist x x₀ ≤ min ε₁ ε₂ / 2 → dist x x₀ < min ε₁ ε₂ := by
    intro x x₀ h0 h
    rw [relDist, h0, he, inv_one, one_mul] at h
    rw [dist_eq_norm, Prod.norm_def]
    refine (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans_lt (lt_of_le_of_lt ?_
      (half_lt_self (lt_min hε₁ hε₂)))
    rw [← h0] at h
    exact h
  obtain ⟨h3, h4, h5⟩ := hPQ (hP' ⟨(hd (x₀ := c.start) rfl hxε).trans_le (min_le_left _ _), hx⟩)
    (hQ' ⟨(hd (x₀ := y) rfl hzε).trans_le (min_le_right _ _), hz⟩)
  have h6 := key he0 (h₁.self_of_nhdsWithin c.start_mem)
  rw [show u c.start = e from by change ‖e‖⁻¹ • e = e; rw [he, inv_one, one_smul]] at h6
  simpa only [Function.comp_apply, h4, h5, h6] using h3

variable {K : SpaceKnot} {p : Space}

theorem mem_unitConormal {x : Phase} (h : x ∈ conormalCone K) (hx : ‖x.2‖ = 1) :
    x ∈ unitConormal K :=
  let ⟨_, s, hs, hs'⟩ := h
  ⟨s, hs, hx, hs'⟩

private theorem mem_link {x : Phase} (h : x ∈ conormalCone K ∪ fibreCone p) (hx : ‖x.2‖ = 1) :
    x ∈ unitConormal K ∪ unitFibre p :=
  h.imp (fun h => mem_unitConormal h hx) fun h => ⟨h.1, hx⟩

/-- A knot with nondegenerate chords has finitely many chords. -/
theorem finite_chord (h : HasMorseChords K) : Finite (Chord (conormalCone K)) := by
  have := h.finite_reebChord
  refine Finite.of_injective (fun c : Chord (conormalCone K) => (⟨c.start, c.length, c.length_pos,
    mem_unitConormal c.start_mem c.norm_start, mem_unitConormal c.finish_mem c.norm_start⟩ :
      ReebChord K)) fun c c' e => ?_
  exact Chord.ext (congrArg ReebChord.start e) (congrArg ReebChord.length e)

/-- A knot and a point with nondegenerate chords have finitely many chords. -/
theorem finite_chord_union (h : HasMorseLinkChords K p) :
    Finite (Chord (conormalCone K ∪ fibreCone p)) := by
  have := h.finite_linkChord
  refine Finite.of_injective (fun c : Chord (conormalCone K ∪ fibreCone p) =>
    (⟨c.start, c.length, c.length_pos, mem_link c.start_mem c.norm_start,
      mem_link c.finish_mem c.norm_start⟩ : LinkChord K p)) fun c c' e => ?_
  exact Chord.ext (congrArg LinkChord.start e) (congrArg LinkChord.length e)

/-- Near a point of the cone over the conormal the parameter of the knot is continuous. -/
theorem exists_continuousWithinAt_parameter {L : Set Phase} {x₀ : Phase} (hx₀ : x₀ ∈ conormalCone K)
    (hL : ∀ᶠ x in 𝓝[L] x₀, x ∈ conormalCone K) :
    ∃ σ : Phase → ℝ, ContinuousWithinAt σ L x₀ ∧ ∀ᶠ x in 𝓝[L] x₀,
      K 0 (σ x) = x.1 ∧ ⟪x.2, deriv (K 0) (σ x)⟫ = 0 ∧ 0 * (σ x - σ x₀) = 0 := by
  obtain ⟨-, s₀, hs₀, -⟩ := hx₀
  obtain ⟨σ, U, hU, hU0, hσ, hσ0, -, hσK⟩ := exists_smooth_parameter K s₀
  rw [hs₀] at hU0 hσ0
  refine ⟨fun x => σ x.1, (ContinuousAt.comp (f := Prod.fst)
    (hσ.continuousOn.continuousAt (hU.mem_nhds hU0)) continuousAt_fst).continuousWithinAt, ?_⟩
  filter_upwards [hL, nhdsWithin_le_nhds (continuousAt_fst.eventually (hU.mem_nhds hU0))]
    with x ⟨_, s, hs, hxs⟩ hxU
  have hK := hσK _ hxU ⟨s, hs⟩
  refine ⟨hK, ?_, zero_mul _⟩
  rw [← (deriv_parameter K (σ x.1)).1, hK, ← hs, (deriv_parameter K s).1, hxs]

variable {L : Set Phase}

/-- A chord from a knot to itself is nondegenerate if its Hessian is. -/
theorem Chord.isNondegenerate_of_pure (c : Chord L) (h₁ : c.start ∈ conormalCone K)
    (h₂ : reebFlow c.length c.start ∈ conormalCone K)
    (h : (⟨c.start, c.length, c.length_pos, mem_unitConormal h₁ c.norm_start,
      mem_unitConormal h₂ c.norm_start⟩ : ReebChord K).hessian.det ≠ 0)
    (hL₁ : ∀ᶠ x in 𝓝[L] c.start, x ∈ conormalCone K)
    (hL₂ : ∀ᶠ x in 𝓝[L] (reebFlow c.length c.start), x ∈ conormalCone K) : c.IsNondegenerate := by
  obtain ⟨σ, hσ, hσK⟩ := exists_continuousWithinAt_parameter h₁ hL₁
  obtain ⟨τ, hτ, hτK⟩ := exists_continuousWithinAt_parameter h₂ hL₂
  have hK : ContDiff ℝ 2 (K 0) := (K.contDiff 0).of_le ENat.LEInfty.out
  refine c.isNondegenerate_of_front hK hK hσ hτ hσK hτK rfl rfl ?_
  have hs := (hσK.self_of_nhdsWithin c.start_mem).1
  have ht := (hτK.self_of_nhdsWithin c.finish_mem).1
  rw [ReebChord.det_hessian _ hs ht] at h
  have hst : K 0 (σ c.start) - K 0 (τ (reebFlow c.length c.start)) = -(c.length • c.start.2) := by
    rw [hs, ht, reebFlow]
    simp
  rw [chordDet, hst] at h
  simp only [inner_neg_left, real_inner_smul_left] at h
  refine fun h0 => h ?_
  linear_combination h0

/-- The chords of a knot with nondegenerate chords are nondegenerate as chords of the cone. -/
theorem Chord.isNondegenerate (h : HasMorseChords K) (c : Chord (conormalCone K)) :
    c.IsNondegenerate :=
  c.isNondegenerate_of_pure c.start_mem c.finish_mem (h _) self_mem_nhdsWithin self_mem_nhdsWithin

/-- A chord between a knot and a point is nondegenerate if the distance to the point is. -/
theorem inner_add_ne_zero {s ℓ : ℝ} {e : Space} (h : footHessian K p (K 0 s) ≠ 0)
    (hs : K 0 s = p + ℓ • e) :
    ⟪deriv (K 0) s, deriv (K 0) s⟫ + ℓ * ⟪e, deriv (deriv (K 0)) s⟫ ≠ 0 := by
  rwa [footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2, hs, add_sub_cancel_left,
    real_inner_smul_left] at h

/-- A chord of the cone of a knot and a point is nondegenerate if it is as a chord of the link. -/
theorem Chord.isNondegenerate_of_linkChord (hp : ∀ s, K 0 s ≠ p)
    {c : Chord (conormalCone K ∪ fibreCone p)} {c' : LinkChord K p} (hs : c'.start = c.start)
    (hl : c'.length = c.length) (h : c'.IsNondegenerate) : c.IsNondegenerate := by
  have hr : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous
    (by positivity) (K.contDiff 0).continuous).isClosed
  have hK : ContDiff ℝ 2 (K 0) := (K.contDiff 0).of_le ENat.LEInfty.out
  have hA : ∀ {x : Phase}, x ∈ conormalCone K →
      ∀ᶠ y in 𝓝[conormalCone K ∪ fibreCone p] x, y ∈ conormalCone K := by
    rintro x ⟨-, s, hs, -⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuousAt_fst.eventually_ne (hs ▸ hp s))] with y hy hy'
    exact hy.resolve_right fun hy => hy' hy.1
  have hB : ∀ {x : Phase} (b : ℝ), x ∈ fibreCone p →
      ∀ᶠ y in 𝓝[conormalCone K ∪ fibreCone p] x, (fun _ : ℝ => p) 0 = y.1 ∧
        ⟪y.2, deriv (fun _ : ℝ => p) 0⟫ = 0 ∧ b * ((0 : ℝ) - 0) = 0 := by
    intro x b hx
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_fst.eventually
      (hr.isOpen_compl.mem_nhds (hx.1 ▸ fun ⟨s, hs⟩ => hp s hs)))] with y hy hy'
    exact ⟨(hy.resolve_left fun ⟨_, s, hs, _⟩ => hy' ⟨s, hs⟩).1.symm, by simp, by simp⟩
  have hℓ := c.length_pos.ne'
  obtain ⟨hP, hT, hF⟩ := h
  have hf : c'.finish = reebFlow c.length c.start := congrArg₂ reebFlow hl hs
  rw [LinkChord.IsToKnot, hs, hf] at hT
  rw [LinkChord.IsFromKnot, hs, hf] at hF
  rcases c.start_mem with h₁ | h₁ <;> rcases c.finish_mem with h₂ | h₂
  · have h3 : c'.IsPure := ⟨hs ▸ mem_unitConormal h₁ c.norm_start,
      hf ▸ mem_unitConormal h₂ c.norm_start⟩
    have h4 : c'.toReebChord h3 = ⟨c.start, c.length, c.length_pos,
      mem_unitConormal h₁ c.norm_start, mem_unitConormal h₂ c.norm_start⟩ := ReebChord.ext hs hl
    exact c.isNondegenerate_of_pure h₁ h₂ (h4 ▸ hP h3) (hA h₁) (hA h₂)
  · obtain ⟨σ, hσ, hσK⟩ := exists_continuousWithinAt_parameter h₁ (hA h₁)
    have h3 := (hσK.self_of_nhdsWithin c.start_mem).1
    refine c.isNondegenerate_of_front hK contDiff_const hσ continuousWithinAt_const hσK (hB 1 h₂)
      rfl rfl ?_
    have h5 : c.start.1 + c.length • c.start.2 = p := h₂.1
    have h6 := inner_add_ne_zero (ℓ := -c.length) (e := c.start.2)
      (h3 ▸ hF ⟨mem_unitConormal h₁ c.norm_start, h₂.1, c.norm_start⟩)
      (by rw [h3, eq_sub_of_add_eq h5, neg_smul, sub_eq_add_neg])
    simpa [hℓ, sub_eq_add_neg] using h6
  · obtain ⟨τ, hτ, hτK⟩ := exists_continuousWithinAt_parameter h₂ (hA h₂)
    have h3 := (hτK.self_of_nhdsWithin c.finish_mem).1
    refine c.isNondegenerate_of_front contDiff_const hK continuousWithinAt_const hτ (hB 1 h₁) hτK
      rfl rfl ?_
    have h5 := inner_add_ne_zero (e := c.start.2)
      (h3 ▸ hT ⟨⟨h₁.1, c.norm_start⟩, mem_unitConormal h₂ c.norm_start⟩)
      (h3.trans (congrArg (· + c.length • c.start.2) h₁.1))
    simpa [hℓ] using h5
  · have h3 : c.start.1 + c.length • c.start.2 = p := h₂.1
    rw [h₁.1, add_eq_left, smul_eq_zero, or_iff_right hℓ] at h3
    exact absurd h3 h₁.2

/-- The chords of a knot and a point are nondegenerate as chords of the cone. -/
theorem Chord.isNondegenerate_union (h : HasMorseLinkChords K p)
    (c : Chord (conormalCone K ∪ fibreCone p)) : c.IsNondegenerate :=
  Chord.isNondegenerate_of_linkChord h.notMem rfl rfl (h.isNondegenerate ⟨c.start, c.length,
    c.length_pos, mem_link c.start_mem c.norm_start, mem_link c.finish_mem c.norm_start⟩)

end KnotContact.Compactness
