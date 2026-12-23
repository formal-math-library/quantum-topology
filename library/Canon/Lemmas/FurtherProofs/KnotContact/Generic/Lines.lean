/-
Finiteness of nondegenerate chords, and points off the lines through them.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.Knot.Perturbation
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.RegularParameters
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Nondegenerate chords and the lines through them

The nondegenerate chords of a knot are isolated, and there are none between close points, so there
are finitely many.  Almost every point of space lies on none of the lines through them and is the
centre of a fibre sphere that forms with the conormal torus a link with nondegenerate chords.

## Main results

* `KnotContact.HasMorseChords.finite_reebChord`
* `KnotContact.HasMorseLinkChords.finite_linkChord`
* `KnotContact.exists_point_hasMorseLinkChords`
-/

open Set Function MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace KnotContact

theorem finite_of_isolated {X : Type*} [TopologicalSpace X] {C S : Set X} (hC : IsCompact C)
    (hS : S ⊆ C) (h : ∀ x ∈ C, ∀ᶠ y in 𝓝[≠] x, y ∉ S) : S.Finite := by
  by_contra hi
  obtain ⟨x, hx, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hC hS
  exact accPt_iff_frequently_nhdsNE.1 ha (by simpa using h x hx)

/-- A short secant of a regular curve is not orthogonal to the curve. -/
theorem eventually_inner_sub_ne_zero {γ : ℝ → Space} (hγ : ContDiff ℝ 1 γ) {s : ℝ}
    (h : deriv γ s ≠ 0) :
    ∀ᶠ p in 𝓝 (s, s), p.1 ≠ p.2 → ⟪γ p.1 - γ p.2, deriv γ p.1⟫ ≠ 0 := by
  have ha : 0 < ‖deriv γ s‖ := norm_pos_iff.2 h
  have h1 := (hγ.contDiffAt.hasStrictDerivAt one_ne_zero (x := s)).isLittleO.def (half_pos ha)
  have hc : ContinuousAt (fun p : ℝ × ℝ => ⟪deriv γ s, deriv γ p.1⟫ -
      ‖deriv γ s‖ / 2 * ‖deriv γ p.1‖) (s, s) := by
    have := (hγ.continuous_deriv le_rfl).comp (continuous_fst (X := ℝ) (Y := ℝ))
    exact ((continuous_const.inner this).sub (continuous_const.mul this.norm)).continuousAt
  have h2 := hc.eventually_const_lt (u := 0) (by
    dsimp only
    rw [real_inner_self_eq_norm_sq]
    nlinarith)
  filter_upwards [h1, h2] with p h1 h2 hne h0
  have h3 := (abs_real_inner_le_norm _ (deriv γ p.1)).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  rw [ContinuousLinearMap.toSpanSingleton_apply, inner_sub_left, h0, zero_sub, abs_neg,
    real_inner_smul_left, abs_mul] at h3
  have h4 := mul_pos (abs_pos.2 (sub_ne_zero.2 hne)) h2
  rw [Real.norm_eq_abs] at h3
  linarith [mul_le_mul_of_nonneg_left (le_abs_self ⟪deriv γ s, deriv γ p.1⟫)
    (abs_nonneg (p.1 - p.2))]

/-- The parameters in one period of the ends of the chords are finitely many. -/
theorem HasMorseChords.finite_parameters {K : SpaceKnot} (h : HasMorseChords K) :
    {p : ℝ × ℝ | p ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) ∧ K 0 p.1 ≠ K 0 p.2 ∧
      chordEquations (K 0) p = 0}.Finite := by
  have hK : ContDiff ℝ 2 (K 0) := (K.contDiff 0).of_le ENat.LEInfty.out
  refine finite_of_isolated (isCompact_Icc.prod isCompact_Icc) (fun p hp => hp.1) fun p _ => ?_
  obtain ⟨L, hL, -⟩ := hasFDerivAt_chordEquations hK p
  by_cases hp : K 0 p.1 = K 0 p.2
  · obtain ⟨-, k, hk⟩ := K.injective hp
    have h1 : Tendsto (fun q : ℝ × ℝ => (q.1, q.2 + k * (2 * Real.pi))) (𝓝[≠] p)
        (𝓝 (p.1, p.1)) := by
      refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ ?_) nhdsWithin_le_nhds
      rw [← hk, add_sub_cancel]
    filter_upwards [h1.eventually (eventually_inner_sub_ne_zero (hK.of_le one_le_two)
      (K.deriv_ne_zero 0 p.1))] with q hq ⟨_, hne, h0⟩
    simp only [(K.periodic 0).int_mul k q.2] at hq
    refine hq (fun h1 => hne ?_) (congrArg Prod.fst h0)
    rw [h1, (K.periodic 0).int_mul k q.2]
  · by_cases h0 : chordEquations (K 0) p = 0
    · have h1 := injective_fderiv_chordEquations hK (hasMorseChords_iff.1 h _ _ hp h0)
      obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot.2 h1)
      exact (hL.differentiableAt.hasFDerivAt.eventually_ne ⟨C, hC⟩).mono fun q hq h => hq h.2.2
    · exact ((hL.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds).mono
        fun q hq h => hq h.2.2

theorem exists_mem_Icc_eq (K : SpaceKnot) (s : ℝ) : ∃ s' ∈ Icc 0 (2 * Real.pi), K 0 s = K 0 s' ∧
    deriv (K 0) s = deriv (K 0) s' := by
  have h : Periodic (fun s => (K 0 s, deriv (K 0) s)) (2 * Real.pi) := fun s =>
    Prod.ext (K.periodic 0 s) (Knot.Perturbation.periodic_deriv (K.periodic 0) s)
  obtain ⟨s', hs', h'⟩ := h.exists_mem_Ico₀ Real.two_pi_pos s
  exact ⟨s', Ico_subset_Icc_self hs', Prod.ext_iff.1 h'⟩

/-- The pairs of the ends of the chords are finitely many. -/
theorem HasMorseChords.finite_range_ends {K : SpaceKnot} (h : HasMorseChords K) :
    (range fun c : ReebChord K => (c.start.1, c.finish.1)).Finite := by
  refine (h.finite_parameters.image fun p => (K 0 p.1, K 0 p.2)).subset ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨s, t, hs, ht, hne, h0⟩ := c.exists_parameters
  obtain ⟨s', hs', h1, h2⟩ := exists_mem_Icc_eq K s
  obtain ⟨t', ht', h3, h4⟩ := exists_mem_Icc_eq K t
  refine ⟨(s', t'), ⟨⟨hs', ht'⟩, by rwa [← h1, ← h3], ?_⟩, by simp only [← h1, ← h3, hs, ht]⟩
  simpa only [chordEquations, h1, h2, h3, h4] using h0

/-- A segment of the Reeb flow is determined by its ends. -/
theorem eq_of_ends_eq {x y : Phase} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hx : ‖x.2‖ = 1)
    (hy : ‖y.2‖ = 1) (h : x.1 = y.1) (h' : (reebFlow σ x).1 = (reebFlow τ y).1) :
    x = y ∧ σ = τ := by
  change x.1 + σ • x.2 = y.1 + τ • y.2 at h'
  rw [h, add_right_inj] at h'
  have h1 : σ = τ := by
    simpa [norm_smul, hx, hy, abs_of_pos, hσ, hτ] using congrArg norm h'
  subst h1
  exact ⟨Prod.ext h (smul_right_injective _ hσ.ne' h'), rfl⟩

/-- **Nondegenerate chords are finitely many.** -/
theorem HasMorseChords.finite_reebChord {K : SpaceKnot} (h : HasMorseChords K) :
    Finite (ReebChord K) := by
  have := h.finite_range_ends.to_subtype
  refine Finite.of_injective_finite_range (f := fun c : ReebChord K => (c.start.1, c.finish.1))
    fun c d hcd => ?_
  obtain ⟨-, -, hc, -⟩ := c.start_mem
  obtain ⟨-, -, hd, -⟩ := d.start_mem
  obtain ⟨h1, h2⟩ := eq_of_ends_eq c.length_pos d.length_pos hc hd (Prod.ext_iff.1 hcd).1
    (Prod.ext_iff.1 hcd).2
  exact ReebChord.ext h1 h2

theorem hasDerivAt_inner_sub (K : SpaceKnot) (p : Space) (s : ℝ) :
    HasDerivAt (fun s => ⟪K 0 s - p, deriv (K 0) s⟫) (footHessian K p (K 0 s)) s := by
  have h := (((K.contDiff 0).differentiable (by simp) s).hasDerivAt.sub_const p).inner ℝ
    (((K.contDiff 0).of_le ENat.LEInfty.out : ContDiff ℝ 2 (K 0)).differentiable_deriv_two
      s).hasDerivAt
  refine h.congr_deriv ?_
  rw [footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2, add_comm]

/-- The chords between a knot and a point are finitely many. -/
theorem HasMorseLinkChords.finite_feet {K : SpaceKnot} {p : Space}
    (h : HasMorseLinkChords K p) :
    {q | ∃ s, K 0 s = q ∧ ⟪K 0 s - p, deriv (K 0) s⟫ = 0}.Finite := by
  have h1 : {s | s ∈ Icc 0 (2 * Real.pi) ∧ ⟪K 0 s - p, deriv (K 0) s⟫ = 0}.Finite :=
    finite_of_isolated isCompact_Icc (fun s hs => hs.1) fun s _ => by
      by_cases h0 : ⟪K 0 s - p, deriv (K 0) s⟫ = 0
      · exact ((hasDerivAt_inner_sub K p s).eventually_ne (h.mixed s h0)).mono
          fun q hq h => hq h.2
      · exact (((hasDerivAt_inner_sub K p s).continuousAt.eventually_ne h0).filter_mono
          nhdsWithin_le_nhds).mono fun q hq h => hq h.2
  refine (h1.image (K 0)).subset ?_
  rintro _ ⟨s, rfl, hs⟩
  obtain ⟨s', hs', h2, h3⟩ := exists_mem_Icc_eq K s
  exact ⟨s', ⟨hs', by rwa [← h2, ← h3]⟩, h2.symm⟩

/-- **The chords of a nondegenerate link are finitely many.** -/
theorem HasMorseLinkChords.finite_linkChord {K : SpaceKnot} {p : Space}
    (h : HasMorseLinkChords K p) : Finite (LinkChord K p) := by
  have hn (c : LinkChord K p) : ‖c.start.2‖ = 1 := c.start_mem.elim (fun ⟨_, _, h, _⟩ => h)
    fun h => h.2
  have hf (y : Phase) (ρ : ℝ) (hy : y ∈ unitConormal K) (hp : y.1 + ρ • y.2 = p) :
      y.1 ∈ {q | ∃ s, K 0 s = q ∧ ⟪K 0 s - p, deriv (K 0) s⟫ = 0} := by
    obtain ⟨s, hs, -, h0⟩ := hy
    refine ⟨s, hs, ?_⟩
    rw [hs, ← hp, sub_add_cancel_left, inner_neg_left, real_inner_smul_left, h0, mul_zero, neg_zero]
  have hr : (range fun c : LinkChord K p => (c.start.1, c.finish.1)).Finite := by
    refine (h.pure.finite_range_ends.union ((((finite_singleton p).prod h.finite_feet)).union
      (h.finite_feet.prod (finite_singleton p)))).subset ?_
    rintro _ ⟨c, rfl⟩
    rcases c.start_mem with hs | hs <;> rcases c.finish_mem with ht | ht
    · exact .inl ⟨⟨c.start, c.length, c.length_pos, hs, ht⟩, rfl⟩
    · exact .inr (.inr ⟨hf c.start _ hs ht.1, ht.1⟩)
    · refine .inr (.inl ⟨hs.1, hf c.finish (-c.length) ht ?_⟩)
      simp [LinkChord.finish, reebFlow, hs.1]
    · have h0 : c.start.1 + c.length • c.start.2 = p := ht.1
      rw [hs.1, add_eq_left, smul_eq_zero] at h0
      refine (h0.elim c.length_pos.ne' fun h0 => ?_).elim
      simpa [h0] using hn c
  have := hr.to_subtype
  refine Finite.of_injective_finite_range (f := fun c : LinkChord K p => (c.start.1, c.finish.1))
    fun c d hcd => ?_
  obtain ⟨h1, h2⟩ := eq_of_ends_eq c.length_pos d.length_pos (hn c) (hn d) (Prod.ext_iff.1 hcd).1
    (Prod.ext_iff.1 hcd).2
  exact LinkChord.ext h1 h2

/-- Almost every point is off a given smooth curve. -/
theorem ae_forall_ne {γ : ℝ → Space} (hγ : ContDiff ℝ ∞ γ) : ∀ᵐ p : Space, ∀ s, γ s ≠ p := by
  have hF : ContDiff ℝ ∞ fun z : Space × ℝ => z.1 - γ z.2 := contDiff_fst.sub (hγ.comp contDiff_snd)
  refine (ae_ne_zero isOpen_univ hF.contDiffOn (fun z _ _ => surjective_fderiv_of_line
    (hF.differentiable (by simp) z) fun v => ⟨(v, 0), fun ε => ?_⟩) (by simp)).mono
      fun p hp s h => hp s trivial (sub_eq_zero.2 h.symm)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  abel

/-- For almost every point the critical points of the distance on the knot are nondegenerate. -/
theorem ae_footHessian_ne_zero (K : SpaceKnot) : ∀ᵐ p : Space, ∀ s,
    ⟪K 0 s - p, deriv (K 0) s⟫ = 0 → footHessian K p (K 0 s) ≠ 0 := by
  have hF : ContDiff ℝ ∞ fun z : Space × ℝ => ⟪K 0 z.2 - z.1, deriv (K 0) z.2⟫ :=
    (((K.contDiff 0).comp contDiff_snd).sub contDiff_fst).inner ℝ
      ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.comp contDiff_snd)
  refine (ae_surjective_fderiv isOpen_univ hF.contDiffOn fun z _ _ => surjective_fderiv_of_line
    (hF.differentiable (by simp) z) fun v =>
      ⟨(-(v / ‖deriv (K 0) z.2‖ ^ 2) • deriv (K 0) z.2, 0), fun ε => ?_⟩).mono
        fun p hp s h0 h => ?_
  · have h0 : ‖deriv (K 0) z.2‖ ≠ 0 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 z.2)
    simp [inner_sub_left, inner_add_left, inner_smul_left, h0]
    ring
  · obtain ⟨v, hv⟩ := hp s trivial h0 1
    rw [(hasDerivAt_inner_sub K p s).hasFDerivAt.fderiv] at hv
    simp [h] at hv

/-- There are points with nondegenerate chords to a knot whose own chords are nondegenerate. -/
theorem HasMorseChords.exists_hasMorseLinkChords {K : SpaceKnot}
    (h : HasMorseChords K) : ∃ p, HasMorseLinkChords K p := by
  obtain ⟨p, h1, h2⟩ := ((ae_forall_ne (K.contDiff 0)).and (ae_footHessian_ne_zero K)).exists
  exact ⟨p, h1, h, h2⟩

/-- A point off the lines through the chords of a knot. -/
theorem HasSimpleLines.union_unitFibre {K : SpaceKnot} {p : Space}
    (hl : HasSimpleLines (unitConormal K))
    (hp : ∀ (c : ReebChord K) (l : ℝ), c.start.1 + l • c.start.2 ≠ p) :
    HasSimpleLines (unitConormal K ∪ unitFibre p) := by
  intro x hx σ τ hσ hτ hx1 hx2
  have hx0 : x.2 ≠ 0 := norm_ne_zero_iff.1 ((hx.elim (fun ⟨_, _, h, _⟩ => h) And.right : ‖x.2‖ = 1)
    ▸ one_ne_zero)
  have hne (a l : ℝ) (h : l ≠ a) (hp : reebFlow l x ∈ unitFibre p)
      (ha : reebFlow a x ∈ unitConormal K ∪ unitFibre p) : reebFlow a x ∈ unitConormal K :=
    ha.resolve_right fun h' =>
      h (smul_left_injective ℝ hx0 (add_left_cancel (hp.1.trans h'.1.symm)))
  have hlt (a b l : ℝ) (hab : a < b) (ha : reebFlow a x ∈ unitConormal K)
      (hb : reebFlow b x ∈ unitConormal K) : reebFlow l x ∉ unitFibre p := fun h => by
    refine hp ⟨reebFlow a x, b - a, sub_pos.2 hab, ha, ?_⟩ (l - a) ?_
    · convert hb using 1
      simp [reebFlow, sub_smul, add_assoc]
    · rw [← h.1]
      simp [reebFlow, sub_smul, add_assoc]
  have key (a b l : ℝ) (hab : a ≠ b) (ha : reebFlow a x ∈ unitConormal K ∪ unitFibre p)
      (hb : reebFlow b x ∈ unitConormal K ∪ unitFibre p) (hla : l ≠ a) (hlb : l ≠ b) :
      reebFlow l x ∉ unitFibre p := fun h =>
    hab.lt_or_gt.elim (fun hab => hlt a b l hab (hne a l hla h ha) (hne b l hlb h hb) h)
      fun hab => hlt b a l hab (hne b l hlb h hb) (hne a l hla h ha) h
  by_contra hστ
  have h0 : reebFlow 0 x = x := by simp [reebFlow]
  refine hστ (hl x (hx.resolve_right ?_) σ τ hσ hτ (hx1.resolve_right ?_) (hx2.resolve_right ?_))
  · rw [← h0]
    exact key σ τ 0 hστ hx1 hx2 hσ.ne hτ.ne
  · exact key 0 τ σ hτ.ne (h0.symm ▸ hx) hx2 hσ.ne' hστ
  · exact key 0 σ τ hσ.ne (h0.symm ▸ hx) hx1 hτ.ne' (Ne.symm hστ)

/-- **Points off the lines through the chords** lie in every open set. -/
theorem exists_point_hasMorseLinkChords {K : SpaceKnot} (h : HasMorseChords K)
    (hl : HasSimpleLines (unitConormal K)) {U : Set Space} (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ p ∈ U, HasMorseLinkChords K p ∧ HasSimpleLines (unitConormal K ∪ unitFibre p) := by
  have := h.finite_reebChord
  obtain ⟨p, hp, hpU⟩ := (Measure.dense_of_ae ((ae_forall_ne (K.contDiff 0)).and
    ((ae_footHessian_ne_zero K).and (ae_all_iff.2 fun c : ReebChord K => ae_forall_ne
      (γ := fun l => c.start.1 + l • c.start.2)
        (contDiff_const.add (contDiff_id.smul contDiff_const)))))).exists_mem_open hU hU'
  exact ⟨p, hpU, ⟨hp.1, h, hp.2.1⟩, hl.union_unitFibre hp.2.2⟩

end KnotContact
