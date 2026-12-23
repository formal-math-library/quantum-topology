/-
Obstructions on the ends of a bordism which are not constant at late times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndPartners
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Oblique

/-!
# Ends which move at late times

Let obstructions on the ends of a bordism be hidden from the cylinder functions.  On an end which is
not constant at late times there is a late time at which the connection does not come again on any
end.  There the obstruction is a multiple of the velocity of the end.  It is also orthogonal to the
velocity, so it vanishes.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsEndLine.exists_forall_not_isGaugeEquivalent`: ends which run
  in opposite directions do not meet at late times.
* `FurtherProofs.Orbifold.SliceTerm.IsEndLine.inner_velocity_eq_zero`: solutions of the adjoint
  equation are orthogonal to the velocity.
* `FurtherProofs.Orbifold.SliceTerm.IsHiddenOnEnds.exists_eq_zero_of_gradient_ne_zero`: hidden
  obstructions vanish at some time.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {φ : ℝ → ℝ} {ε ε' t t₀ : ℝ} {a a' w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b b' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Two ends which run in opposite directions of the time: late times of the first are not
equivalent to late times of the second. -/
theorem SliceTerm.IsEndLine.exists_forall_not_isGaugeEquivalent (h : S.IsEndLine φ ε a b)
    (h' : S.IsEndLine φ (-ε) a' b') (hφ : ∀ t, 1 ≤ t → φ t = 1) (hε : ε * ε = 1)
    (h0 : ∀ t, 1 ≤ ε * t → S.gradient (a t) ≠ 0) :
    ∃ R, ∀ t s, R ≤ ε * t → 1 ≤ -ε * s → ¬F.IsGaugeEquivalent (a t) (a' s) := by
  have hε' : -ε * -ε = 1 := by rw [neg_mul_neg, hε]
  -- moving along both lines
  have key (t s : ℝ) (ht : 1 ≤ ε * t) (hs : 1 ≤ -ε * s) (h1 : F.IsGaugeEquivalent (a t) (a' s)) :
      F.IsGaugeEquivalent (a ε) (a' (ε - t + s)) := by
    obtain ⟨u, hu, hu'⟩ := h1
    have h2 := (((h.isFlowLine hφ).comp_add t).gaugeTransform hu).mono
      (u := {r | 1 ≤ ε * (r + t)} ∩ {r | 1 ≤ -ε * (r + s)}) fun r hr => hr.1
    have h3 := ((h'.isFlowLine hφ).comp_add s).mono
      (u := {r | 1 ≤ ε * (r + t)} ∩ {r | 1 ≤ -ε * (r + s)}) fun r hr => hr.2
    have h4 (r : ℝ) {δ : ℝ} (hδ : δ * δ = 1) : {x | 1 ≤ δ * (x + r)}.OrdConnected := by
      have h5 := ordConnected_le_mul hδ (1 - δ * r)
      convert h5 using 2
      simp only [mul_add, sub_le_iff_le_add]
    have h5 := h2.eqOn_of_eq ((h4 t hε).inter (h4 s hε')) h3 (t₀ := 0)
      ⟨by simpa using ht, hs.trans_eq (by rw [zero_add])⟩ (by simpa using hu')
    have h6 := h5 (x := ε - t) ⟨by simp [hε], by
      show 1 ≤ -ε * (ε - t + s)
      nlinarith⟩
    simp only [sub_add_cancel] at h6
    exact ⟨u, hu, h6⟩
  by_cases hτ : ∃ τ, 1 ≤ -ε * τ ∧ F.IsGaugeEquivalent (a ε) (a' τ)
  · obtain ⟨τ, hτ, h1⟩ := hτ
    have h2 (s : ℝ) (hs : 1 ≤ -ε * s) : S.gradient (a' s) ≠ 0 := fun h3 => by
      obtain ⟨u, hu, hu'⟩ := h1
      refine h0 ε hε.ge (funext fun x => norm_eq_zero.1 ?_)
      rw [← S.norm_gradient_gaugeTransform (h.isConnectionPath.isConnection ε) hu, hu',
        h'.eq_of_gradient_eq_zero hφ hε' hs h3 hτ, h3, Pi.zero_apply, norm_zero]
    refine ⟨max 1 (-ε * τ + 1), fun t s ht hs h3 => ?_⟩
    have h4 := key t s ((le_max_left _ _).trans ht) hs h3
    have h5 := h'.eq_of_isGaugeEquivalent hφ hε' h2 hτ (t' := ε - t + s) ?_ (h1.symm.trans h4)
    · have h6 := (le_max_right _ _).trans ht
      rw [h5] at h6
      nlinarith
    · have h6 := (le_max_left _ _).trans ht
      nlinarith
  · refine ⟨1, fun t s ht hs h3 => hτ ⟨_, ?_, key t s ht hs h3⟩⟩
    nlinarith

/-- **Solutions of the adjoint equation are orthogonal to the velocity** if they are bounded in the
mean at some late times. -/
theorem SliceTerm.IsEndLine.inner_velocity_eq_zero (h : S.IsEndLine φ ε a b)
    (hφ : ∀ t, 1 ≤ t → φ t = 1) (hε : ε * ε = 1) (hw : F.IsConnectionPath w)
    (hd : ∀ t x, 1 < ε * t → HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + S.deriv (a t) (w t) x i) t)
    (hb : ∀ R, ∃ t, R ≤ ε * t ∧ ∫ x, ‖w t x‖ ^ 2 ∂T.volume ≤ 1) (ht : 1 < ε * t) :
    ⟪formPair (hw.isConnection t), formPair (h.isConnectionPath.velocity.isConnection t)⟫ = 0 := by
  have ha := h.isConnectionPath
  set f := fun t => ⟪formPair (hw.isConnection t), formPair (ha.velocity.isConnection t)⟫ with hf
  have ho : IsOpen {t | 1 < ε * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have h1 (t : ℝ) (ht : 1 < ε * t) : HasDerivAt f 0 t := by
    refine ((hw.hasDerivAt_formPair t).inner ℝ
      (ha.velocity.hasDerivAt_formPair t)).congr_deriv ?_
    have h2 := inner_formPair_of_snd_eq (ha.velocity.isConnection t) (hw.velocity.isConnection t)
      (u := S.hessian (ha.isConnection t) (formPair (hw.isConnection t))) fun x =>
        Eq.trans (PiLp.ext fun i => S.hessian_formPair_snd _ _ x i) (hd t x ht).deriv.symm
    have h3 := inner_formPair_of_snd_eq (hw.isConnection t) (ha.velocity.velocity.isConnection t)
      (u := (-1 : ℝ) • S.hessian (ha.isConnection t) (formPair (ha.velocity.isConnection t)))
      fun x => by
        refine Eq.trans (PiLp.ext fun i => ?_) ((h.isFlowLine hφ).hasDerivAt_velocity
          (mem_of_superset (ho.mem_nhds ht) fun s (hs : 1 < ε * s) => hs.le) x).deriv.symm
        exact (neg_one_smul ℝ _).trans (congrArg (-·) (S.hessian_formPair_snd _ _ x i))
    rw [← h2, real_inner_comm, ← h3, real_inner_smul_left, neg_one_mul, S.isSymmetric_hessian,
      real_inner_comm]
    exact neg_add_cancel _
  have hs : IsPreconnected {t | 1 < ε * t} := by
    refine OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp only [mem_ofPred_eq] at hx hy ⊢ <;>
      linarith [hz.1, hz.2]
  have h2 (s : ℝ) (hs' : 1 < ε * s) : f t = f s :=
    ho.is_const_of_deriv_eq_zero hs (fun s hs => (h1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (h1 s hs).deriv) ht hs'
  obtain ⟨C, hC, hC'⟩ := SmoothSection.exists_norm_le F.imaginaryPairs
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg _))
  obtain ⟨R, hR⟩ := h.exists_norm_velocity_le (η / C) (by positivity)
  obtain ⟨s, hs, hs'⟩ := hb (max R 2)
  have h3 : ‖formPair (hw.isConnection s)‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 (le_of_eq_of_le ?_ hs')
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_left _)).trans
      ((zero_add _).trans (real_inner_self_eq_norm_sq _)))
  have h4 : ‖formPair (ha.velocity.isConnection s)‖ ≤ C * (η / C) :=
    hC' _ _ (by positivity) fun x => (WithLp.norm_toLp_snd 2 _ _ _).trans_le
      (hR s ((le_max_left _ _).trans hs) x)
  rw [mul_div_cancel₀ _ hC.ne'] at h4
  show ‖f t‖ ≤ 0 + η
  rw [h2 s (one_lt_two.trans_le ((le_max_right _ _).trans hs)), zero_add]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul h3 h4 (norm_nonneg _) zero_le_one).trans_eq
    (one_mul η))

end Line

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {S : SliceTerm F} {κ : Type*} [Fintype κ] {φ : ℝ → ℝ}
  {ε : κ → ℝ} {a w : κ → ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}

/-- **Ends which are not constant at late times.** -/
theorem SliceTerm.IsHiddenOnEnds.exists_eq_zero_of_gradient_ne_zero
    (h : S.IsHiddenOnEnds e A₀ φ ε a w b Γ) (hU : F.IsPart e A₀) {k : κ} (hS : S.IsOblique)
    (h0 : ∀ t, 1 ≤ ε k * t → S.gradient (a k t) ≠ 0) : ∃ t, 1 / 2 < ε k * t ∧ w k t = 0 := by
  have hφ := h.isEndCutoff.eq_one
  have hε := h.sign_mul_self k
  have he := h.isEndLine k
  have hf := he.isFlowLine hφ
  have ho (r : ℝ) : IsOpen {t | r < ε k * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  -- late times do not come again on the other end
  obtain ⟨R, hR⟩ : ∃ R, ∀ l ≠ k, ∀ t s, R ≤ ε k * t → 1 ≤ ε l * s →
      ¬F.IsGaugeEquivalent (a k t) (a l s) := by
    have h1 (l : κ) : ∃ R, l ≠ k → ∀ t s, R ≤ ε k * t → 1 ≤ ε l * s →
        ¬F.IsGaugeEquivalent (a k t) (a l s) := by
      by_cases hl : l = k
      · exact ⟨0, fun h => (h hl).elim⟩
      have h2 : ε l = -ε k := (mul_self_eq_mul_self_iff.1 ((h.sign_mul_self l).trans
        hε.symm)).resolve_left fun h3 => hl (h.injective h3)
      obtain ⟨R, hR⟩ := he.exists_forall_not_isGaugeEquivalent (h2 ▸ h.isEndLine l) hφ hε h0
      exact ⟨R, fun _ t s ht hs => hR t s ht (h2 ▸ hs)⟩
    choose R hR using h1
    obtain ⟨M, hM⟩ := (finite_range R).bddAbove
    exact ⟨M, fun l hl t s ht => hR l hl t s ((hM (mem_range_self l)).trans ht)⟩
  have hv {t : ℝ} (ht : 1 ≤ ε k * t) : pathVelocity (a k) t ≠ 0 := fun h1 => h0 t ht
    (funext fun x => neg_eq_zero.1 ((hf.velocity_eq ht x).symm.trans (congrFun h1 x)))
  -- a late time at which the gradients are independent
  let L : Filter ℝ := comap (fun t => ε k * t) atTop
  have hL : Tendsto (fun t => ε k * t) L atTop := tendsto_comap
  have : L.NeBot := atTop_neBot.comap_of_surj fun t => ⟨ε k * t, by rw [← mul_assoc, hε, one_mul]⟩
  obtain ⟨t₁, h1, ht₁⟩ := ((hS.eventually_frequently (φ := fun s => φ (ε k * s)) (l := L)
    he.isConnectionPath he.isCritical (fun η hη => by
      obtain ⟨R, hR⟩ := he.exists_norm_sub_le η hη
      exact (hL.eventually_ge_atTop R).mono hR)
    ((hL.eventually_gt_atTop (1 / 4)).mono fun t ht => ((ho _).eventually_mem ht).mono
      fun s hs x => he.velocity_eq s x hs) fun η hη => by
      obtain ⟨R, hR⟩ := he.exists_norm_velocity_le η hη
      filter_upwards [hL.eventually_ge_atTop (max 1 R)] with t ht x
      have h1 := hR t ((le_max_right _ _).trans ht) x
      rwa [hf.velocity_eq ((le_max_left _ _).trans ht), norm_neg] at h1).and
    (hL.eventually_gt_atTop (max 1 R))).exists
  obtain ⟨t, ⟨ht, hi⟩, hp⟩ := ((h.countable_partners hU k).dense_compl ℝ).inter_open_nonempty
    _ ((ho (max 1 R)).inter (h.isOpen_independent k))
      (((h1 (hv ((le_max_left _ _).trans ht₁.le))).and_eventually
        ((ho _).eventually_mem ht₁)).exists.imp fun t ht => ht.symm)
  have ht1 : 1 < ε k * t := (le_max_left _ _).trans_lt ht
  have ht2 : 1 / 2 < ε k * t := by linarith
  -- it is a simple time
  obtain ⟨r, hr⟩ := h.exists_smul_eq hU ht2 (h0 t ht1.le) (fun l s hs hls hu => by
    rcases lt_or_ge (ε l * s) 1 with h4 | h4
    · refine hp ⟨by linarith, hi, l, s, by linarith, ?_, hu⟩
      rw [hφ _ ht1.le, ← hφ 1 le_rfl]
      exact (h.isEndCutoff.strictMonoOn ⟨hs, h4.le⟩ ⟨by norm_num, le_rfl⟩ h4).ne'
    by_cases hl : l = k
    · subst hl
      exact hls rfl (he.eq_of_isGaugeEquivalent hφ hε h0 ht1.le h4 hu).symm
    · exact hR l hl t s ((le_max_right _ _).trans ht.le) h4 hu) (hv ht1.le)
  rw [hφ _ ht1.le, one_smul] at hr
  have h2 := he.inner_velocity_eq_zero hφ hε (h.isConnectionPath k) (fun t x ht => by
    have h3 := h.hasDerivAt k t x (by linarith)
    simpa only [hφ _ ht.le, one_smul] using h3) (h.exists_integral_le k) ht1
  have h3 : formPair ((h.isConnectionPath k).isConnection t) =
      r • formPair (he.isConnectionPath.velocity.isConnection t) :=
    DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
      (smul_zero r).symm (congrFun hr x)))
  rw [h3, real_inner_smul_left, mul_eq_zero, inner_self_eq_zero] at h2
  refine ⟨t, ht2, h2.elim (fun h4 => by rw [hr, h4, zero_smul]) fun h4 => (hv ht1.le
    (funext fun x => ?_)).elim⟩
  exact congrArg (fun u : SmoothSection F.imaginaryPairs => (u x).1.snd) h4

end FurtherProofs.Orbifold
