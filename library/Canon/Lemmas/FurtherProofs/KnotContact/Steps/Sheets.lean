/-
The sheets of a link at the ends of a degenerate chord.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SmallChange
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ChordFolds
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.DistanceFolds

/-!
# The sheets of a link at a degenerate chord

Near the ends of a degenerate chord of a generic family the cone over the link is given by the
directions, and the difference of the support functions has a simple fold there.

## Main results

* `KnotContact.exists_isSheet_knot`, `KnotContact.isSheet_point`: sheets at points of a knot at
  which it is curved along the covector, and at the other point.
* `KnotContact.HasSimpleFolds.exists_isSheet`: **the sheets at a degenerate chord.**
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- Sheets from conditions that hold nearby. -/
theorem eventually_isSheet {L : ℝ → Set Phase} {t₀ : ℝ} {x₀ : Phase} {q : ℝ × Space → Space}
    (hq : ContDiff ℝ ∞ q) (h0 : q (t₀, x₀.2) = x₀.1)
    (h1 : ∀ᶠ y in 𝓝 (t₀, x₀.2), ∀ v, ⟪y.2, fderiv ℝ (fun p => q (y.1, p)) y.2 v⟫ = 0)
    (h2 : ∀ᶠ y in 𝓝 (t₀, x₀), y.2 ∈ L y.1 ↔ y.2.1 = q (y.1, y.2.2)) :
    ∀ᶠ ρ in 𝓝[>] 0, IsSheet L t₀ x₀ ρ q := by
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 h2
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with ρ hρ
  exact ⟨hρ.1, hq.contDiffOn, h0, fun t ht p hp => h1 (y := (t, p)) ((max_lt ht hp).trans
    (hρ.2.trans_le (min_le_left _ _))), fun t ht x hx => h2 (y := (t, x)) ((max_lt ht hx).trans
      (hρ.2.trans_le (min_le_right _ _)))⟩

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {t₀ : ℝ}

/-- Near a point off the knot there are no points of the knots at nearby times. -/
theorem eventually_forall_knot_ne (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) {q₀ : Space}
    (h : ∀ s, F t₀ 0 s ≠ q₀) : ∀ᶠ y in 𝓝 (t₀, q₀), ∀ s, F y.1 0 s ≠ y.2 := by
  have h1 : ∀ᶠ y in 𝓝 (t₀, q₀), ∀ s ∈ Icc 0 (2 * Real.pi), F y.1 0 s ≠ y.2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h2 : Continuous fun z : (ℝ × Space) × ℝ => F z.1.1 0 z.2 - z.1.2 :=
      (hF.continuous.comp (by fun_prop : Continuous fun z : (ℝ × Space) × ℝ => (z.1.1, z.2))).sub
        (by fun_prop)
    exact (h2.continuousAt.eventually_ne (sub_ne_zero.2 (h s))).mono fun z hz => sub_ne_zero.1 hz
  filter_upwards [h1] with y hy s
  obtain ⟨s', hs', e⟩ := ((F y.1).periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
  exact e ▸ hy s' (Ico_subset_Icc_self hs')

/-- Points of the knots near a point of one of them have parameters near its parameter. -/
theorem eventually_forall_exists (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (s₀ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ y in 𝓝 (t₀, F t₀ 0 s₀), ∀ s, F y.1 0 s = y.2 →
      ∃ s', |s' - s₀| < δ ∧ F y.1 0 s' = F y.1 0 s := by
  have hC : IsCompact {s | |s - s₀| ≤ Real.pi ∧ δ ≤ |s - s₀|} :=
    (isCompact_closedBall s₀ Real.pi).inter_right
      (isClosed_le continuous_const (f := fun _ => δ) (g := fun s => |s - s₀|) (by fun_prop))
  have h1 : ∀ᶠ y in 𝓝 (t₀, F t₀ 0 s₀), ∀ s ∈ {s | |s - s₀| ≤ Real.pi ∧ δ ≤ |s - s₀|},
      F y.1 0 s ≠ y.2 := by
    refine hC.eventually_forall_of_forall_eventually fun s hs => ?_
    have h2 : Continuous fun z : (ℝ × Space) × ℝ => F z.1.1 0 z.2 - z.1.2 :=
      (hF.continuous.comp (by fun_prop : Continuous fun z : (ℝ × Space) × ℝ => (z.1.1, z.2))).sub
        (by fun_prop)
    refine (h2.continuousAt.eventually_ne (sub_ne_zero.2 fun h => ?_)).mono
      fun z hz => sub_ne_zero.1 hz
    have h3 : s = s₀ := eq_of_abs_sub_le h hs.1
    exact hδ.not_ge (by simpa [h3] using hs.2)
  filter_upwards [h1] with y hy s e
  obtain ⟨k, k', -, hk⟩ := exists_near_parameters s₀ s
  have h2 : F y.1 0 (s + (k' - k : ℤ) * (2 * Real.pi)) = F y.1 0 s :=
    ((F y.1).periodic 0).int_mul (k' - k) s
  refine ⟨s + (k' - k : ℤ) * (2 * Real.pi), not_le.1 fun h => hy _ ⟨?_, h⟩ (h2.trans e), h2⟩
  rw [abs_sub_comm]
  refine (congrArg abs ?_).trans_le hk
  push_cast
  ring

/-- The sheet at a point at which the knot is curved along the covector. -/
theorem exists_isSheet_knot (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : Continuous P)
    (hPF : ∀ s, F t₀ 0 s ≠ P t₀) {s₀ : ℝ} {d : Space} (hd : d ≠ 0)
    (h1 : ⟪d, deriv (F t₀ 0) s₀⟫ = 0) (h2 : ⟪d, deriv (deriv (F t₀ 0)) s₀⟫ ≠ 0) :
    ∃ σ : ℝ × Space → ℝ, ContDiff ℝ ∞ σ ∧ σ (t₀, d) = s₀ ∧
      (∀ᶠ y in 𝓝 (t₀, d), ⟪y.2, deriv (F y.1 0) (σ y)⟫ = 0) ∧
        ∀ᶠ ρ in 𝓝[>] 0, IsSheet (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀
          (F t₀ 0 s₀, d) ρ fun y => F y.1 0 (σ y) := by
  have hγ : ContDiff ℝ ∞ (F t₀ 0) := hF.comp (contDiff_prodMk_right t₀)
  have hΦ : ContDiff ℝ ∞ fun z : (ℝ × Space) × ℝ => ⟪z.1.2, deriv (F z.1.1 0) z.2⟫ :=
    contDiff_fst.snd.inner ℝ ((contDiff_pi.1 (contDiff_jet hF) 1).comp
      (contDiff_fst.fst.prodMk contDiff_snd))
  have h3 : HasDerivAt (fun s => ⟪d, deriv (F t₀ 0) s⟫) ⟪d, deriv (deriv (F t₀ 0)) s₀⟫ s₀ := by
    simpa using (hasDerivAt_const s₀ d).inner ℝ
      ((hγ.iterate_deriv 1).differentiable (by simp) s₀).hasDerivAt
  obtain ⟨σ, ε, δ, hε, hδ, -, hσ, hσ0, h4⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := (t₀, d)) (y₀ := s₀) h1 (h3.deriv.trans_ne h2) one_pos
  have h5 : ∀ᶠ y in 𝓝 (t₀, d), dist y (t₀, d) < ε := Metric.ball_mem_nhds _ hε
  have h6 : ∀ᶠ y in 𝓝 (t₀, d), ⟪y.2, deriv (F y.1 0) (σ y)⟫ = 0 := h5.mono fun y hy => (h4 y hy).2.1
  refine ⟨σ, hσ, hσ0, h6, eventually_isSheet (hF.comp (contDiff_fst.prodMk hσ)) (by simp [hσ0])
    (h6.mono fun y hy v => ?_) ?_⟩
  · have h7 : HasDerivAt (F y.1 0) (deriv (F y.1 0) (σ y)) (σ y) :=
      ((hF.comp (contDiff_prodMk_right y.1)).differentiable (by simp) _).hasDerivAt
    have h8 : HasFDerivAt (fun p => σ (y.1, p)) _ y.2 :=
      (hσ.differentiable (by simp) _).hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
    refine (congrArg (inner ℝ y.2)
      (DFunLike.congr_fun (h7.hasFDerivAt.comp y.2 h8).fderiv v)).trans ?_
    simp [inner_smul_right, hy]
  · have e1 : Tendsto (fun y : ℝ × Phase => (y.1, y.2.2)) (𝓝 (t₀, F t₀ 0 s₀, d)) (𝓝 (t₀, d)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have e2 : Tendsto (fun y : ℝ × Phase => (y.1, y.2.1)) (𝓝 (t₀, F t₀ 0 s₀, d))
        (𝓝 (t₀, F t₀ 0 s₀)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have e3 : ∀ᶠ y : ℝ × Phase in 𝓝 (t₀, F t₀ 0 s₀, d), y.2.1 - P y.1 ≠ 0 :=
      ContinuousAt.eventually_ne (Continuous.continuousAt (by fun_prop)) (sub_ne_zero.2 (hPF s₀))
    have e4 : ∀ᶠ y : ℝ × Phase in 𝓝 (t₀, F t₀ 0 s₀, d), y.2.2 ≠ 0 :=
      ContinuousAt.eventually_ne (Continuous.continuousAt (by fun_prop)) hd
    filter_upwards [e1.eventually h5, e2.eventually (eventually_forall_exists hF s₀ hδ), e3, e4]
      with y hy hy' hy'' h0
    refine ⟨?_, fun h => .inl ⟨h0, σ (y.1, y.2.2), h.symm, (h4 _ hy).2.1⟩⟩
    rintro (⟨-, s, hs, hs'⟩ | h)
    · obtain ⟨s', h7, h8⟩ := hy' s hs
      have h9 : deriv (F y.1 0) s' = deriv (F y.1 0) s := by
        rw [← (deriv_parameter (F y.1) s').1, h8, (deriv_parameter (F y.1) s).1]
      rw [← (h4 _ hy).2.2 s' h7 (by simpa only [h9] using hs'), h8, hs]
    · exact absurd (sub_eq_zero.2 h.1) hy''

/-- The sheet over a point off the knot. -/
theorem isSheet_point (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : ContDiff ℝ ∞ P)
    (hPF : ∀ s, F t₀ 0 s ≠ P t₀) {d : Space} (hd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] 0, IsSheet (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ (P t₀, d) ρ
      fun y => P y.1 := by
  refine eventually_isSheet (hP.comp contDiff_fst) rfl (.of_forall fun y v => by simp) ?_
  have e1 : Tendsto (fun y : ℝ × Phase => (y.1, y.2.1)) (𝓝 (t₀, P t₀, d)) (𝓝 (t₀, P t₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have e2 : ∀ᶠ y : ℝ × Phase in 𝓝 (t₀, P t₀, d), y.2.2 ≠ 0 :=
    ContinuousAt.eventually_ne (Continuous.continuousAt (by fun_prop)) hd
  filter_upwards [e1.eventually (eventually_forall_knot_ne hF hPF), e2] with y hy h0
  exact ⟨fun h => h.elim (fun ⟨_, s, hs, _⟩ => absurd hs (hy s)) And.left, fun h => .inr ⟨h, h0⟩⟩

/-- The second derivative of a function of one variable. -/
private theorem fderiv_fderiv_apply {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (s w w' : ℝ) :
    fderiv ℝ (fderiv ℝ g) s w w' = w * w' * deriv (deriv g) s := by
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) s) s :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) s).hasFDerivAt
  have h2 : deriv (deriv g) s = fderiv ℝ (fderiv ℝ g) s 1 1 :=
    (h1.clm_apply (hasFDerivAt_const (1 : ℝ) s)).hasDerivAt.deriv.trans (by simp)
  have h3 : fderiv ℝ (fderiv ℝ g) s (w • 1) (w' • 1) = w * w' * deriv (deriv g) s := by
    rw [map_smul, map_smul, h2, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simpa using h3

/-- The support functions of the sheets at a chord between the knot and the point have a simple
fold. -/
private theorem exists_isSheet_mixed (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀) {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    {s b ε : ℝ} (hε : |ε| = 1) (hb : 0 < b) (hs : ε • (F t₀ 0 s - P t₀) = b • e 0)
    (h0 : footMap (jet (F t₀ 0) s, P t₀) = 0) :
    ∃ q : ℝ × Space → Space,
      (∀ᶠ ρ in 𝓝[>] 0, IsSheet (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀
        (F t₀ 0 s, e 0) ρ q) ∧
      IsFoldPoint (fun t u => ⟪ε • (q (t, unitChart e u) - P t), unitChart e u⟫) t₀ 0 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
  have hγ : ContDiff ℝ ∞ (F t₀ 0) := hF.comp (contDiff_prodMk_right t₀)
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  have hE := contDiff_unitChart he
  have hv : ∀ v, b * ⟪e 0, v⟫ = ε * ⟪F t₀ 0 s - P t₀, v⟫ := fun v => by
    rw [← real_inner_smul_left, ← hs, real_inner_smul_left]
  have h3 : ⟪e 0, deriv (F t₀ 0) s⟫ = 0 := by
    refine (mul_eq_zero.1 ((hv _).trans ?_)).resolve_left hb.ne'
    exact mul_eq_zero_of_right ε h1
  have h4 : ⟪e 0, deriv (deriv (F t₀ 0)) s⟫ ≠ 0 := fun h => by
    have h5 := hv (deriv (deriv (F t₀ 0)) s)
    rw [h, mul_zero, zero_eq_mul, or_iff_right hε0] at h5
    have h6 : ⟪deriv (F t₀ 0) s, deriv (F t₀ 0) s⟫ +
      ⟪F t₀ 0 s - P t₀, deriv (deriv (F t₀ 0)) s⟫ = 0 := h2
    rw [h5, add_zero] at h6
    exact (F t₀).deriv_ne_zero 0 s (inner_self_eq_zero.1 h6)
  obtain ⟨σ, hσ, hσ0, h5, h6⟩ := exists_isSheet_knot hF hP.continuous h.notMem (he.ne_zero 0) h3 h4
  have hβ0 : σ (t₀, unitChart e 0) = s := by rw [unitChart_zero he, hσ0]
  refine ⟨_, h6, (isFoldPoint_inner_iff (D := fun t s => ε • (F t 0 s - P t))
    (β := fun t u => σ (t, unitChart e u)) ?_ he hb ?_ ?_ ?_ ?_).2 ?_⟩
  · exact (hF.sub (hP.comp contDiff_fst)).const_smul ε
  · rw [hβ0, hs]
  · exact hσ.comp (contDiff_fst.prodMk (hE.comp contDiff_snd))
  · have h7 : Tendsto (fun y : ℝ × ℝ × ℝ => (y.1, unitChart e y.2)) (𝓝 (t₀, 0)) (𝓝 (t₀, e 0)) :=
      (continuous_fst.prodMk (hE.continuous.comp continuous_snd)).tendsto' _ _
        (by simp [unitChart_zero he])
    filter_upwards [h7.eventually h5] with y hy w
    have h8 : HasDerivAt (F y.1 0) (deriv (F y.1 0) (σ (y.1, unitChart e y.2))) _ :=
      ((hF.comp (contDiff_prodMk_right y.1)).differentiable (by simp) _).hasDerivAt
    have h9 := ((h8.sub_const (P y.1)).const_smul ε).hasFDerivAt.fderiv
    refine (congrArg (fun v => ⟪v, unitChart e y.2⟫) (DFunLike.congr_fun h9 w)).trans ?_
    rw [real_inner_comm] at hy
    simp [inner_smul_left, hy]
  · rw [hβ0]
    intro w hw
    have h7 := hw 1
    have h8 : ∀ x, HasDerivAt (fun x => ⟪ε • (F t₀ 0 x - P t₀), e 0⟫)
        (ε * ⟪e 0, deriv (F t₀ 0) x⟫) x := fun x => by
      simpa [inner_smul_left, real_inner_comm] using (((hγ.differentiable (by simp)
        x).hasDerivAt.sub_const (P t₀)).const_smul ε).inner ℝ (hasDerivAt_const x (e 0))
    have h9 : HasDerivAt (fun x => ε * ⟪e 0, deriv (F t₀ 0) x⟫)
        (ε * ⟪e 0, deriv (deriv (F t₀ 0)) s⟫) s := by
      simpa using ((hasDerivAt_const s (e 0)).inner ℝ
        ((hγ.iterate_deriv 1).differentiable (by simp) s).hasDerivAt).const_mul ε
    rw [fderiv_fderiv_apply (((hγ.sub contDiff_const).const_smul ε).inner ℝ contDiff_const),
      funext fun x => (h8 x).deriv, h9.deriv, mul_one] at h7
    exact (mul_eq_zero.1 h7).resolve_right (mul_ne_zero hε0 h4)
  · simpa only [hβ0, norm_smul, Real.norm_eq_abs, hε, one_mul] using h.isFoldPoint_foot hF hP h0

/-- The conditions for a degenerate chord are the same for both directions. -/
private theorem chordMap_swap_eq_zero {x y : Fin 3 → Space} (h : chordMap (x, y) = 0) :
    chordMap (y, x) = 0 := by
  simp only [chordMap, Prod.mk_eq_zero] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  rw [← neg_sub (x 0)]
  simp only [inner_neg_left, h1, h2, neg_zero, true_and]
  rw [← h3, real_inner_comm (x 1) (y 1)]
  ring

/-- The support functions of the sheets at a degenerate chord of the knot have a simple fold. -/
private theorem exists_isSheet_pure (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀) {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    {s s' b : ℝ} (hb : 0 < b) (hs : F t₀ 0 s' - F t₀ 0 s = b • e 0)
    (h0 : chordMap (jet (F t₀ 0) s, jet (F t₀ 0) s') = 0) :
    ∃ q q' : ℝ × Space → Space,
      (∀ᶠ ρ in 𝓝[>] 0, IsSheet (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀
        (F t₀ 0 s, e 0) ρ q) ∧
      (∀ᶠ ρ in 𝓝[>] 0, IsSheet (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀
        (F t₀ 0 s', e 0) ρ q') ∧
      IsFoldPoint (fun t u => ⟪q' (t, unitChart e u) - q (t, unitChart e u), unitChart e u⟫)
        t₀ 0 := by
  have hγ : ∀ t, ContDiff ℝ ∞ (F t 0) := fun t => hF.comp (contDiff_prodMk_right t)
  have hD : ∀ t (x : ℝ × ℝ), HasFDerivAt (fun x : ℝ × ℝ => F t 0 x.2 - F t 0 x.1)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (F t 0) x.2) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (F t 0) x.1)) x := fun t x => by
    have h1 : ∀ s, HasFDerivAt (F t 0) _ s := fun s =>
      ((hγ t).differentiable (by simp) s).hasDerivAt.hasFDerivAt
    refine (((h1 _).comp x hasFDerivAt_snd).sub ((h1 _).comp x hasFDerivAt_fst)).congr_fderiv
      (ContinuousLinearMap.ext fun w => ?_)
    simp
  have hE := contDiff_unitChart he
  have hv : ∀ v, b * ⟪e 0, v⟫ = -⟪F t₀ 0 s - F t₀ 0 s', v⟫ := fun v => by
    rw [← real_inner_smul_left, ← hs, ← inner_neg_left, neg_sub]
  have hne : F t₀ 0 s ≠ F t₀ 0 s' := fun h1 => by
    rw [h1, sub_self] at hs
    exact smul_ne_zero hb.ne' (he.ne_zero 0) hs.symm
  have h1 : ⟪e 0, deriv (F t₀ 0) s⟫ = 0 := by
    refine (mul_eq_zero.1 ((hv _).trans (neg_eq_zero.2 ?_))).resolve_left hb.ne'
    exact congrArg Prod.fst h0
  have h1' : ⟪e 0, deriv (F t₀ 0) s'⟫ = 0 := by
    refine (mul_eq_zero.1 ((hv _).trans (neg_eq_zero.2 ?_))).resolve_left hb.ne'
    exact congrArg (fun x => x.2.1) h0
  have h2 : ⟪e 0, deriv (deriv (F t₀ 0)) s⟫ ≠ 0 := fun h2 => h.inner_ne_zero s s' hne h0 (by
    rw [← neg_eq_zero, ← hv, h2, mul_zero])
  have h2' : ⟪e 0, deriv (deriv (F t₀ 0)) s'⟫ ≠ 0 := fun h2 =>
    h.inner_ne_zero s' s hne.symm (chordMap_swap_eq_zero h0) (by
      rw [← neg_sub, inner_neg_left, ← hv, h2, mul_zero])
  obtain ⟨σ, hσ, hσ0, h3, h4⟩ := exists_isSheet_knot hF hP.continuous h.notMem (he.ne_zero 0) h1 h2
  obtain ⟨σ', hσ', hσ0', h3', h4'⟩ :=
    exists_isSheet_knot hF hP.continuous h.notMem (he.ne_zero 0) h1' h2'
  have hβ0 : (σ (t₀, unitChart e 0), σ' (t₀, unitChart e 0)) = (s, s') := by
    rw [unitChart_zero he, hσ0, hσ0']
  refine ⟨_, _, h4, h4', (isFoldPoint_inner_iff (D := fun t (x : ℝ × ℝ) => F t 0 x.2 - F t 0 x.1)
    (β := fun t u => (σ (t, unitChart e u), σ' (t, unitChart e u))) ?_ he hb ?_ ?_ ?_ ?_).2 ?_⟩
  · exact (hF.comp (contDiff_fst.prodMk contDiff_snd.snd)).sub
      (hF.comp (contDiff_fst.prodMk contDiff_snd.fst))
  · rw [hβ0, hs]
  · have h5 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => (y.1, unitChart e y.2) :=
      contDiff_fst.prodMk (hE.comp contDiff_snd)
    exact (hσ.comp h5).prodMk (hσ'.comp h5)
  · have h7 : Tendsto (fun y : ℝ × ℝ × ℝ => (y.1, unitChart e y.2)) (𝓝 (t₀, 0)) (𝓝 (t₀, e 0)) :=
      (continuous_fst.prodMk (hE.continuous.comp continuous_snd)).tendsto' _ _
        (by simp [unitChart_zero he])
    filter_upwards [h7.eventually h3, h7.eventually h3'] with y hy hy' w
    rw [real_inner_comm] at hy hy'
    refine (congrArg (fun v => ⟪v, unitChart e y.2⟫)
      (DFunLike.congr_fun (hD y.1 _).fderiv w)).trans ?_
    simp [inner_sub_left, inner_smul_left, hy, hy']
  · rw [hβ0]
    intro w hw
    have h5 : (fderiv ℝ fun x : ℝ × ℝ => ⟪F t₀ 0 x.2 - F t₀ 0 x.1, e 0⟫) = fun x =>
        ⟪e 0, deriv (F t₀ 0) x.2⟫ • ContinuousLinearMap.snd ℝ ℝ ℝ -
          ⟪e 0, deriv (F t₀ 0) x.1⟫ • ContinuousLinearMap.fst ℝ ℝ ℝ := funext fun x => by
      refine ((hD t₀ x).inner ℝ (hasFDerivAt_const (e 0) x)).fderiv.trans
        (ContinuousLinearMap.ext fun v => ?_)
      simp [inner_sub_left, inner_smul_left, real_inner_comm, mul_comm]
    have h6 : ∀ s, HasDerivAt (fun s => ⟪e 0, deriv (F t₀ 0) s⟫)
        ⟪e 0, deriv (deriv (F t₀ 0)) s⟫ s := fun s => by
      simpa using (hasDerivAt_const s (e 0)).inner ℝ
        (((hγ t₀).iterate_deriv 1).differentiable (by simp) s).hasDerivAt
    have k1 : HasFDerivAt (fun x : ℝ × ℝ => ⟪e 0, deriv (F t₀ 0) x.1⟫) _ (s, s') :=
      HasFDerivAt.comp (g := fun s => ⟪e 0, deriv (F t₀ 0) s⟫) (s, s') (h6 s).hasFDerivAt
        hasFDerivAt_fst
    have k2 : HasFDerivAt (fun x : ℝ × ℝ => ⟪e 0, deriv (F t₀ 0) x.2⟫) _ (s, s') :=
      HasFDerivAt.comp (g := fun s => ⟪e 0, deriv (F t₀ 0) s⟫) (s, s') (h6 s').hasFDerivAt
        hasFDerivAt_snd
    have h7 := (k2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)).sub
      (k1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ))
    have h8 := hw (1, 0)
    have h9 := hw (0, 1)
    rw [h5] at h8 h9
    replace h8 := (DFunLike.congr_fun (DFunLike.congr_fun h7.fderiv w) (1, 0)).symm.trans h8
    replace h9 := (DFunLike.congr_fun (DFunLike.congr_fun h7.fderiv w) (0, 1)).symm.trans h9
    simp [h2, h2'] at h8 h9
    exact Prod.ext h8 h9
  · rw [hβ0]
    exact h.isFoldPoint_chord hF hne h0

/-- **The sheets at a degenerate chord.** -/
theorem HasSimpleFolds.exists_isSheet (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀) (c : LinkChord (F t₀) (P t₀))
    (hc : ¬ c.IsNondegenerate) {e : Fin 3 → Space} (he : Orthonormal ℝ e) (hec : e 0 = c.start.2) :
    ∃ (ρ : ℝ) (q q' : ℝ × Space → Space),
      IsSheet (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ c.start ρ q ∧
      IsSheet (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ c.finish ρ q' ∧
      IsFoldPoint (fun t u => ⟪q' (t, unitChart e u) - q (t, unitChart e u), unitChart e u⟫)
        t₀ 0 := by
  have hn : c.start.2 ≠ 0 := hec ▸ he.ne_zero 0
  have hfin : c.finish.1 - c.start.1 = c.length • e 0 := by
    rw [hec]
    exact add_sub_cancel_left _ _
  have hfoot : ∀ {s ε : ℝ}, |ε| = 1 → ε • (F t₀ 0 s - P t₀) = c.length • e 0 →
      ⟪c.start.2, deriv (F t₀ 0) s⟫ = 0 → footHessian (F t₀) (P t₀) (F t₀ 0 s) = 0 →
        footMap (jet (F t₀ 0) s, P t₀) = 0 := fun {s ε} hε h1 h2 h3 => by
    have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
    have h4 : ε * ⟪F t₀ 0 s - P t₀, deriv (F t₀ 0) s⟫ = 0 := by
      rw [← real_inner_smul_left, h1, hec, real_inner_smul_left, h2, mul_zero]
    rw [footHessian, (deriv_parameter (F t₀) s).1, (deriv_parameter (F t₀) s).2] at h3
    exact Prod.ext ((mul_eq_zero.1 h4).resolve_left hε0) h3
  rw [LinkChord.IsNondegenerate] at hc
  by_cases hp : ∃ hp : c.IsPure, (c.toReebChord hp).hessian.det = 0
  · obtain ⟨hp, hdet⟩ := hp
    obtain ⟨s, hs, -, hs'⟩ := hp.1
    obtain ⟨s', hf, -, hf'⟩ := hp.2
    have h1 : F t₀ 0 s' - F t₀ 0 s = c.length • e 0 := by rw [hs, hf, ← hfin, LinkChord.finish]
    have h2 : ∀ v, ⟪c.start.2, v⟫ = 0 → ⟪F t₀ 0 s - F t₀ 0 s', v⟫ = 0 := fun v hv => by
      rw [← neg_sub, h1, inner_neg_left, real_inner_smul_left, hec, hv, mul_zero, neg_zero]
    obtain ⟨q, q', h3, h4, h5⟩ := exists_isSheet_pure hF hP h he c.length_pos h1
      (Prod.ext (h2 _ hs') (Prod.ext (h2 _ hf')
        (((c.toReebChord hp).det_hessian hs hf).symm.trans hdet)))
    obtain ⟨ρ, h3, h4⟩ := (h3.and h4).exists
    rw [hs, hec] at h3
    rw [hf, hec] at h4
    exact ⟨ρ, q, q', h3, h4, h5⟩
  by_cases ht : c.IsToKnot ∧ footHessian (F t₀) (P t₀) c.finish.1 = 0
  · obtain ⟨⟨hs, -⟩, s, hf, -, hf'⟩ := ht.1
    have h1 : (1 : ℝ) • (F t₀ 0 s - P t₀) = c.length • e 0 := by
      rw [one_smul, hf]
      exact (congrArg (c.finish.1 - ·) hs.symm).trans hfin
    obtain ⟨q, h2, h3⟩ := exists_isSheet_mixed hF hP h he abs_one c.length_pos h1
      (hfoot abs_one h1 hf' (hf ▸ ht.2))
    obtain ⟨ρ, h2, h4⟩ := (h2.and (isSheet_point hF hP h.notMem hn)).exists
    rw [hf, hec] at h2
    have h5 : (P t₀, c.start.2) = c.start := Prod.ext hs.symm rfl
    exact ⟨ρ, _, q, h5 ▸ h4, h2, by simpa only [one_smul] using h3⟩
  by_cases hf : c.IsFromKnot ∧ footHessian (F t₀) (P t₀) c.start.1 = 0
  · obtain ⟨⟨s, hs, -, hs'⟩, hq, -⟩ := hf.1
    have h0 : |(-1 : ℝ)| = 1 := by simp
    have h1 : (-1 : ℝ) • (F t₀ 0 s - P t₀) = c.length • e 0 := by
      rw [neg_one_smul, neg_sub, hs]
      exact (congrArg (· - c.start.1) hq.symm).trans hfin
    obtain ⟨q, h2, h3⟩ := exists_isSheet_mixed hF hP h he h0 c.length_pos h1
      (hfoot h0 h1 hs' (hs ▸ hf.2))
    obtain ⟨ρ, h2, h4⟩ := (h2.and (isSheet_point hF hP h.notMem hn)).exists
    rw [hs, hec] at h2
    have h5 : (P t₀, c.start.2) = c.finish := Prod.ext hq.symm rfl
    exact ⟨ρ, q, _, h2, h5 ▸ h4, by simpa only [neg_one_smul, neg_sub] using h3⟩
  push Not at hp ht hf
  exact absurd ⟨hp, ht, hf⟩ hc

end KnotContact

end
