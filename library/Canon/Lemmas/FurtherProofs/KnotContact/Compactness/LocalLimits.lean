/-
Curves of small energy that converge in the open half plane converge up to the real line.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GradientBound
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits
import Mathlib.Algebra.Order.Field.Pi

/-!
# Limits up to the real line

Curves that converge on the open half plane converge with all derivatives up to the real line
wherever their gradients are bounded, so wherever their energies are small.

## Main results

* `KnotContact.Compactness.IsFamily.tendstoSmoothlyOn_upperHalf`: bounded gradients.
* `KnotContact.Compactness.IsSetting.tendstoSmoothlyOn`: small energies.
* `KnotContact.Compactness.IsSetting.eventually_not_isBoundedCurve`: no puncture is lost.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : ℕ → Target}
  {T' : Target} {u : ℕ → ℂ → Phase} {w : ℂ → Phase} {D : Set ℂ}

/-- A part of the half plane lies in the closure of its points off the real line. -/
theorem inter_upperHalf_subset_closure (hD : IsOpen D) :
    D ∩ upperHalf ⊆ closure (D ∩ {z | 0 < z.im}) := fun z hz => by
  have h1 : z ∈ closure (interior upperHalf) := upperHalf_subset_closure hz.2
  rw [upperHalf, Complex.interior_setOfPred_le_im] at h1
  exact hD.inter_closure ⟨hz.1, h1⟩

/-- Convergence with all derivatives near each point. -/
theorem tendstoSmoothlyOn_of_forall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S D : Set E} {f : ℕ → E → F} {g : E → F}
    (h : ∀ x ∈ D ∩ S, ∃ U, IsOpen U ∧ x ∈ U ∧ TendstoSmoothlyOn S U f g) :
    TendstoSmoothlyOn S D f g := fun k => fun v hv x hx => by
  obtain ⟨U, hU, hxU, h1⟩ := h x hx
  obtain ⟨t, ht, h2⟩ := h1 k v hv x ⟨hxU, hx.2⟩
  refine ⟨t, ?_, h2⟩
  rw [inter_comm, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hxU))] at ht
  exact nhdsWithin_mono _ inter_subset_right ht

/-- A limit of curves up to the real line is the limit in the open half plane. -/
theorem eqOn_of_tendsto (hD : IsOpen D) {w' : ℂ → Phase} (hw : ContinuousOn w (D ∩ upperHalf))
    (hw' : ContinuousOn w' (D ∩ upperHalf))
    (hconv : ∀ z ∈ D, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z)))
    (hconv' : ∀ z ∈ D ∩ upperHalf, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => u (φ n) z) atTop (𝓝 (w' z))) :
    EqOn w' w (D ∩ upperHalf) :=
  EqOn.of_subset_closure (s := D ∩ {z | 0 < z.im}) (fun z hz => by
    obtain ⟨φ, hφ, h⟩ := hconv' z ⟨hz.1, le_of_lt (α := ℝ) hz.2⟩
    exact tendsto_nhds_unique h ((hconv z hz.1 hz.2).comp hφ.tendsto_atTop)) hw' hw
      (fun z hz => ⟨hz.1, le_of_lt (α := ℝ) hz.2⟩) (inter_upperHalf_subset_closure hD)

theorem IsFamily.tendstoLocallyUniformlyOn_ball (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hT : ∀ n, T n ∈ 𝒯) {x : ℂ} {r G : ℝ} (hx : x ∈ upperHalf) (hr : 0 < r)
    (hu : ∀ᶠ n in atTop, IsCurve (T n).acs L upperHalf (ball x r) (u n) ∧
      ∀ y ∈ ball x r ∩ upperHalf, gradientSize upperHalf (u n) y ≤ G)
    (hw : ContinuousOn w (ball x r ∩ upperHalf)) (hw' : MapsTo w (ball x r ∩ upperHalf) punctured)
    (hconv : ∀ z ∈ ball x r, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z))) :
    TendstoLocallyUniformlyOn u w atTop (ball x r ∩ upperHalf) := by
  obtain ⟨z₀, hz₀, hz₀'⟩ : (ball x r ∩ {z | 0 < z.im}).Nonempty :=
    closure_nonempty_iff.1 ⟨x, inter_upperHalf_subset_closure isOpen_ball ⟨mem_ball_self hr, hx⟩⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (isOpen_punctured.mem_nhds (hw' ⟨hz₀, le_of_lt (α := ℝ) hz₀'⟩))
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε y hy
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hy.1)
  refine ⟨closedBall y δ ∩ upperHalf, inter_mem (mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds y hδ)) (mem_of_superset self_mem_nhdsWithin inter_subset_right), ?_⟩
  by_contra hbad
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
  push Not at hφ'
  choose p hp hp' using hφ'
  have hball : ∀ z ∈ ball x r ∩ upperHalf, ∃ r' > 0, ball z r' ⊆ ball x r := fun z hz =>
    Metric.isOpen_iff.1 isOpen_ball z hz.1
  have hu' := hφ.tendsto_atTop.eventually hu
  obtain ⟨T', -, w', ψ, hψ, hw₂, -, hlim⟩ := h.exists_subseq_isCurve hL (Or.inr rfl)
    (isOpen_ball (x := x) (ε := r))
    (((convex_ball x r).inter (convex_halfSpace_im_ge 0)).isPreconnected) (fun n => hT (φ n))
    (u := fun n => u (φ n)) (fun z hz => by
      obtain ⟨r', hr', hsub⟩ := hball z hz
      exact ⟨r', hr', G, hu'.mono fun n hn => ⟨hn.1.mono isOpen_ball hsub, fun y hy =>
        hn.2 y ⟨hsub hy.1, hy.2⟩⟩⟩) ⟨hz₀, le_of_lt (α := ℝ) hz₀'⟩ (isCompact_closedBall (w z₀) ρ)
    hρ' (((hconv z₀ hz₀ hz₀').comp hφ.tendsto_atTop).eventually (closedBall_mem_nhds _ hρ))
  have heq := eqOn_of_tendsto isOpen_ball hw hw₂.contDiffOn.continuousOn hconv fun z hz =>
    ⟨φ ∘ ψ, hφ.comp hψ, hlim.tendstoLocallyUniformlyOn.tendsto_at hz⟩
  have hK : IsCompact (closedBall y δ ∩ upperHalf) :=
    (isCompact_closedBall _ _).inter_right isClosed_upperHalf
  have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hlim.tendstoLocallyUniformlyOn.mono (inter_subset_inter_left _ hδ'))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 h1 ε hε).exists
  have h2 := hn (p (ψ n)) (hp (ψ n))
  rw [heq ⟨hδ' (hp (ψ n)).1, (hp (ψ n)).2⟩] at h2
  exact (hp' (ψ n)).not_gt h2

/-- **Bounded gradients.**  Curves with locally bounded gradients that converge in the open half
plane converge with all derivatives up to the real line. -/
theorem IsFamily.tendstoSmoothlyOn_upperHalf (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hD : IsOpen D) (hT : ∀ n, T n ∈ 𝒯)
    (hu : ∀ x ∈ D ∩ upperHalf, ∃ r > 0, ∃ G : ℝ, ∀ᶠ n in atTop,
      IsCurve (T n).acs L upperHalf (ball x r) (u n) ∧
        ∀ y ∈ ball x r ∩ upperHalf, gradientSize upperHalf (u n) y ≤ G)
    (hw : ContinuousOn w (D ∩ upperHalf)) (hw' : MapsTo w (D ∩ upperHalf) punctured)
    (hconv : ∀ z ∈ D, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z))) :
    TendstoSmoothlyOn upperHalf D u w := by
  refine h.tendstoSmoothlyOn hL (Or.inr rfl) hD hT (fun x hx => ?_) hw hw' ?_
  · obtain ⟨r, hr, G, h1⟩ := hu x hx
    exact ⟨r, hr, h1.mono fun n hn => hn.1⟩
  · intro U hU x hx
    obtain ⟨r, hr, G, h1⟩ := hu x hx
    obtain ⟨r', hr', hD'⟩ := Metric.isOpen_iff.1 (hD.inter isOpen_ball) x ⟨hx.1, mem_ball_self hr⟩
    have hsub : ball x r' ∩ upperHalf ⊆ D ∩ upperHalf :=
      inter_subset_inter_left _ (hD'.trans inter_subset_left)
    obtain ⟨t, ht, h2⟩ := h.tendstoLocallyUniformlyOn_ball hL hT hx.2 hr' (G := G)
      (h1.mono fun n hn => ⟨hn.1.mono isOpen_ball (hD'.trans inter_subset_right), fun y hy =>
        hn.2 y ⟨(hD' hy.1).2, hy.2⟩⟩) (hw.mono hsub) (hw'.mono_left hsub)
      (fun z hz => hconv z (hD' hz).1) U hU x ⟨mem_ball_self hr', hx.2⟩
    refine ⟨t, ?_, h2⟩
    rw [inter_comm, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds x hr'))] at ht
    exact nhdsWithin_mono _ inter_subset_right ht

theorem IsSetting.exists_lt_abs_action (h : IsSetting 𝒯 L R V) :
    ∃ ℓ > 0, ∀ i, ℓ < |V.action i| := by
  have := h.finite
  simpa using Pi.exists_forall_pos_add_lt (x := fun _ : ι => (0 : ℝ)) (y := fun i => |V.action i|)
    fun i => abs_pos.2 (h.action_ne_zero i)

/-- **Small energies.**  Bounded curves that converge in the open half plane converge with all
derivatives up to the real line, if near the real line they have less energy than all cylinders. -/
theorem IsSetting.tendstoSmoothlyOn (h : IsSetting 𝒯 L R V) {ℓ E : ℝ} (hℓ : ∀ i, ℓ < |V.action i|)
    (hD : IsOpen D) (hT : ∀ n, T n ∈ 𝒯)
    (hu : ∀ x ∈ D ∩ upperHalf, ∃ r > 0,
      (∀ᶠ n in atTop, IsBoundedCurve (T n) L R upperHalf (ball x r) (u n)) ∧
        ((∀ᶠ n in atTop, (T n).energy upperHalf (ball x r) (u n) ≤ ENNReal.ofReal ℓ) ∨ 0 < x.im ∧
          ∀ᶠ n in atTop, (T n).energy upperHalf (ball x r) (u n) ≤ ENNReal.ofReal E))
    (hw : ContinuousOn w (D ∩ upperHalf)) (hw' : MapsTo w (D ∩ upperHalf) punctured)
    (hconv : ∀ z ∈ D, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z))) :
    TendstoSmoothlyOn upperHalf D u w := by
  obtain ⟨C, hC⟩ := h.exists_gradientSize_le (E := E) hℓ
  refine h.isFamily.tendstoSmoothlyOn_upperHalf h.isLagrangianCone hD hT (fun x hx => ?_) hw hw'
    hconv
  obtain ⟨r, hr, h1, h2⟩ := hu x hx
  obtain ⟨ρ, hρ, hρr, h3⟩ : ∃ ρ > 0, ρ ≤ r ∧ ∀ᶠ n in atTop,
      (T n).energy upperHalf (ball x r) (u n) ≤ ENNReal.ofReal ℓ ∨ ρ ≤ x.im ∧
        (T n).energy upperHalf (ball x r) (u n) ≤ ENNReal.ofReal E := by
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact ⟨r, hr, le_rfl, h2.mono fun n => Or.inl⟩
    · exact ⟨min r x.im, lt_min hr h2, min_le_left _ _, h3.mono fun n hn =>
        Or.inr ⟨min_le_right _ _, hn⟩⟩
  refine ⟨ρ / 2, half_pos hρ, C / (ρ / 2), ?_⟩
  filter_upwards [h1, h3] with n hn hn'
  have hsub : ball x (ρ / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  refine ⟨hn.toIsCurve.mono isOpen_ball hsub, fun y hy => ?_⟩
  have hsub' : ball y (ρ / 2) ⊆ ball x r := ball_subset_ball' (by
    have := mem_ball.1 hy.1
    linarith)
  have henergy : (T n).energy upperHalf (ball y (ρ / 2)) (u n) ≤
      (T n).energy upperHalf (ball x r) (u n) :=
    lintegral_mono_set (inter_subset_inter_left _ hsub')
  refine hC (T n) (hT n) (u n) y (ρ / 2) hy.2 (half_pos hρ) (hn.mono isOpen_ball hsub')
    (hn'.imp henergy.trans fun h' => ⟨?_, henergy.trans h'.2⟩)
  have h4 := (Complex.abs_im_le_norm (y - x)).trans (mem_ball_iff_norm.1 hy.1).le
  rw [Complex.sub_im, abs_le] at h4
  linarith [h4.1, h'.1]

/-- **No puncture is lost.**  If curves of small energy near a real point `x` converge, in the open
half plane, to a map that tends to a cylinder at `x`, then they are not defined at all points near
`x`. -/
theorem IsSetting.eventually_not_isBoundedCurve (h : IsSetting 𝒯 L R V) {ℓ : ℝ} (h0 : 0 ≤ ℓ)
    (hℓ : ∀ i, ℓ < |V.action i|) (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯) (hTT' : TendstoTarget T T')
    {x ρ : ℝ} (hρ : 0 < ρ) (hw : IsCurve T'.acs L upperHalf (ball (x : ℂ) ρ \ {(x : ℂ)}) w) {i : ι}
    (ha : Tendsto (T'.halfAction w x) (𝓝[>] 0) (𝓝 (V.action i)))
    (hconv : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z)))
    (hE : ∀ᶠ n in atTop, (T n).energy upperHalf (ball (x : ℂ) ρ) (u n) ≤ ENNReal.ofReal ℓ) :
    ∀ᶠ n in atTop, ¬IsBoundedCurve (T n) L R upperHalf (ball (x : ℂ) ρ) (u n) := by
  by_contra hcon
  obtain ⟨φ, hφ, hu⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  simp only [not_not] at hu
  have hE := hφ.tendsto_atTop.eventually hE
  have hlim : TendstoSmoothlyOn upperHalf (ball (x : ℂ) ρ \ {(x : ℂ)}) (fun n => u (φ n)) w := by
    refine h.tendstoSmoothlyOn (E := ℓ) hℓ hw.isOpen (fun n => hT (φ n)) (fun z hz => ?_)
      hw.contDiffOn.continuousOn hw.mapsTo fun z hz hz' =>
        (hconv z hz.1 hz').comp hφ.tendsto_atTop
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 isOpen_ball z hz.1.1
    exact ⟨r, hr, Eventually.of_forall fun n => (hu n).mono isOpen_ball hr',
      Or.inl (hE.mono fun n hn => (lintegral_mono_set (inter_subset_inter_left _ hr')).trans hn)⟩
  have key : ∀ r ∈ Ioo 0 ρ, T'.halfAction w x r ∈ Icc 0 ℓ := fun r hr => by
    have h1 : Tendsto (fun n => (T (φ n)).halfAction (u (φ n)) x r) atTop
        (𝓝 (T'.halfAction w x r)) := by
      refine hlim.tendsto_halfAction hw.contDiffOn hw.mapsTo (Eventually.of_forall fun n => ?_)
        hw.isOpen ⟨hTT'.1.comp hφ.tendsto_atTop, hTT'.2.comp hφ.tendsto_atTop⟩
        (h.isFamily.contDiffOn_weight _ hT')
        (fun n => h.isFamily.contDiffOn_weight _ (hT (φ n))) tendsto_const_nhds tendsto_const_nhds
        hr.1 fun z _ hz => ⟨mem_ball_iff_norm.2 (hz.trans_lt hr.2), fun hzx => ?_⟩
      · exact ⟨(hu n).contDiffOn.mono (inter_subset_inter_left _ sdiff_subset),
          (hu n).mapsTo.mono_left (inter_subset_inter_left _ sdiff_subset)⟩
      · rw [mem_singleton_iff.1 hzx, sub_self, norm_zero] at hz
        exact hr.1.ne hz
    refine isClosed_Icc.mem_of_tendsto h1 (hE.mono fun n hn => ?_)
    have h2 := h.isFamily.energy_eq h.isLagrangianCone (hT (φ n)) (hu n).toIsCurve (κ := Empty)
      (x := x) (p := fun _ => 0) (s := fun _ => 1) hr.1 (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) fun z hz => ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, iUnion_of_empty, sdiff_empty,
        sub_zero] at h2
      refine ⟨h2.1, (ENNReal.ofReal_le_ofReal_iff h0).1 (h2.2.symm.trans_le ?_)⟩
      exact (lintegral_mono_set (inter_subset_inter_left _ (ball_subset_ball hr.2.le))).trans hn
    · exact mem_ball_iff_norm.2 ((mem_closedBall_iff_norm.1 hz.1.1).trans_lt hr.2)
  have h1 := isClosed_Icc.mem_of_tendsto ha (mem_of_superset (Ioo_mem_nhdsGT hρ) key)
  have h2 := hℓ i
  rw [abs_of_nonneg h1.1] at h2
  exact h2.not_ge h1.2

end KnotContact.Compactness
