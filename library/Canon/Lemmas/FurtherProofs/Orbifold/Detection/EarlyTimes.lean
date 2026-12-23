/-
Hidden obstructions on ends which are constant at late times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.LateTimes

/-!
# Early times

An end which is constant at late times still moves shortly before the time one: there the critical
connection at its end is not critical for the smaller multiple of an oblique perturbation.  Simple
times are dense among the early times at which the end moves.  So the forms which cylinder functions
do not see are a constant multiple of the velocity up to the next time at which the end rests, and
they are zero at this time.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsHiddenOnEnds.exists_eq_zero_of_gradient_eq_zero`:
  **hidden obstructions vanish at some time** on an end which is constant at late times.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {φ : ℝ → ℝ} {ε : ℝ} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- A form of a path is zero if it is so in the mean. -/
private theorem path_eq_zero_iff (ha : F.IsConnectionPath a) {t : ℝ} :
    ha.isSmooth.path t = 0 ↔ a t = 0 :=
  ⟨fun h => funext fun x => DFunLike.congr_fun h x, fun h => DFunLike.ext _ _ fun x => congrFun h x⟩

/-- **Shortly before the time one** an end which is critical from then on has independent gradients
near each time at which it moves. -/
private theorem exists_frequently_independent (h : S.IsEndLine φ ε a b) (hε : ε * ε = 1)
    (hS : S.IsOblique) (hc : S.IsCritical (a ε)) :
    ∃ r ∈ Ico (1 / 2 : ℝ) 1, ∀ t, ε * t ∈ Ioo r 1 → pathVelocity a t ≠ 0 →
      ∃ᶠ s in 𝓝 t, LinearIndependent ℝ ![S.gradient (a s), S.toFun (a s)] := by
  have ha := h.isConnectionPath
  have h0 : ∀ᶠ s in 𝓝 ε, 1 / 4 < ε * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually_const_lt (by norm_num [hε])
  have h1 := hS.eventually_frequently ha hc (φ := fun s => φ (ε * s)) (l := 𝓝 ε)
    (fun η hη => ha.isSmooth.eventually_norm_sub_le ε hη)
    (h0.eventually_nhds.mono fun t ht => ht.mono fun s hs x => h.velocity_eq s x hs) (fun η hη => by
      have h2 := (S.isConnectionPath_gradient ha).isSmooth.eventually_norm_sub_le ε hη
      simpa only [(S.isCritical_iff.1 hc).2, sub_zero] using h2)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨max (1 / 2) (1 - δ), ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩,
    fun t ht => h2 ?_⟩
  have h3 : |ε| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, hε, one_pow]
  rw [Real.dist_eq, ← one_mul |t - ε|, ← h3, ← abs_mul, mul_sub, hε, abs_sub_lt_iff]
  constructor <;> linarith [ht.2, (le_max_right _ _).trans_lt ht.1]

omit [CompactSpace N] [T2Space N] in
/-- **An end moves shortly before the time one**, if it is critical then. -/
private theorem exists_velocity_ne_zero (h : S.IsEndLine φ ε a b) (hφ : IsEndCutoff φ)
    (hε : ε * ε = 1) (hS : S.IsOblique) (hc : S.IsCritical (a ε)) {r : ℝ}
    (hr : r ∈ Ico (1 / 2 : ℝ) 1) : ∃ t, ε * t ∈ Ioo r 1 ∧ pathVelocity a t ≠ 0 := by
  have ha := h.isConnectionPath
  by_contra! h1
  obtain ⟨m, hm⟩ := exists_between hr.2
  have hεm : ε * (ε * m) = m := by rw [← mul_assoc, hε, one_mul]
  -- the path is constant
  have h2 : a (ε * m) = a ε := funext fun x => by
    have hd (s : ℝ) : HasDerivAt (fun s => a s x) (pathVelocity a s x) s :=
      (MetricBundle.hasDerivAt_cylinder (ha.isSmooth.isDiffAt (s, x))).differentiableAt.hasDerivAt
    have hd' (u : ℝ) := (hd (ε * u)).scomp u ((hasDerivAt_id u).const_mul ε)
    have h3 := constant_of_has_deriv_right_zero (fun u _ => (hd' u).continuousAt.continuousWithinAt)
      (fun u hu => by
        have h4 := hd' u
        rw [h1 (ε * u) (by rw [← mul_assoc, hε, one_mul]; exact ⟨hm.1.trans_le hu.1, hu.2⟩),
          Pi.zero_apply, smul_zero] at h4
        exact h4.hasDerivWithinAt) 1 ⟨hm.2.le, le_rfl⟩
    exact h3.symm.trans (by simp)
  have h3 : S.toFun (a ε) = 0 := funext fun x => PiLp.ext fun i => by
    have h4 := congrFun (h1 (ε * m) (by rwa [hεm])) x
    rw [h.velocity_eq _ x (by rw [hεm]; linarith [hr.1, hm.1]), h2, hεm, Pi.zero_apply,
      neg_eq_zero] at h4
    have h5 : F.curvature (a ε) (i + 1) (i + 2) x + φ m • S.toFun (a ε) x i = 0 :=
      congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h4
    have h6 : φ m < 1 := hφ.eq_one 1 le_rfl ▸ hφ.strictMonoOn
      ⟨hr.1.trans hm.1.le, hm.2.le⟩ ⟨by norm_num, le_rfl⟩ hm.2
    have h7 : (1 - φ m) • S.toFun (a ε) x i = 0 := by
      rw [sub_smul, one_smul, ← sub_eq_zero.2 ((hc.2 i x).trans h5.symm)]
      abel
    exact (smul_eq_zero.1 h7).resolve_left (sub_pos.2 h6).ne'
  refine hS _ hc 0 (funext fun x => PiLp.ext fun i => ?_)
  have h4 := QuaternionBundle.covExtDeriv_smul (A := a ε) (hc.1.1.isDiffAt x) 0 (i + 1) (i + 2)
  have h5 := S.deriv_smul 0 hc.1 hc.1
  rw [zero_smul, zero_smul] at h4 h5
  simp [h3, h4, h5]

end Line

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {S : SliceTerm F} {κ : Type*} [Fintype κ] {φ : ℝ → ℝ}
  {ε : κ → ℝ} {a w : κ → ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {Γ : Set (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}

namespace SliceTerm.IsHiddenOnEnds

variable (h : S.IsHiddenOnEnds e A₀ φ ε a w b Γ)
include h

/-- **Simple times are dense** before the time one where the gradients are independent. -/
private theorem frequently_simple (hU : F.IsPart e A₀) {k : κ} {t : ℝ}
    (ht : ε k * t ∈ Ioo (1 / 2) 1) (hv : pathVelocity (a k) t ≠ 0)
    (hi : ∃ᶠ s in 𝓝 t, LinearIndependent ℝ ![S.gradient (a k s), S.toFun (a k s)]) :
    ∃ᶠ s in 𝓝 t, S.gradient (a k s) ≠ 0 ∧ ∀ l, ∀ r, 1 / 2 ≤ ε l * r → (l = k → r ≠ s) →
      ¬F.IsGaugeEquivalent (a k s) (a l r) := by
  have hφ := h.isEndCutoff
  have hk := h.sign_mul_self k
  have ha (l : κ) := (h.isEndLine l).isConnectionPath
  have hC := (h.countable_partners hU k).union (countable_iUnion fun l : κ =>
    hU.countable_meeting_neg (s := {s | 1 / 4 < ε k * s}) (s' := {s | 1 / 4 < ε l * s})
      (α := fun s => φ (ε k * s)) (γ := fun s => φ (ε l * s)) (ha k) (ha l)
      (fun s hs x => (h.isEndLine k).velocity_eq s x hs)
      (fun s hs x => (h.isEndLine l).velocity_eq s x hs) (h.eq_zero_of_covForm k))
  have h1 : ∃ᶠ s in 𝓝 t, s ∈ _ ∩ _ᶜ := mem_closure_iff_frequently.1 (closure_minimal
    ((hC.dense_compl ℝ).open_subset_closure_inter (h.isOpen_independent k)) isClosed_closure
      (mem_closure_iff_frequently.2 hi))
  have h2 : ∀ᶠ s in 𝓝 t, ε k * s ∈ Ioo (1 / 2) 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
  have h3 := (ha k).velocity.isSmooth.contDiff_path.continuous.continuousAt.eventually_ne
    ((path_eq_zero_iff (ha k).velocity).not.2 hv)
  refine (h1.and_eventually (h2.and h3)).mono ?_
  rintro s ⟨⟨hsW, hsC⟩, hs, hsv⟩
  replace hsv := (path_eq_zero_iff (ha k).velocity).not.1 hsv
  have hs4 : 1 / 4 < ε k * s := lt_trans (by norm_num) hs.1
  refine ⟨LinearIndependent.ne_zero 0 hsW, fun l r hr hne heq => hsC ?_⟩
  have hr4 : 1 / 4 < ε l * r := lt_of_lt_of_le (by norm_num) hr
  by_cases h1 : φ (ε k * s) = φ (ε l * r)
  · -- the two times are equal up to the sign
    have h2 : φ (ε k * s) < 1 := hφ.eq_one 1 le_rfl ▸
      hφ.strictMonoOn ⟨hs.1.le, hs.2.le⟩ ⟨by norm_num, le_rfl⟩ hs.2
    have h3 : ε l * r < 1 := not_le.1 fun h3 => h2.ne (h1.trans (hφ.eq_one _ h3))
    have h4 : ε k * s = ε l * r := hφ.strictMonoOn.injOn ⟨hs.1.le, hs.2.le⟩ ⟨hr, h3.le⟩ h1
    have hl := h.sign_mul_self l
    have h5 : l ≠ k := fun h5 => hne h5 (by
      subst h5
      linear_combination (s - r) * hl - ε l * h4)
    have h6 : ε l = -ε k := by
      have h7 : (ε l - ε k) * (ε l + ε k) = 0 := by linear_combination hl - hk
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h7).resolve_left fun h8 =>
        h5 (h.injective (sub_eq_zero.1 h8)))
    have h7 : r = -s := by
      rw [h6] at h4
      linear_combination ε k * h4 - (s + r) * hk
    subst h7
    exact .inr (mem_iUnion.2 ⟨l, hs4, hr4, h1, hsv, heq⟩)
  · exact .inl ⟨hs4, hsW, l, r, hr4, h1, heq⟩

/-- **Hidden obstructions vanish at some time** on an end which is constant at late times. -/
theorem exists_eq_zero_of_gradient_eq_zero (hU : F.IsPart e A₀) {k : κ} (hS : S.IsOblique) {t₀ : ℝ}
    (ht₀ : 1 ≤ ε k * t₀) (h0 : S.gradient (a k t₀) = 0) : ∃ t, 1 / 2 < ε k * t ∧ w k t = 0 := by
  have hφ := h.isEndCutoff
  have hE := h.sign_mul_self k
  have ha := (h.isEndLine k).isConnectionPath
  have hw := h.isConnectionPath k
  have hEt (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hE, one_mul]
  -- the end rests at the time one, but it moves shortly before
  have hc : S.IsCritical (a k (ε k)) := by
    rw [(h.isEndLine k).eq_of_gradient_eq_zero hφ.eq_one hE ht₀ h0 hE.ge]
    exact S.isCritical_iff.2 ⟨ha.isConnection t₀, congrFun h0⟩
  obtain ⟨δ, hδ, hi⟩ := exists_frequently_independent (h.isEndLine k) hE hS hc
  obtain ⟨t₁, ht₁, hv₁⟩ := exists_velocity_ne_zero (h.isEndLine k) hφ hE hS hc hδ
  let P : ℝ → SmoothSection F.forms := ha.velocity.isSmooth.path
  let Q : ℝ → SmoothSection F.forms := fun t => φ (ε k * t) • hw.isSmooth.path t
  have hP : ContDiff ℝ 1 P := ha.velocity.isSmooth.contDiff_path
  have hQ : ContDiff ℝ 1 Q := ((hφ.contDiff.of_le (by simp)).comp
    (contDiff_const.mul contDiff_id)).smul hw.isSmooth.contDiff_path
  have hPv {t : ℝ} : P t = 0 ↔ pathVelocity (a k) t = 0 := path_eq_zero_iff ha.velocity
  -- the next time at which it rests
  have hP1 : P (ε k * 1) = 0 := hPv.2 (funext fun x => by
    rw [(h.isEndLine k).velocity_eq _ x (by norm_num [hE]), mul_one, hE, hφ.eq_one 1 le_rfl,
      one_smul_gradient, (S.isCritical_iff.1 hc).2, Pi.zero_apply, neg_zero])
  obtain ⟨u, ⟨⟨hu₁, hu⟩, hPu : P (ε k * u) = 0⟩, hmin⟩ := (isCompact_Icc.inter_right (isClosed_eq
    (hP.continuous.comp (continuous_const.mul continuous_id)) continuous_const)).exists_isLeast
      (s := Icc (ε k * t₁) 1 ∩ {u | P (ε k * u) = 0}) ⟨1, ⟨ht₁.2.le, le_rfl⟩, hP1⟩
  replace hu₁ : ε k * t₁ < u := hu₁.lt_of_ne fun h1 => hv₁ (hPv.1 (by rwa [← h1, hEt] at hPu))
  let J : Set ℝ := LinearMap.mulLeft ℝ (ε k) ⁻¹' Ioo (ε k * t₁) u
  have hJ : IsOpen J := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  have hJt {t : ℝ} (ht : t ∈ J) : ε k * t ∈ Ioo δ 1 := ⟨ht₁.1.trans ht.1, ht.2.trans_le hu⟩
  have hJh {t : ℝ} (ht : t ∈ J) : 1 / 2 < ε k * t := hδ.1.trans_lt (hJt ht).1
  have hJP {t : ℝ} (ht : t ∈ J) : P t ≠ 0 := fun h1 => (hmin ⟨⟨ht.1.le, (hJt ht).2.le⟩, by
    rwa [mem_ofPred_eq, LinearMap.mulLeft_apply, hEt]⟩).not_gt ht.2
  have hJs {t : ℝ} (ht : t ∈ J) := (h.frequently_simple hU ⟨hJh ht, (hJt ht).2⟩
    (hPv.not.1 (hJP ht)) (hi t (hJt ht) (hPv.not.1 (hJP ht)))).and_eventually (hJ.mem_nhds ht)
  -- in between the form is a constant multiple of the velocity
  let r : ℝ → ℝ := fun t => ⟪P t, Q t⟫ / ⟪P t, P t⟫
  have hr {t : ℝ} (ht : t ∈ J) : ContDiffAt ℝ 1 r t :=
    (hP.inner ℝ hQ).contDiffAt.div (hP.inner ℝ hP).contDiffAt (inner_self_ne_zero.2 (hJP ht))
  have hQr {t : ℝ} (ht : t ∈ J) : Q t = r t • P t := by
    refine sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto ((hJs ht).mono ?_)
      (hQ.continuous.continuousAt.sub ((hr ht).continuousAt.smul hP.continuous.continuousAt)))
    rintro s ⟨⟨h1, h2⟩, hs⟩
    obtain ⟨c, hc⟩ := h.exists_smul_eq hU (hJh hs) h1 h2 (hPv.not.1 (hJP hs))
    have h3 : Q s = c • P s := DFunLike.ext _ _ fun x => congrFun hc x
    have h4 : r s = c := by
      simp only [r, h3, inner_smul_right]
      exact mul_div_cancel_right₀ _ (inner_self_ne_zero.2 (hJP hs))
    exact sub_eq_zero.2 (h3.trans (congrArg (· • P s) h4.symm))
  have hr' {t : ℝ} (ht : t ∈ J) : deriv r t = 0 := by
    refine isClosed_singleton.mem_of_frequently_of_tendsto ((hJs ht).mono ?_)
      ((ContDiffOn.continuousOn_deriv_of_isOpen (fun t ht => (hr ht).contDiffWithinAt) hJ
        le_rfl).continuousAt (hJ.mem_nhds ht))
    rintro s ⟨⟨h1, h2⟩, hs⟩
    exact h.deriv_eq_zero hU (hJh hs) h1 h2 (hr hs) (mem_of_superset (hJ.mem_nhds hs) fun t ht =>
      funext fun x => DFunLike.congr_fun (hQr ht) x)
  obtain ⟨c, hc⟩ := hJ.exists_is_const_of_deriv_eq_zero
    ((convex_Ioo _ _).linear_preimage (LinearMap.mulLeft ℝ (ε k))).isPreconnected
    (fun t ht => ((hr ht).differentiableAt one_ne_zero).differentiableWithinAt) fun t ht => hr' ht
  -- so the form is zero at the next time
  have h1 : ε k * u ∈ closure J := map_mem_closure (continuous_const.mul continuous_id)
    (s := Ioo (ε k * t₁) u) (by
      rw [closure_Ioo hu₁.ne]
      exact right_mem_Icc.2 hu₁.le) fun v hv => by
        rwa [mem_preimage, LinearMap.mulLeft_apply, hEt]
  have h2 : Q (ε k * u) = c • P (ε k * u) := closure_minimal (t := {t | Q t = c • P t})
    (fun t ht => (hQr ht).trans (by rw [hc t ht]))
    (isClosed_eq hQ.continuous (hP.continuous.const_smul c)) h1
  have h3 : 1 / 2 < u := (hδ.1.trans_lt ht₁.1).trans hu₁
  have h4 : 0 < φ u := hφ.eq_zero _ le_rfl ▸ hφ.strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨h3.le, hu⟩ h3
  rw [hPu, smul_zero] at h2
  refine ⟨ε k * u, by rwa [hEt], (path_eq_zero_iff hw).1 ((smul_eq_zero.1 h2).resolve_left ?_)⟩
  rw [hEt]
  exact h4.ne'

/-- **Hidden obstructions vanish at some time** on each end. -/
theorem exists_eq_zero (hU : F.IsPart e A₀) {k : κ} (hS : S.IsOblique) :
    ∃ t, 1 / 2 < ε k * t ∧ w k t = 0 := by
  by_cases h0 : ∃ t, 1 ≤ ε k * t ∧ S.gradient (a k t) = 0
  · obtain ⟨t, ht, h1⟩ := h0
    exact h.exists_eq_zero_of_gradient_eq_zero hU hS ht h1
  · push Not at h0
    exact h.exists_eq_zero_of_gradient_ne_zero hU hS h0

end SliceTerm.IsHiddenOnEnds

end FurtherProofs.Orbifold
