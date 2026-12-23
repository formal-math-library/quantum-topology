/-
Isomorphic spin-c structures for two metrics which agree on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Normal

/-!
# Isomorphisms on ends

Two four-manifolds have the same ends, and a diffeomorphism between them is the identity there.  An
isomorphism of spin-c structures along it, for other metrics, can be chosen to be a gauge
transformation on the ends which does not depend on the time.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat`: such isomorphisms.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.exists_isFlat`,
  `FurtherProofs.MonopoleKnot.SpincBundle.AgreesAlong.exists_isFlat`: their existence.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {K : Type*} [TopologicalSpace K]
  [ChartedSpace H₀ K] [IsManifold I₀ ∞ K] {T₀ : MetricFrame I₀ K 4}
  {S' : SpincBundle T'} {S : SpincBundle T} {S₀ : SpincBundle T₀} {j : OpenPartialHomeomorph M' M}
  {c : M' → Circle}

omit [FiniteDimensional ℝ E'] in
/-- A map to the circle which is smooth on the ends becomes constant in time far out if it is
multiplied by a smooth one. -/
private theorem exists_mul_eq {κ : Type*} {τ : M' → ℝ} {Φ : κ → T'.End (𝓡 3)} (h : IsEndSystem τ Φ)
    {c : M' → Circle} (hc : ∀ k, ∀ p ∈ (Φ k).map.source, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun q => (c ((Φ k).map q) : ℂ)) p) :
    ∃ f : M' → Circle, ContMDiff I' 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) ∧ ∀ k t y,
      1 ≤ (Φ k).sign * t → f ((Φ k).map (t, y)) * c ((Φ k).map (t, y)) =
        c ((Φ k).map ((Φ k).sign, y)) := by
  have : Inhabited Circle := ⟨1⟩
  let χ (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 3)
  let ρ (k : κ) (t : ℝ) : ℝ := t + χ ((Φ k).sign * t) * ((Φ k).sign - t)
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply fun k p =>
    c ((Φ k).map (ρ k p.1, p.2)) / c ((Φ k).map p)
  have hs {k : κ} {t : ℝ} (ht : 0 < (Φ k).sign * t) : 0 < (Φ k).sign * ρ k t := by
    have h1 : (Φ k).sign * ρ k t = (1 - χ ((Φ k).sign * t)) * ((Φ k).sign * t) +
        χ ((Φ k).sign * t) * ((Φ k).sign * (Φ k).sign) := by
      simp only [ρ]
      ring
    rw [h1, (Φ k).sign_mul_self]
    exact convex_Ioi (0 : ℝ) ht (mem_Ioi.2 one_pos) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
  refine ⟨fun x => if τ x < 1 / 2 then 1 else v x, fun x => ?_, fun k t y ht => ?_⟩
  · rcases lt_or_ge (τ x) (3 / 4) with hx | hx
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx]
        with y (hy : τ y < 3 / 4)
      split_ifs with h1
      · rfl
      · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := y) (by linarith)
        rw [h.apply_map k p hp] at hy
        have h2 : χ ((Φ k).sign * p.1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hv k p hp, show ρ k p.1 = p.1 by simp only [ρ, h2, zero_mul, add_zero], div_self',
          Circle.coe_one]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (by linarith)
      have hp' : (ρ k p.1, p.2) ∈ (Φ k).map.source :=
        ((Φ k).mem_source_map _).2 (hs (((Φ k).mem_source_map p).1 hp))
      have hρ : ContDiff ℝ ∞ (ρ k) := contDiff_id.add ((Real.smoothTransition.contDiff.comp
        (by fun_prop)).mul (contDiff_const.sub contDiff_id))
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun q : ℝ × (Φ k).Slice => (ρ k q.1, q.2)) p :=
        ((hρ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) p
      have h2 := (hc k _ hp').comp p h1
      have h3 := (contDiffAt_inv ℝ (c ((Φ k).map p)).coe_ne_zero (n := ∞)).comp_contMDiffAt
        (f := fun q => (c ((Φ k).map q) : ℂ)) (hc k p hp)
      have h4 := contDiff_mul.contDiffAt.comp_contMDiffAt (h2.prodMk_space h3)
      refine MetricBundle.isSmoothAt_trivial.1 (((Φ k).isIdentification.trivial.isSmoothAt_comp_iff
        hp).1 (MetricBundle.isSmoothAt_trivial.2 (h4.congr_of_eventuallyEq ?_)))
      rw [h.apply_map k p hp] at hx
      filter_upwards [(Φ k).map.open_source.mem_nhds hp, (isOpen_lt continuous_const
        (continuous_const.mul continuous_fst)).mem_nhds (show 1 / 2 < (Φ k).sign * p.1 by linarith)]
        with q hq (hq1 : 1 / 2 < (Φ k).sign * q.1)
      dsimp only [Function.comp]
      rw [h.apply_map k q hq, if_neg hq1.not_gt, hv k q hq, Circle.coe_div, div_eq_mul_inv]
  · have hp := ((Φ k).mem_source_map (t, y)).2 (one_pos.trans_le ht)
    have h1 : τ ((Φ k).map (t, y)) = (Φ k).sign * t := h.apply_map k _ hp
    have h2 : χ ((Φ k).sign * t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    dsimp only
    rw [if_neg (by linarith), hv k _ hp, div_mul_cancel,
      show ρ k t = (Φ k).sign by simp only [ρ, h2, one_mul, add_sub_cancel]]

/-- A spinor of length one on a piece of both manifolds, and its image under an isomorphism. -/
private theorem IsIso.exists_isSmoothAt {a' : OpenPartialHomeomorph K M'}
    {a : OpenPartialHomeomorph K M} (h : S'.IsIso S j fun x => c x)
    (ha' : S₀.plus.IsIdentification S'.plus a') (ha : S₀.plus.IsIdentification S.plus a) {p : K}
    (hp' : p ∈ a'.source) (hp : p ∈ a.source) (hj : (fun q => j (a' q)) =ᶠ[𝓝 p] a)
    (hjp : a' p ∈ j.source) : ∃ ψ : M → ℍ[ℝ], S.plus.IsSmoothAt ψ (a p) ∧ (∀ y, ‖ψ y‖ = 1) ∧
      S₀.plus.IsSmoothAt (fun q => ψ (a q)) p ∧
        S'.plus.IsSmoothAt (fun y => phase (c y) (ψ (j y))) (a' p) ∧
          ContMDiffAt I₀ 𝓘(ℝ, ℂ) ∞ (fun q => (c (a' q) : ℂ)) p := by
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T.index (a p)) (z := a p) 1
  have hψ := hψ _ (T.mem_source_index _)
  have h0 : j (a' p) = a p := hj.self_of_nhds
  have h1 : S₀.plus.IsSmoothAt (fun q => ψ (a q)) p := (ha.isSmoothAt_comp_iff hp).2 hψ
  have h2 := (h.isSmoothAt_iff ψ _ hjp).2 (h0.symm ▸ hψ)
  have h3 := ((ha'.isSmoothAt_comp_iff (f := fun y => phase (c y) (ψ (j y))) hp').2
    h2).congr_of_eventuallyEq (hj.mono fun q hq => congrArg (fun y => phase (c (a' q)) (ψ y))
      (Eq.symm hq))
  have hψ2 (y : M) : ‖ψ y‖ = 1 := (hψ1 y).trans norm_one
  refine ⟨ψ, hψ, hψ2, h1, h2, ?_⟩
  have h4 := SpincBundle.contMDiffAt_div (g' := 1) h3 (by simpa [phase_one] using h1)
    (.of_forall fun q => hψ2 _) (.of_forall fun _ => norm_one)
  simpa using h4

/-- **The difference of the connections** on such a piece. -/
private theorem IsGlobalIso.form_eq {a' : OpenPartialHomeomorph K M'} {θ}
    {a : OpenPartialHomeomorph K M} (h : S'.IsGlobalIso S j c θ)
    (ha' : S₀.plus.IsIdentification S'.plus a') (ha : S₀.plus.IsIdentification S.plus a) {p : K}
    (hp' : p ∈ a'.source) (hp : p ∈ a.source) (hj : (fun q => j (a' q)) =ᶠ[𝓝 p] a) :
    θ (a' p) = gaugeForm T₀ (fun q => c (a' q)) p := by
  obtain ⟨ψ, hψ, hψ1, h1, h2, h3⟩ := h.toIsIso.exists_isSmoothAt ha' ha hp' hp hj (h.mem_source _)
  have hd := h3.mdifferentiableAt (by simp)
  have h0 : j (a' p) = a p := hj.self_of_nhds
  refine PiLp.ext fun i => ?_
  have h4 := (ha'.deriv_comp hp' h2.isDiffAt i).symm.trans (MetricBundle.deriv_congr_of_eventuallyEq
    (hj.mono fun q hq => congrArg (fun y => phase (c (a' q)) (ψ y)) hq) i)
  rw [S₀.isParallelPairing_phase.deriv (MetricBundle.isDiffAt_trivial.2 hd) h1.isDiffAt,
    MetricBundle.deriv_trivial,
    frameDeriv_eq_gaugeForm_smul hd (.of_forall fun q => (c _).norm_coe),
    h.deriv_plus (h0 ▸ hψ.isDiffAt), h0, add_comm, ← ha.deriv_comp hp hψ.isDiffAt i, map_add,
    map_smul, map_smul, LinearMap.smul_apply, phase_mul, phase_comm] at h4
  refine smul_left_injective ℝ (norm_ne_zero_iff.1 ?_) (add_right_cancel h4)
  rw [norm_phase, norm_phase, hψ1, (c _).norm_coe, Complex.norm_I]
  norm_num

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₀] in
/-- A diffeomorphism which is an isometry between two pieces. -/
private theorem mfderiv_frame_of_eventuallyEq {a' : OpenPartialHomeomorph K M'}
    {a : OpenPartialHomeomorph K M} (ha' : T₀.IsIdentification T' a') (ha : T₀.IsIdentification T a)
    {p : K} (hp' : p ∈ a'.source) (hp : p ∈ a.source) (hj : (fun q => j (a' q)) =ᶠ[𝓝 p] a)
    (hd : MDifferentiableAt I' I j (a' p)) (i : Fin 4) :
    mfderiv I' I j (a' p) (T'.frame i (a' p)) = T.frame i (j (a' p)) := by
  rw [← ha'.mfderiv_frame i p hp', ← mfderiv_comp_apply p hd
    ((ha'.contMDiffAt hp').mdifferentiableAt (by simp))]
  have h1 : mfderiv I₀ I (j ∘ a') p = mfderiv I₀ I a p := hj.mfderiv_eq
  have h2 : j (a' p) = a p := hj.self_of_nhds
  rw [h1, h2]
  exact ha.mfderiv_frame i p hp

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}

/-- On the ends `W` and `W'`, which correspond, an isomorphism for other metrics is a gauge
transformation which does not depend on the time, from the time one on. -/
structure Transport.IsFlat (F : S'.Transport S) (W' : S'.Ends N ε) (W : S.Ends N ε)
    (η : ∀ k, (N k).Slice → Circle) : Prop where
  posDef (x : M) : (F.metric.toFun x).PosDef
  map_eq (k : κ) (p : ℝ × (N k).Slice) : 0 < ε k * p.1 → F.map (W'.map k p) = W.map k p
  eq_one (x : M) : 0 < W.time x → F.metric.toFun x = 1 ∧
    F.rotation.matrix x = 1 ∧ F.rotation.left x = 1 ∧ F.rotation.right x = 1
  contMDiff (k : κ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (η k y : ℂ)
  phase_eq (k : κ) (t : ℝ) (y : (N k).Slice) : 1 < ε k * t → F.phase (W'.map k (t, y)) = η k y
  form_eq (k : κ) (t : ℝ) (y : (N k).Slice) : 1 < ε k * t →
    F.form (W'.map k (t, y)) = gaugeForm (N k).metric.cylinder (fun q => η k q.2) (t, y)

/-- **The ends in another order.** -/
theorem Transport.IsFlat.reorder {F : S'.Transport S} {W' : S'.Ends N ε} {W : S.Ends N ε}
    {η : ∀ k, (N k).Slice → Circle} (h : F.IsFlat W' W η) {κ' : Type*} {N' : κ' → SliceDatum}
    {ε' : κ' → ℝ} {W₀' : S'.Ends N' ε'} {W₀ : S.Ends N' ε'} {f : κ' → κ}
    (h₁ : ∀ k, W₀'.toEnd k = W'.toEnd (f k)) (h₂ : ∀ k, W₀.toEnd k = W.toEnd (f k))
    (ht : W₀.time = W.time) {η' : ∀ k, (N' k).Slice → Circle} (hη : ∀ k, HEq (η' k) (η (f k))) :
    F.IsFlat W₀' W₀ η' := by
  obtain rfl : N' = fun k => N (f k) := funext fun k => congrArg (fun e : S.End => e.datum) (h₂ k)
  obtain rfl : ε' = fun k => ε (f k) := funext fun k => congrArg (fun e : S.End => e.sign) (h₂ k)
  obtain rfl : η' = fun k => η (f k) := funext fun k => eq_of_heq (hη k)
  have h3 (k) : W₀'.map k = W'.map (f k) := by simpa [Ends.toEnd] using h₁ k
  have h4 (k) : W₀.map k = W.map (f k) := by simpa [Ends.toEnd] using h₂ k
  refine ⟨h.posDef, fun k p hp => ?_, fun x hx => h.eq_one x (ht ▸ hx), fun k => h.contMDiff (f k),
    fun k t y ht => ?_, fun k t y ht => ?_⟩
  · rw [h3, h4]
    exact h.map_eq (f k) p hp
  · rw [h3]
    exact h.phase_eq (f k) t y ht
  · rw [h3]
    exact h.form_eq (f k) t y ht

/-- **Isomorphisms which are constant in time** on the ends. -/
theorem IsIso.exists_isFlat [BoundarylessManifold I M] [BoundarylessManifold I' M'] {G : T.Stretch}
    {A : SpinTurn M} (h : S'.IsIso ((S.stretch G).regauge A) j fun x => c x)
    (hG : ∀ x, (G.toFun x).PosDef) {W' : S'.Ends N ε} {W : S.Ends N ε} (hs : j.source = univ)
    (ht : j.target = univ) (hj : ∀ k p, 0 < ε k * p.1 → j (W'.map k p) = W.map k p)
    (h1 : ∀ x, 0 < W.time x → G.toFun x = 1 ∧ A.matrix x = 1 ∧ A.left x = 1 ∧ A.right x = 1)
    {η : ∀ k, (N k).Slice → Circle}
    (hη : ∀ k t y, 1 ≤ ε k * t → c (W'.map k (t, y)) = η k y) :
    ∃ F : S'.Transport S, F.map = j ∧ F.metric = G ∧ F.IsFlat W' W η := by
  obtain ⟨θ, hθ⟩ := h.exists_isGlobalIso hs ht
  have hD : IsOpen {x | 0 < W.time x} :=
    isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous
  have hA (k : κ) := (W.isIdentification_plus k).trans (isIdentification_stretch_regauge hD h1).1
  have hW {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : p ∈ (W'.map k).source ∧
      p ∈ ((W.map k).trans (.ofSet _ hD)).source ∧ (fun q => j (W'.map k q)) =ᶠ[𝓝 p] W.map k := by
    have h2 := (W.mem_source_map k p).2 hp
    refine ⟨(W'.mem_source_map k p).2 hp,
      ⟨h2, hp.trans_eq (W.isEndSystem.apply_map k p h2).symm⟩, ?_⟩
    filter_upwards [(W.map k).open_source.mem_nhds h2] with q hq
    exact hj k q ((W.mem_source_map k q).1 hq)
  have hη1 (k : κ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (η k y : ℂ) := fun y => by
    have h0 : 0 < ε k * ε k := (W'.sign_mul_self k).symm ▸ one_pos
    obtain ⟨h2, h3, h4⟩ := hW (p := (ε k, y)) h0
    obtain ⟨-, -, -, -, -, h5⟩ := h.exists_isSmoothAt (W'.isIdentification_plus k) (hA k) h2 h3 h4
      (hs ▸ mem_univ _)
    exact (h5.comp y (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
      (.of_forall fun z => congrArg Subtype.val (hη k (ε k) z (W'.sign_mul_self k).ge).symm)
  have hθ1 {k : κ} {p : ℝ × (N k).Slice} (hp : 1 < ε k * p.1) :
      θ (W'.map k p) = gaugeForm (N k).metric.cylinder (fun q => η k q.2) p := by
    obtain ⟨h2, h3, h4⟩ := hW (one_pos.trans hp)
    refine (hθ.form_eq (W'.isIdentification_plus k) (hA k) h2 h3 h4).trans (gaugeForm_congr ?_)
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hp]
      with q (hq : 1 < ε k * q.1)
    exact congrArg Subtype.val (hη k q.1 q.2 hq.le)
  refine ⟨{
    metric := G
    core := {x | W.time x ≤ 0}
    isCompact_core := W.isEndSystem.isCompact_le 0
    metric_eq_one := fun {x} hx => (h1 x (not_le.1 hx : 0 < W.time x)).1
    rotation := A
    map := j
    phase := c
    form := θ
    isGlobalIso := hθ
    exists_norm_form_le := ?_ }, rfl, rfl, hG, hj, h1, hη1, fun k t y ht => hη k t y ht.le,
      fun k t y ht => hθ1 ht⟩
  obtain ⟨B, hB⟩ := (W'.isEndSystem.isCompact_le 2).exists_bound_of_continuousOn
    hθ.isSmooth_form.continuous_norm.continuousOn
  refine ⟨B, fun x => ?_⟩
  rcases le_or_gt (W'.time x) 2 with hx | hx
  · exact (norm_norm _).ge.trans (hB x hx)
  obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq (two_pos.trans hx)
  have h2 : W'.time (W'.map k p) = ε k * p.1 := W'.isEndSystem.apply_map k p hp
  have h3 : ε k * (2 * ε k) = 2 := by rw [mul_left_comm, W'.sign_mul_self, mul_one]
  have h4 : θ (W'.map k p) = θ (W'.map k (2 * ε k, p.2)) := by
    rw [hθ1 (by linarith), hθ1 (p := (2 * ε k, p.2)) (by linarith)]
    refine PiLp.ext fun i => congrArg (fun z => ((η k p.2 : ℂ)⁻¹ * z).im) ?_
    have h5 := ((N k).metric.isIdentification_translate (2 * ε k - p.1)).frameDeriv_comp
      (mem_univ p) i (((hη1 k).comp contMDiff_snd).mdifferentiable (by simp) _)
    exact h5.trans (congrArg (frameDeriv (N k).metric.cylinder.frame i fun q => (η k q.2 : ℂ))
      (Prod.ext (add_sub_cancel _ _) rfl))
  rw [h4]
  refine (norm_norm _).ge.trans (hB _ ?_)
  exact ((W'.isEndSystem.apply_map k _ ((W'.mem_source_map k _).2
    (two_pos.trans_eq h3.symm))).trans h3).le

/-- **Isomorphisms along diffeomorphisms which are the identity on the ends** are gauge
transformations there, after a change. -/
theorem AgreesAlong.exists_isFlat [BoundarylessManifold I M] [BoundarylessManifold I' M']
    (h : S'.AgreesAlong S j) (W' : S'.Ends N ε) (W : S.Ends N ε)
    (hs : j.source = univ) (ht : j.target = univ)
    (hj : ∀ k p, 0 < ε k * p.1 → j (W'.map k p) = W.map k p) :
    ∃ (F : S'.Transport S) (η : ∀ k, (N k).Slice → Circle), F.map = j ∧ F.IsFlat W' W η := by
  obtain ⟨G, A, c, hG, hi, h1⟩ := h.exists_normal hs
  have hs' (x : M') : x ∈ j.source := hs ▸ mem_univ x
  have hjp {k : κ} {p : ℝ × (N k).Slice} (hp : p ∈ (W.map k).source) :
      (fun q => j (W'.map k q)) =ᶠ[𝓝 p] W.map k := by
    filter_upwards [(W.map k).open_source.mem_nhds hp] with q hq
    exact hj k q ((W.mem_source_map k q).1 hq)
  have hsW {k : κ} {p : ℝ × (N k).Slice} (hp : p ∈ (W.map k).source) : p ∈ (W'.map k).source :=
    (W'.mem_source_map k p).2 ((W.mem_source_map k p).1 hp)
  have hD : IsOpen {x | 0 < W.time x} :=
    isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous
  have hD1 (x : M) (hx : x ∈ {x | 0 < W.time x}) :
      G.toFun x = 1 ∧ A.matrix x = 1 ∧ A.left x = 1 ∧ A.right x = 1 := by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have h2 := h1 (W'.map k p) fun i => mfderiv_frame_of_eventuallyEq (W'.isIdentification k)
      (W.isIdentification k) (hsW hp) hp (hjp hp)
        ((hi.contMDiffAt (hs' _)).mdifferentiableAt (by simp)) i
    rwa [hj k p ((W.mem_source_map k p).1 hp)] at h2
  obtain ⟨f, hf, hfc⟩ := exists_mul_eq W'.isEndSystem (c := c) fun k p hp => by
    have h2 : p ∈ (W.map k).source := (W.mem_source_map k p).2 ((W'.mem_source_map k p).1 hp)
    have h3 : p ∈ ((W.map k).trans (.ofSet _ hD)).source := ⟨h2,
      ((W.mem_source_map k p).1 h2).trans_eq (W.isEndSystem.apply_map k p h2).symm⟩
    obtain ⟨-, -, -, -, -, h5⟩ := hi.exists_isSmoothAt (W'.isIdentification_plus k)
      ((W.isIdentification_plus k).trans (isIdentification_stretch_regauge hD hD1).1) hp h3 (hjp h2)
        (hs' _)
    exact h5
  have h2 : S'.IsIso ((S.stretch G).regauge A) j fun x => (f * c) x :=
    hi.mul (fun x _ => hf x) fun x _ => (f x).norm_coe
  obtain ⟨F, hF, -, hF'⟩ := h2.exists_isFlat hG hs ht hj hD1 hfc
  exact ⟨F, _, hF, hF'⟩

end FurtherProofs.MonopoleKnot.SpincBundle
