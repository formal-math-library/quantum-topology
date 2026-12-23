/-
Trajectories of the perturbed Chern-Simons flow of singular connections, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints
import Canon.Lemmas.FurtherProofs.SingularForms.Paths
import Canon.Lemmas.FurtherProofs.SingularForms.SectionOrders
import Canon.Lemmas.FurtherProofs.SingularForms.Volume

/-!
# Trajectories over the three-sphere as an orbifold

A trajectory of the perturbed Chern-Simons flow of singular connections converges exponentially to
connections at both ends.  Over the three-sphere as an orbifold, the trajectories are the gradient
lines of a slice term with exponential limits.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isFlowLine_toForm`: trajectories are gradient lines over the
  orbifold.
* `FurtherProofs.Orbifold.IsSphere.isFlowLine_ofForm`: gradient lines over the orbifold with
  exponential limits are trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open SingularInstanton Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (readForm readPair pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

private theorem readForm_sub {X : Type*} (R : Gram) (r : X → ℍ[ℝ]) (b b' : Form) (x : X) :
    readForm R r (b - b') x = readForm R r b x - readForm R r b' x :=
  PiLp.ext fun i => by simp [readForm, smul_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ α β : Form} {A : ℝ → Form} {f : Form → ℝ} {R : Gram} {r : X → ℍ[ℝ]} {x : X}
  [MeasurableSpace E] [BorelSpace E]

/-- The velocity of a trajectory over the complement. -/
theorem hasDerivAt_toForm (h : IsSphere V G A₀ R F r) (hA : IsFlowLine V G A₀ f α β A) (t : ℝ)
    (hx : r x ∈ V) : HasDerivAt (fun s => toForm V R r F (A s - A₀) x)
      (readForm R r (fun a q => deriv (fun s => A s a q) t) x) t := by
  have hn : ‖r x‖⁻¹ • r x = r x := by rw [h.norm_eq_one, inv_one, one_smul]
  have h1 (a : Fin 3) : HasDerivAt (fun s => A s a (r x)) (deriv (fun s => A s a (r x)) t) t := by
    have h2 := ((hA.2.1 a).contDiffAt (x := (t, r x)) ((h.isReading.isOpen.preimage
      continuous_snd).mem_nhds (by simpa only [mem_preimage, mem_ofPred_eq, hn] using hx)))
    have h3 := DifferentiableAt.comp (f := fun s : ℝ => (s, r x)) t (h2.differentiableAt (by simp))
      (differentiableAt_id.prodMk (differentiableAt_const (r x)))
    simp only [Function.comp_def, hn] at h3
    exact h3.hasDerivAt
  simp only [toForm_apply _ hx]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum fun a _ =>
      ((h1 a).sub_const (A₀ a (r x))).const_smul (R (r x) i a))

/-- The norm of a one-form over the complement. -/
theorem norm_readForm (h : IsSphere V G A₀ R F r) (b : Form) (hx : r x ∈ V) :
    ‖readForm R r b x‖ = pairNorm G (0, b) (r x) := by
  have h1 := h.isReading.norm_readPair (0, b) (y := lift x) (by
    rwa [Function.comp_apply, proj_lift])
  simp only [readPair, readForm, Function.comp_apply, proj_lift] at h1
  rw [← h1]
  exact (WithLp.norm_toLp_snd 2 _ _ _).symm

variable [I.Boundaryless]

/-- Bounds of one-forms over the complement hold everywhere. -/
theorem norm_le_of_forall (h : IsSphere V G A₀ R F r) {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) {K : ℝ} (e : ∀ x, r x ∈ V → ‖a x‖ ≤ K) (x : X) : ‖a x‖ ≤ K := by
  have h1 : IsClosed {y : Cover I X | ‖a (proj y)‖ ≤ K} :=
    isClosed_le (InstantonKnot.MetricBundle.IsSmooth.continuous_norm ha) continuous_const
  have h2 := h1.closure_subset_iff.2 (fun y hy => e (proj y) (not_not.1 hy))
    (h.isThin.dense_compl (lift x))
  rwa [mem_ofPred_eq, proj_lift] at h2

variable [CompactSpace (Cover I X)]

/-- The difference of two connections of the configuration space. -/
theorem isOrbifoldSmooth_sub (h : IsSphere V G A₀ R F r)
    (hα : α ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀) :
    IsOrbifoldSmooth V G A₀ (0, α - β) := by
  refine h.isOrbifoldSmooth_of_isSmooth (f := fun x => WithLp.toLp 2 (0,
    toForm V R r F (α - A₀) x - toForm V R r F (β - A₀) x)) (MetricBundle.isSmooth_prod.2
      ⟨MetricBundle.isSmooth_zero, (h.isConnection_toForm hα).1.sub (h.isConnection_toForm hβ).1⟩)
    hα.1 (fun i => ?_) (fun q hq => ⟨rfl, fun i => ?_⟩) fun x hx => ?_
  · refine ((hα.2.1 i).sub (hβ.2.1 i)).congr fun q _ => ?_
    exact (sub_sub_sub_cancel_right _ _ _).symm
  · have h1 : (α i q - A₀ i q).re = 0 := (hα.2.2.1 q hq).2 i
    have h2 : (β i q - A₀ i q).re = 0 := (hβ.2.2.1 q hq).2 i
    change (α i q - β i q).re = 0
    rw [← sub_sub_sub_cancel_right _ _ (A₀ i q), Quaternion.re_sub, h1, h2, sub_zero]
  · rw [toForm_apply _ hx, toForm_apply _ hx]
    rw [← readForm_sub, sub_sub_sub_cancel_right]
    rfl

/-- The connections of a path with an exponential limit are bounded with all derivatives. -/
theorem exists_pairNorm_le (h : IsSphere V G A₀ R F r) {s : Set ℝ}
    (hα : α ∈ configurationSpace V G A₀) (hA : ∀ t, A t ∈ configurationSpace V G A₀)
    (he : IsExpSmall V G A₀ s fun t => (0, A t - α)) (j l : ℕ) : ∃ C : ℝ, ∀ t ∈ s, ∀ q ∈ V,
      pairNorm G ((extendedHessian G A₀)^[l] (timeDeriv^[j] (fun t => (0, A t - A₀)) t)) q ≤ C := by
  obtain ⟨δ, hδ, hC⟩ := he
  have hexp (t : ℝ) : Real.exp (-δ * |t|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  have hle {C c e : ℝ} (h1 : c ≤ C * e) (h0 : 0 ≤ e) (he : e ≤ 1) : c ≤ |C| :=
    h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h0).trans
      (mul_le_of_le_one_right (abs_nonneg C) he))
  cases j with
  | zero =>
    choose C hC using hC 0
    have := (show Function.Surjective (proj : Cover I X → X) from fun x =>
      ⟨lift x, proj_lift x⟩).compactSpace continuous_proj
    let K : ℝ≥0 := ∑ i ∈ Finset.range (l + 4), ‖C i‖₊
    have hK {t : ℝ} (ht : t ∈ s) : HasHessianBound V G A₀ (l + 3) K (0, A t - α) :=
      fun i hi q hq => (hle (hC i t ht q hq) (Real.exp_nonneg _) (hexp t)).trans (by
        have h1 := Finset.single_le_sum (f := fun i => ‖C i‖₊) (fun _ _ => zero_le)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
        exact_mod_cast h1)
    obtain ⟨C₁, h1⟩ := h.exists_orderSize_toSection_le l
    obtain ⟨C₂, h2⟩ := h.exists_hasHessianBound l
    obtain ⟨K', hK'⟩ := (h.isSmooth_toSection hα).exists_orderSize_le_of_isCompact isCompact_univ l
    refine ⟨C₂ * (C₁ * K + K'), fun t ht q hq => ?_⟩
    have hs := h.isOrbifoldSmooth_sub (hA t) hα
    refine h2 (fun x => toSection V R r F (0, A t - α) x + toSection V R r F (0, α - A₀) x)
      ((h.isSmooth_toSection hs).add (h.isSmooth_toSection hα)) (0, A t - A₀) (hA t).1 (hA t).2.1
      (fun x hx => ?_) (C₁ * K + K') (fun x => ?_) l le_rfl q hq
    · rw [toSection_apply _ hx, toSection_apply _ hx]
      refine WithLp.ofLp_injective 2 (Prod.ext (add_zero _) ?_)
      change readForm R r (A t - α) x + readForm R r (α - A₀) x = readForm R r (A t - A₀) x
      simp only [readForm_sub, sub_add_sub_cancel]
    · refine (MetricBundle.orderSize_add_le l (h.isSmooth_toSection hs) (h.isSmooth_toSection hα)
        x).trans ?_
      exact_mod_cast add_le_add (h1 _ hs K (hK ht) x) (hK' x trivial)
  | succ j =>
    obtain ⟨C, hC⟩ := hC (j + 1) l
    have h1 : timeDeriv (fun t => (0, A t - A₀)) = timeDeriv fun t => (0, A t - α) :=
      funext fun t => Prod.ext rfl (funext fun i => funext fun q =>
        (deriv_sub_const _).trans (deriv_sub_const _).symm)
    refine ⟨|C|, fun t ht q hq => ?_⟩
    rw [Function.iterate_succ_apply, h1, ← Function.iterate_succ_apply]
    exact hle (hC t ht q hq) (Real.exp_nonneg _) (hexp t)

/-- The path of a trajectory is smooth. -/
theorem isConnectionPath_toForm (h : IsSphere V G A₀ R F r) (hα : α ∈ configurationSpace V G A₀)
    (hβ : β ∈ configurationSpace V G A₀) (hA : IsFlowLine V G A₀ f α β A) :
    F.IsConnectionPath fun t => toForm V R r F (A t - A₀) := by
  refine ⟨?_, fun t => (h.isConnection_toForm (hA.2.2.1 t)).2⟩
  have h1 := (isSmooth_cylinder_toSection (u := fun t => (0, A t - A₀)) (w := fun _ => 1)
    contDiffOn_const (fun i => ?_) h (fun _ => zero_le_one) (fun _ => ⟨1, fun _ _ => le_rfl⟩)
    fun j l => ?_).1
  · exact (MetricBundle.isSmooth_prod.1 ((MetricBundle.isParallel_cylinder_prod _ _).isSmooth h1)).2
  · exact (hA.2.1 i).sub (ContDiffOn.comp (g := fun q => A₀ i (‖q‖⁻¹ • q)) (h.smoothOn i)
      contDiffOn_snd fun _ hp => hp)
  · obtain ⟨C, hC⟩ := h.exists_pairNorm_le hα hA.2.2.1 hA.2.2.2.1 j l
    obtain ⟨C', hC'⟩ := h.exists_pairNorm_le hβ hA.2.2.1 hA.2.2.2.2 j l
    refine ⟨max C C', fun t q hq => ?_⟩
    rw [mul_one]
    rcases le_total t 0 with ht | ht
    exacts [(hC t ht q hq).trans (le_max_left _ _), (hC' t ht q hq).trans (le_max_right _ _)]

/-- The limits of a trajectory. -/
theorem tendsto_toForm (h : IsSphere V G A₀ R F r) (hα : α ∈ configurationSpace V G A₀)
    (hA : ∀ t, A t ∈ configurationSpace V G A₀) {s : Set ℝ} {l : Filter ℝ} (hs : s ∈ l)
    (hl : Tendsto (fun t => |t|) l atTop) (he : IsExpSmall V G A₀ s fun t => (0, A t - α)) (x : X) :
    Tendsto (fun t => toForm V R r F (A t - A₀) x) l (𝓝 (toForm V R r F (α - A₀) x)) := by
  obtain ⟨δ, hδ, hC⟩ := he
  obtain ⟨C, hC⟩ := hC 0 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (Filter.mem_of_superset hs fun t ht =>
    h.norm_le_of_forall ((h.isConnection_toForm (hA t)).1.sub (h.isConnection_toForm hα).1)
      (K := C * Real.exp (-δ * |t|)) (fun y hy => ?_) x) ?_
  · rw [toForm_apply _ hy, toForm_apply _ hy, ← readForm_sub, sub_sub_sub_cancel_right,
      h.norm_readForm _ hy]
    exact hC t ht _ hy
  · simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hl.const_mul_atTop hδ))).const_mul C

/-- **Trajectories are gradient lines** over the orbifold, with exponential limits. -/
theorem isFlowLine_toForm [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}
    (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hα : α ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀)
    (hA : IsFlowLine V G A₀ f α β A) :
    S.IsFlowLine univ (fun t => toForm V R r F (A t - A₀)) ∧
      (∃ δ > 0, ∃ C, ∀ t x,
        ‖deriv (fun s => toForm V R r F (A s - A₀) x) t‖ ≤ C * Real.exp (-δ * |t|)) ∧
      ∀ x, Tendsto (fun t => toForm V R r F (A t - A₀) x) atBot (𝓝 (toForm V R r F (α - A₀) x)) ∧
        Tendsto (fun t => toForm V R r F (A t - A₀) x) atTop (𝓝 (toForm V R r F (β - A₀) x)) := by
  have hpath := h.isConnectionPath_toForm hα hβ hA
  have hconn (t : ℝ) := h.isConnection_toForm (hA.2.2.1 t)
  have hvel (t : ℝ) : pathVelocity (fun t => toForm V R r F (A t - A₀)) t =
      -S.gradient (toForm V R r F (A t - A₀)) := by
    refine h.form_eq_of_eqOn (hpath.velocity.isConnection t).1
      (S.isConnection_gradient (hconn t)).neg.1 fun x hx => ?_
    rw [Pi.neg_apply, h.gradient_toForm hS (hA.2.2.1 t) hx]
    refine (h.hasDerivAt_toForm hA t hx).deriv.trans (PiLp.ext fun i => ?_)
    have h1 (c : Fin 3) : deriv (fun s => A s c (r x)) t = -starTwo G (fun a q =>
        curvatureForm (A t) a q + variation V f (A t) a q) c (r x) := by
      have h2 (d : Fin 3) := eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans
        (hA.1 t d (r x) hx))
      rw [← h.starTwo_starOne (fun c q => deriv (fun s => A s c q) t) hx c]
      simp only [starTwo, h2, smul_neg, Finset.sum_neg_distrib]
    simp [readForm, h1]
  refine ⟨⟨hpath, fun t _ x => ?_⟩, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [← Pi.neg_apply, ← hvel]
    exact (MetricBundle.hasDerivAt_cylinder
      (hpath.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt
  · obtain ⟨δ, hδ, hC⟩ := hA.2.2.2.1
    obtain ⟨C, hC⟩ := hC 1 0
    obtain ⟨δ', hδ', hC'⟩ := hA.2.2.2.2
    obtain ⟨C', hC'⟩ := hC' 1 0
    have h1 (α : Form) (t : ℝ) : timeDeriv (fun t => (0, A t - α)) t =
        (0, fun a q => deriv (fun s => A s a q) t) :=
      Prod.ext (funext fun _ => deriv_const _ _) (funext fun _ => funext fun _ => deriv_sub_const _)
    have h2 {C c C₀ δ δ₀ t : ℝ} (hc : c ≤ C * Real.exp (-δ * |t|)) (hC : |C| ≤ C₀) (hδ : δ₀ ≤ δ) :
        c ≤ C₀ * Real.exp (-δ₀ * |t|) :=
      hc.trans (mul_le_mul ((le_abs_self C).trans hC) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (neg_le_neg hδ) (abs_nonneg t))) (Real.exp_nonneg _) ((abs_nonneg C).trans hC))
    refine ⟨min δ δ', lt_min hδ hδ', max |C| |C'|, fun t => h.norm_le_of_forall
      (hpath.velocity.isConnection t).1 fun x hx => ?_⟩
    rw [show pathVelocity (fun t => toForm V R r F (A t - A₀)) t x = _ from
      (h.hasDerivAt_toForm hA t hx).deriv, h.norm_readForm _ hx]
    rcases le_total t 0 with ht | ht
    · rw [← h1 α]
      exact h2 (hC t ht _ hx) (le_max_left _ _) (min_le_left _ _)
    · rw [← h1 β]
      exact h2 (hC' t ht _ hx) (le_max_right _ _) (min_le_right _ _)
  · exact h.tendsto_toForm hα hA.2.2.1 (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hA.2.2.2.1 x
  · exact h.tendsto_toForm hβ hA.2.2.1 (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA.2.2.2.2 x

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace (Cover I X)] in
/-- One-forms on a cylinder as pairs without function. -/
private theorem isSmooth_toLp {b : ℝ × X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : F.forms.cylinder.IsSmooth b) :
    (F.prod F.forms).cylinder.IsSmooth (fun p => WithLp.toLp 2 ((0 : ℍ[ℝ]), b p)) ∧
      ∀ m p, (F.prod F.forms).cylinder.orderSize m (fun p => WithLp.toLp 2 ((0 : ℍ[ℝ]), b p)) p ≤
        F.forms.cylinder.orderSize m b p := by
  have h1 : IsParallel F.forms.cylinder (F.cylinder.prod F.forms.cylinder)
      ((WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).symm.toLinearMap ∘ₗ
        (0 : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]).prod .id) :=
    InstantonKnot.IsParallel.toLp_prod ⟨fun _ _ => map_zero _, fun _ _ _ => map_zero _⟩
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h2 := IsParallel.symm (L := .refl ℝ _)
    (MetricBundle.isParallel_cylinder_prod F.toMetricBundle F.forms)
  refine ⟨h2.isSmooth (h1.isSmooth hb), fun m p => (h2.orderSize_le (fun _ => le_rfl) m
    (h1.isSmooth hb) p).trans (h1.orderSize_le (fun v => ?_) m hb p)⟩
  exact (WithLp.norm_toLp_snd 2 _ _ _).le

omit [TopologicalSpace X] [OrbifoldSpace I X] in
private theorem ofSection_toLp (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    ofSection V R r (fun x => WithLp.toLp 2 (0, a x)) = (0, ofForm V R r a) := by
  refine Prod.ext ?_ rfl
  change V.indicator (Function.extend r (fun _ => 0) 0) = 0
  rw [show Function.extend r (fun _ : X => (0 : ℍ[ℝ])) 0 = 0 from Function.extend_const r 0,
    indicator_zero']

/-- A path of connections with exponential limits is exponentially small at its ends. -/
theorem isExpSmall_ofForm (h : IsSphere V G A₀ R F r) {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : F.IsConnection α)
    (hβ : F.IsConnection β) {s s' : Set ℝ} (hs : ∀ t, t ∈ s ∨ t ∈ s')
    (hl : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, p.1 ∈ s →
      F.forms.cylinder.orderSize m (fun p => a p.1 p.2 - α p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|)))
    (hr : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, p.1 ∈ s' →
      F.forms.cylinder.orderSize m (fun p => a p.1 p.2 - β p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|))) :
    IsExpSmall V G A₀ s fun t => (0, A₀ + ofForm V R r (a t) - (A₀ + ofForm V R r α)) := by
  classical
  have := (show Function.Surjective (proj : Cover I X → X) from fun x =>
    ⟨lift x, proj_lift x⟩).compactSpace continuous_proj
  obtain ⟨δ, hδ, hl⟩ := hl
  obtain ⟨δ', hδ', hr⟩ := hr
  have hexp (t : ℝ) : ENNReal.ofReal (Real.exp (-δ' * |t|)) ≤ 1 := ENNReal.ofReal_le_one.2
    (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
  have hb := ha.isSmooth.sub hα.path.isSmooth
  have hform (t : ℝ) : ((0 : ℍ[ℝ] → ℍ[ℝ]), A₀ + ofForm V R r (a t) - (A₀ + ofForm V R r α)) =
      ofSection V R r fun x => WithLp.toLp 2 (0, a t x - α x) := by
    rw [ofSection_toLp, add_sub_add_left_eq_sub]
    refine Prod.ext rfl (funext fun i => funext fun q => ?_)
    by_cases hq : q ∈ V
    · obtain ⟨x, rfl⟩ := h.subset_range hq
      change ofForm V R r (a t) i (r x) - ofForm V R r α i (r x) = _
      simp [h.ofForm_apply i hq, smul_sub]
    · change ofForm V R r (a t) i q - ofForm V R r α i q = _
      simp [ofForm, indicator_of_notMem hq]
  let w (t : ℝ) : ℝ := if t ∈ s then Real.exp (-δ * |t|) else 1
  have hw (t : ℝ) : 0 ≤ w t := by
    dsimp only [w]
    split_ifs
    exacts [Real.exp_nonneg _, zero_le_one]
  have hbound (m : ℕ) : ∃ C : ℝ≥0, ∀ p : ℝ × X, (F.prod F.forms).cylinder.orderSize m
      (fun p => WithLp.toLp 2 ((0 : ℍ[ℝ]), a p.1 p.2 - α p.2)) p ≤ C * ENNReal.ofReal (w p.1) := by
    obtain ⟨C₁, h1⟩ := hl m
    obtain ⟨C₂, h2⟩ := hr m
    obtain ⟨K, hK⟩ := (hβ.sub hα).1.exists_orderSize_le_of_isCompact isCompact_univ m
    refine ⟨C₁ + (C₂ + K), fun p => ((isSmooth_toLp hb).2 m p).trans ?_⟩
    dsimp only [w]
    split_ifs with hp
    · exact (h1 p hp).trans (mul_le_mul_left (by exact_mod_cast le_self_add) _)
    · have h3 := MetricBundle.orderSize_add_le m (ha.isSmooth.sub hβ.path.isSmooth)
        (hβ.sub hα).path.isSmooth p
      have h4 := F.forms.orderSize_cylinder m (hβ.sub hα).1 p
      simp only [Pi.sub_apply, sub_add_sub_cancel] at h3 h4
      rw [h4] at h3
      have h5 : F.forms.cylinder.orderSize m (fun p => a p.1 p.2 - β p.2) p ≤ C₂ :=
        (h2 p ((hs p.1).resolve_left hp)).trans (mul_le_of_le_one_right' (hexp _))
      rw [ENNReal.ofReal_one, mul_one]
      refine h3.trans ((add_le_add h5 (hK p.2 trivial)).trans ?_)
      exact_mod_cast le_add_self
  refine ⟨δ, hδ, fun j l => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_pairNorm_ofSection_le
    (v := fun t x => WithLp.toLp 2 (0, a t x - α x)) (isSmooth_toLp hb).1 hw hbound j l
  refine ⟨C, fun t ht q hq => ?_⟩
  simp only [hform]
  simpa only [w, if_pos ht] using hC t q hq

/-- **Gradient lines over the orbifold** with exponential limits are trajectories. -/
theorem isFlowLine_ofForm [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}
    (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : S.IsFlowLine univ a)
    {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : F.IsConnection α) (hβ : F.IsConnection β)
    (hl : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, p.1 ≤ 0 →
      F.forms.cylinder.orderSize m (fun p => a p.1 p.2 - α p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|)))
    (hr : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, 0 ≤ p.1 →
      F.forms.cylinder.orderSize m (fun p => a p.1 p.2 - β p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|))) :
    IsFlowLine V G A₀ f (A₀ + ofForm V R r α) (A₀ + ofForm V R r β)
      fun t => A₀ + ofForm V R r (a t) := by
  have hc (t : ℝ) := ha.isConnectionPath.isConnection t
  refine ⟨fun t i q hq => ?_, fun i => ?_, fun t => h.add_ofForm_mem (hc t),
    h.isExpSmall_ofForm ha.isConnectionPath hα hβ (fun t => le_total t 0) hl hr,
    h.isExpSmall_ofForm ha.isConnectionPath hβ hα (fun t => le_total 0 t) hr hl⟩
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    let N : Form := fun i q => curvatureForm (A₀ + ofForm V R r (a t)) i q +
      variation V f (A₀ + ofForm V R r (a t)) i q
    have h1 : S.gradient (a t) x = readForm R r (starTwo G N) x := by
      have h2 := h.gradient_toForm hS (h.add_ofForm_mem (hc t)) hq
      rwa [add_sub_cancel_left, h.toForm_ofForm (hc t)] at h2
    have h3 (c : Fin 3) : deriv (fun s => (A₀ + ofForm V R r (a s)) c (r x)) t =
        -starTwo G N c (r x) := by
      have h4 (j : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ])
        j).hasFDerivAt.comp_hasDerivAt t (ha.hasDerivAt t trivial x)
      have h5 := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (h4 j).const_smul ((R (r x))⁻¹ c j)).const_add (A₀ c (r x))
      have h6 (s : ℝ) : (A₀ + ofForm V R r (a s)) c (r x) =
          A₀ c (r x) + ∑ j, (R (r x))⁻¹ c j • a s x j :=
        congrArg (A₀ c (r x) + ·) (h.ofForm_apply c hq)
      simp only [h6]
      refine h5.deriv.trans ?_
      rw [← sum_smul_sum_smul (Matrix.nonsing_inv_mul _ (h.isReading.det_pos hq).ne'.isUnit)
        fun c => starTwo G N c (r x), ← Finset.sum_neg_distrib, h1]
      exact Finset.sum_congr rfl fun j _ => smul_neg _ _
    have h4 : starOne G (fun c q => deriv (fun s => (A₀ + ofForm V R r (a s)) c q) t) i (r x) =
        -N i (r x) := by
      rw [← h.starOne_starTwo N hq i]
      simp only [starOne, h3, smul_neg, Finset.sum_neg_distrib]
    rw [h4, add_assoc]
    exact neg_add_cancel _
  · refine ContDiffOn.add (ContDiffOn.comp (g := fun q => A₀ i (‖q‖⁻¹ • q)) (h.smoothOn i)
      contDiffOn_snd fun _ hp => hp) ((h.contDiffOn_ofSection (v := fun t x => WithLp.toLp 2
        (0, a t x)) (isSmooth_toLp ha.isConnectionPath.isSmooth).1).2 i)

end FurtherProofs.Orbifold.IsSphere
