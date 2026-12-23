/-
Instantons on a cobordism of webs between critical points of good perturbations.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.FlowLineEnds
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices

/-!
# Instantons with non-degenerate limits

An instanton on a cobordism of webs approaches its limits exponentially by definition.  For good
perturbations this is automatic: in a gauge without time components on the ends it is enough that
the slices tend to the limits, uniformly on the compact parts of the charts.

## Main result

* `InstantonWeb.CylinderCobordism.isInstanton_iff_tendsto`: instantons as solutions with given
  limits.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ U₄ w₄ : Set (ℝ × M)} {S U w S' U' w' : Set M}
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}

/-- The derivative in the direction of time. -/
private theorem deriv_timeCons {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Coord 4 → V} {t : ℝ} {x : Coord 3} (hf : DifferentiableAt ℝ f (timeCons t x)) :
    deriv (fun s => f (timeCons s x)) t = pderiv 0 f (timeCons t x) := by
  have h1 : HasDerivAt (fun s => timeEquiv (s, x)) (timeEquiv ((1 : ℝ), (0 : Coord 3))) t :=
    timeEquiv.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h2 : timeEquiv ((1 : ℝ), (0 : Coord 3)) = EuclideanSpace.single 0 1 := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [timeCons]
  exact (hf.hasFDerivAt.comp_hasDerivAt t h1).deriv.trans (congrArg (fderiv ℝ f (timeCons t x)) h2)

/-- The difference from a constant path, for a form without time component. -/
private theorem ProductEnd.oneFormPath_sub {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
    {A₃ : BifoldAtlas 3 I M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ}
    (e : ProductEnd g g₃ T) {B : FrameOneForm A} {β : FrameOneForm A₃}
    (h : ∀ t, (e.oneFormPath B t).1 = 0) :
    (fun t => e.oneFormPath B t - ((0 : FrameZeroForm A₃), β)) =
      fun t => ((0 : FrameZeroForm A₃), e.slice B t - β) :=
  funext fun t => Prod.ext ((congrArg (· - 0) (h t)).trans (sub_zero _)) rfl

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- A solution without time components on an end, which tends to a critical point of a good
perturbation, approaches it exponentially. -/
theorem ProductEnd.isAsymptotic_of_tendsto {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
    {g : BifoldMetric A} {a : FloerData I S U w} {T : Set ℝ} (e : ProductEnd g a.metric T)
    {c : MarkedConnection A U₄ w₄} {α : MarkedConnection a.atlas U w}
    {η : EndPerturbation a.atlas U w} {dist : ℝ → ℝ} {ε r r' R : ℝ} (hε : ε * ε = 1)
    (hT : T = {t | r < ε * t}) (hr : r < r')
    (hα : α.form ∈ criticalForms a.metric a.perturbation α.spin) (hb : e.IsAsymptotic c α ∅)
    (h0 : ∀ t, (e.oneFormPath c.form t).1 = 0) (hd : e.SolvesEquation a.perturbation η dist c α)
    (hR : ∀ t, R < ε * t → 1 ≤ dist t)
    (hl : ∀ i μ, TendstoLocallyUniformlyOn (fun s x => e.slice c.form (ε * s) i x μ)
      (fun x => α.form i x μ) atTop (a.atlas.domain i)) :
    e.IsAsymptotic c α {t | r' ≤ ε * t} := by
  subst hT
  have hp := e.isPiece (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
  have h0' : ∀ i, (fun z => c.form (e.index i) z 0) = 0 := fun i => funext fun z => by
    have h : c.form (e.index i) (timeCons (z 0) (spacePart z)) 0 = 0 :=
      congrFun (congrFun (h0 (z 0)) i) (spacePart z)
    rwa [show timeCons (z 0) (spacePart z) = z from timeEquiv.apply_symm_apply z] at h
  have hsm : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => e.slice c.form q.1 i q.2 μ)
      ({t | r < ε * t} ×ˢ a.atlas.domain i) := fun i μ =>
    (c.isConnection.1 (e.index i) μ.succ).comp timeEquiv.contDiff.contDiffOn
      fun q hq => hp.timeCons_mem hq.1 hq.2
  have key := isExpSmall_sub a.metric a.isOriented a.convex_domain (ε := ε) (r := r) (r' := r')
    (R := max r R) hε hα (Supplements.isGoodOver a.isGood α hα).1 hr (C := e.slice c.form)
    (fun t ht => (hp.isConnection_slicePart hb.1 ht c.isConnection).2) hsm
    (fun t ht i μ x hx => ?_) hl
  · rwa [e.oneFormPath_sub h0]
  · have ht' : r < ε * t := (le_max_left _ _).trans_lt ht
    have h1 := hd i t ht' x hx μ
    have hz := hp.timeCons_mem ht' hx
    have h2 := η.far _ (hR t ((le_max_right _ _).trans_lt ht))
    have h3 : curvature c.form (e.index i) (timeCons t x) 0 μ.succ =
        deriv (fun s => e.slice c.form s i x μ) t := by
      have h4 : c.form (e.index i) (timeCons t x) 0 = 0 := congrFun (h0' i) _
      have h5 := deriv_timeCons (((c.isConnection.1 (e.index i) μ.succ).contDiffAt
        ((A.isOpen_domain _).mem_nhds hz)).differentiableAt (by simp))
      rw [curvature, h0' i, h4]
      simp only [pderiv, fderiv_zero, zero_mul, mul_zero, sub_zero, add_zero] at h5 ⊢
      simpa [ProductEnd.slice] using h5.symm
    have h6 : η.term a.metric a.perturbation α.spin (dist t) (e.slice c.form t) i x μ =
        a.perturbation.gradient a.metric α.spin (e.slice c.form t) i x μ := by
      rw [EndPerturbation.term, h2.1, h2.2]
      show (1 : ℝ) • a.perturbation.gradient a.metric α.spin (e.slice c.form t) i x μ +
        (0 : ℝ) • η.auxiliary.gradient a.metric α.spin (e.slice c.form t) i x μ = _
      rw [one_smul]
      exact (congrArg (_ + ·) (zero_smul ℝ (η.auxiliary.gradient a.metric α.spin
        (e.slice c.form t) i x μ))).trans (add_zero _)
    rwa [h3, h6, add_assoc] at h1

namespace CylinderCobordism

variable {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

/-- **Instantons on a cobordism** from `α` to `β` are the solutions of the perturbed
anti-self-duality equation that tend to `α` and `β`, for good perturbations at the ends: then the
exponential convergence in the definition is automatic.  The marked bundle is that of `α` and `β` on
the ends (`IsAsymptotic` with no times asks for this alone), and the connection has no time
component there. -/
theorem isInstanton_iff_tendsto {T : X.Triple} (hα : X.left.IsAsymptotic T.1 T.2.1 ∅)
    (hβ : X.right.IsAsymptotic T.1 T.2.2 ∅) (h₀ : ∀ t, (X.left.oneFormPath T.1.form t).1 = 0)
    (h₁ : ∀ t, (X.right.oneFormPath T.1.form t).1 = 0) :
    X.IsInstanton T ↔ T.2.1.form ∈ criticalForms a.metric a.perturbation T.2.1.spin ∧
      T.2.2.form ∈ criticalForms b.metric b.perturbation T.2.2.spin ∧
      (∀ i μ, TendstoLocallyUniformlyOn (fun t x => X.left.slice T.1.form t i x μ)
        (fun x => T.2.1.form i x μ) atBot (a.atlas.domain i)) ∧
      (∀ i μ, TendstoLocallyUniformlyOn (fun t x => X.right.slice T.1.form t i x μ)
        (fun x => T.2.2.form i x μ) atTop (b.atlas.domain i)) ∧
      (∀ i, ∀ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∈ Icc 0 1 → ∀ μ ν,
        selfDualPart X.metric (curvature T.1.form) i z μ ν = 0) ∧
      X.left.SolvesEquation a.perturbation X.leftPerturbation (fun t => -t - X.leftCollar) T.1
        T.2.1 ∧
      X.right.SolvesEquation b.perturbation X.rightPerturbation (fun t => t - 1 - X.rightCollar) T.1
        T.2.2 := by
  refine and_congr_right fun hc => and_congr_right fun hc' => ?_
  constructor
  · rintro ⟨hl, hr, hF, he⟩
    refine ⟨tendstoLocallyUniformlyOn_of_isExpSmall (Iic_mem_atBot (-1)) tendsto_abs_atBot_atTop ?_,
      tendstoLocallyUniformlyOn_of_isExpSmall (Ici_mem_atTop 2) tendsto_abs_atTop_atTop ?_, hF, he⟩
    · rw [← X.left.oneFormPath_sub h₀]
      exact hl.2.2.2
    · rw [← X.right.oneFormPath_sub h₁]
      exact hr.2.2.2
  · rintro ⟨hl, hr, hF, he, he'⟩
    refine ⟨?_, ?_, hF, he, he'⟩
    · have h := X.left.isAsymptotic_of_tendsto (ε := -1) (r := 0) (r' := 1)
        (R := 1 + X.leftCollar) (by norm_num) (by ext; simp) one_pos hc hα h₀ he
        (fun t ht => by linarith) fun i μ u hu x hx => (hl i μ u hu x hx).imp fun V hV =>
          ⟨hV.1, (tendsto_id.const_mul_atTop_of_neg neg_one_lt_zero).eventually hV.2⟩
      rwa [show {t : ℝ | 1 ≤ -1 * t} = Iic (-1) by ext; simp [le_neg]] at h
    · have h := X.right.isAsymptotic_of_tendsto (ε := 1) (r := 1) (r' := 2)
        (R := 2 + X.rightCollar) (by norm_num) (by ext; simp) one_lt_two hc' hβ h₁ he'
        (fun t ht => by linarith) fun i μ => by simpa only [one_mul] using hr i μ
      rwa [show {t : ℝ | 2 ≤ 1 * t} = Ici 2 by ext; simp] at h

end CylinderCobordism

end InstantonWeb
