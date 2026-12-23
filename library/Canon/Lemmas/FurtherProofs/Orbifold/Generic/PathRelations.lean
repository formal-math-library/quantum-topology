/-
Gradients of functions of connections which are dependent along a path.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndLines
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Oblique

/-!
# Dependent gradients along a path

The curvature, the gradient of the Chern-Simons function, and the gradients of two perturbations may
be linearly dependent at all times of an interval along a path of connections.  By the theorem of
Baire the factors are bounded on a smaller interval.  If the path runs against the gradient of the
Chern-Simons function with one of the perturbations and the curvature is a multiple of the gradient
of the other one, then the derivative of this relation is a relation for the Hessian.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_Ioo_forall_eq_smul_add_smul`: a gradient in the span of
  the curvature and another gradient.
* `FurtherProofs.Orbifold.SliceTerm.exists_Ioo_forall_hessian`: the curvature as a multiple of a
  gradient.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (pathVelocity)

namespace FurtherProofs.Orbifold

/-- **Baire**: one of countably many closed sets which cover an interval contains an interval. -/
private theorem exists_Ioo_subset {α β : ℝ} (hαβ : α < β) {C : ℕ → Set ℝ}
    (hC : ∀ n, IsClosed (C n)) (h : Ioo α β ⊆ ⋃ n, C n) :
    ∃ α' β' n, α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧ Ioo α' β' ⊆ C n := by
  have h1 : Dense (⋃ k, interior (Option.elim k (Ioo α β)ᶜ C)) :=
    dense_iUnion_interior_of_closed (fun k => k.rec isOpen_Ioo.isClosed_compl hC)
      (eq_univ_of_forall fun t => by
        by_cases ht : t ∈ Ioo α β
        · obtain ⟨n, hn⟩ := mem_iUnion.1 (h ht)
          exact mem_iUnion.2 ⟨some n, hn⟩
        · exact mem_iUnion.2 ⟨none, ht⟩)
  obtain ⟨t, ht, ht'⟩ := h1.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hαβ)
  obtain ⟨_ | n, hn⟩ := mem_iUnion.1 ht'
  · exact (interior_subset hn ht).elim
  obtain ⟨α', β', h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((isOpen_Ioo.inter isOpen_interior).mem_nhds ⟨ht, hn⟩)
  have h4 := h2.1.trans h2.2
  obtain ⟨h5, h6⟩ := (Ioo_subset_Ioo_iff h4).1 (h3.trans inter_subset_left)
  exact ⟨α', β', n, h5, h4, h6, (h3.trans inter_subset_right).trans interior_subset⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S R : SliceTerm F}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α β : ℝ}

namespace SliceTerm

omit [I.Boundaryless] in
/-- The curvature as a gradient. -/
private theorem gradient_zero (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (0 : SliceTerm F).gradient A = F.starCurvature A :=
  funext fun _ => PiLp.ext fun _ => add_zero _

/-- **A gradient in the span of the curvature and another gradient** at all times of an interval:
on a smaller one the coefficients are bounded. -/
theorem exists_Ioo_forall_eq_smul_add_smul (ha : F.IsConnectionPath a) (hαβ : α < β)
    (h : ∀ t ∈ Ioo α β, S.toFun (a t) ∈ Submodule.span ℝ {F.starCurvature (a t), R.toFun (a t)}) :
    ∃ α' β' K, α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧ ∀ t ∈ Ioo α' β', ∃ p q : ℝ, |p| ≤ K ∧ |q| ≤ K ∧
      S.toFun (a t) = p • F.starCurvature (a t) + q • R.toFun (a t) := by
  have hS (S : SliceTerm F) (x : N) : Continuous fun t => S.toFun (a t) x :=
    continuous_iff_continuousAt.2 fun t => (S.hasDerivAt t x ha).continuousAt
  have hG (x : N) : Continuous fun t => F.starCurvature (a t) x := by
    simp only [← gradient_zero]
    exact continuous_iff_continuousAt.2 fun t =>
      ((0 : SliceTerm F).hasDerivAt_gradient ha t x).continuousAt
  let C (n : ℕ) : Set ℝ := Prod.fst '' {z : ℝ × Icc (-n : ℝ) n × Icc (-n : ℝ) n |
    S.toFun (a z.1) = z.2.1.1 • F.starCurvature (a z.1) + z.2.2.1 • R.toFun (a z.1)}
  have hC (n : ℕ) : IsClosed (C n) := by
    refine isClosedMap_fst_of_compactSpace _ ?_
    simp only [funext_iff]
    rw [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_eq ((hS S x).comp continuous_fst) ?_
    exact ((continuous_subtype_val.comp continuous_snd.fst).smul ((hG x).comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd.snd).smul ((hS R x).comp continuous_fst))
  obtain ⟨α', β', n, h1, h2, h3, h4⟩ := exists_Ioo_subset hαβ hC fun t ht => by
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 (h t ht)
    obtain ⟨n, hn⟩ := exists_nat_ge (max |p| |q|)
    exact mem_iUnion.2 ⟨n, ⟨t, ⟨p, abs_le.1 ((le_max_left _ _).trans hn)⟩,
      ⟨q, abs_le.1 ((le_max_right _ _).trans hn)⟩⟩, hpq.symm, rfl⟩
  refine ⟨α', β', n, h1, h2, h3, fun t ht => ?_⟩
  obtain ⟨⟨_, p, q⟩, h5, rfl⟩ := h4 ht
  exact ⟨p, q, abs_le.2 p.2, abs_le.2 q.2, h5⟩

variable [CompactSpace N]

/-- The inner product of a one-form with a pair. -/
private theorem inner_formPair {w : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hw : F.IsConnection w)
    (u : SmoothSection F.imaginaryPairs) :
    ⟪formPair hw, u⟫ = ∫ x, ⟪w x, (u x).1.snd⟫ ∂T.volume := by
  rw [SmoothSection.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_left _)).trans
    (zero_add _))

/-- If the curvature is a multiple of one gradient along a path, then near some time the factor is
continuously differentiable. -/
private theorem exists_contDiffAt (ha : F.IsConnectionPath a) (hαβ : α < β)
    (h : ∀ t ∈ Ioo α β, F.starCurvature (a t) ∈ Submodule.span ℝ {R.toFun (a t)}) :
    ∃ t₀ ∈ Ioo α β, ∃ p : ℝ → ℝ, ContDiffAt ℝ 1 p t₀ ∧
      ∀ᶠ t in 𝓝 t₀, F.starCurvature (a t) = p t • R.toFun (a t) := by
  have hγ : F.IsConnectionPath fun t => F.starCurvature (a t) := by
    simpa only [gradient_zero] using (0 : SliceTerm F).isConnectionPath_gradient ha
  have hκ := R.isConnectionPath ha
  by_cases hR : ∃ t ∈ Ioo α β, R.toFun (a t) ≠ 0
  · obtain ⟨t₀, ht₀, hR⟩ := hR
    set g := hγ.isSmooth.path
    set r := hκ.isSmooth.path
    have hr : r t₀ ≠ 0 := fun h0 => hR (funext fun x => DFunLike.congr_fun h0 x)
    have hg1 : ContDiff ℝ 1 g := hγ.isSmooth.contDiff_path
    have hr1 : ContDiff ℝ 1 r := hκ.isSmooth.contDiff_path
    refine ⟨t₀, ht₀, fun t => ⟪r t, g t⟫ / ⟪r t, r t⟫, (hr1.inner ℝ hg1).contDiffAt.div
      (hr1.inner ℝ hr1).contDiffAt (inner_self_ne_zero.2 hr), ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, hr1.continuous.continuousAt.eventually_ne hr]
      with t ht hrt
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h t ht)
    have h1 : g t = c • r t := DFunLike.ext _ _ fun x => (congrFun hc x).symm
    rw [h1, real_inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 hrt), hc]
  · push Not at hR
    obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hαβ
    refine ⟨t₀, ht₀, 0, contDiffAt_const, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    have h1 := h t ht
    rw [hR t ht, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at h1
    rw [h1, Pi.zero_apply, zero_smul]

/-- **The curvature as a multiple of a gradient** at all times of an interval, along a path which
runs against the gradient of the Chern-Simons function with another perturbation.  By the derivative
of this relation the Hessian carries the velocity to a multiple of the gradient.  On a smaller
interval the factors are bounded. -/
theorem exists_Ioo_forall_hessian [T2Space N] (ha : F.IsConnectionPath a) (hαβ : α < β) {b : ℝ → ℝ}
    (hv : ∀ t ∈ Ioo α β, ∀ x, pathVelocity a t x =
      -(F.starCurvature (a t) x + b t • S.toFun (a t) x))
    (h : ∀ t ∈ Ioo α β, F.starCurvature (a t) ∈ Submodule.span ℝ {R.toFun (a t)}) :
    ∃ α' β' K, α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧ ∀ t ∈ Ioo α' β', ∃ p q : ℝ, |p| ≤ K ∧ |q| ≤ K ∧
      ∀ u : SmoothSection F.imaginaryPairs,
        ∫ x, ⟪p • R.toFun (a t) x + b t • S.toFun (a t) x,
          (((-p) • R).hessian (ha.isConnection t) u x).1.snd⟫ ∂T.volume =
            q * ∫ x, ⟪R.toFun (a t) x, (u x).1.snd⟫ ∂T.volume := by
  obtain ⟨t₀, ht₀, p, hp, hp'⟩ := exists_contDiffAt ha hαβ h
  have hd : ContinuousAt (_root_.deriv p) t₀ :=
    ((hp.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply continuousAt_const :)
  have h1 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo α β ∧ DifferentiableAt ℝ p t ∧ |p t| ≤ |p t₀| + 1 ∧
      |_root_.deriv p t| ≤ |_root_.deriv p t₀| + 1 ∧
        ∀ᶠ s in 𝓝 t, F.starCurvature (a s) = p s • R.toFun (a s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, hp.eventually (by simp), hp'.eventually_nhds,
      hp.continuousAt.abs.eventually_le_const (lt_add_one _),
      hd.abs.eventually_le_const (lt_add_one _)] with t h1 h2 h3 h4 h5
    exact ⟨h1, h2.differentiableAt (by simp), h4, h5, h3⟩
  obtain ⟨α', β', h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  have h4 := h2.1.trans h2.2
  obtain ⟨h5, h6⟩ := (Ioo_subset_Ioo_iff h4).1 fun t ht => (h3 ht).1
  refine ⟨α', β', max (|p t₀| + 1) (|_root_.deriv p t₀| + 1), h5, h4, h6, fun t ht => ?_⟩
  obtain ⟨h7, h8, h9, h10, h11⟩ := h3 ht
  refine ⟨p t, -_root_.deriv p t, h9.trans (le_max_left _ _),
    (abs_neg _).trans_le (h10.trans (le_max_right _ _)), fun u => ?_⟩
  have hA := ha.isConnection t
  have hw := (b t • S).isConnection_gradient hA
  have hw' (x : N) : (b t • S).gradient (a t) x = -pathVelocity a t x :=
    neg_eq_iff_eq_neg.1 (hv t h7 x).symm
  have hw'' (x : N) :
      p t • R.toFun (a t) x + b t • S.toFun (a t) x = (b t • S).gradient (a t) x :=
    congrArg (· + b t • S.toFun (a t) x) (congrFun h11.self_of_nhds x).symm
  set L := ((-p t) • R).hessian hA
  -- the derivative of the relation between the curvature and the gradient
  have h12 : L (formPair hw) = formPair ((R.isConnection hA).const_smul (-_root_.deriv p t)) := by
    have h13 : formPair hw = -formPair (ha.velocity.isConnection t) :=
      DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext neg_zero.symm
        (hw' x)))
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact (((-p t) • R).hessian_formPair_fst hA hw x).trans
        ((b t • S).divergence_gradient hA x)
    · rw [h13, map_neg]
      refine PiLp.ext fun i => ?_
      have h14 := (((0 : SliceTerm F).hasDerivAt_gradient ha t x).congr_of_eventuallyEq
        (h11.mono fun s hs => (congrFun (hs.symm.trans (gradient_zero (a s)).symm) x))).unique
          (h8.hasDerivAt.smul (R.hasDerivAt t x ha))
      have h15 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h14
      have h16 := ((-p t) • R).hessian_formPair_snd hA (ha.velocity.isConnection t) x i
      show -(L (formPair (ha.velocity.isConnection t)) x).1.snd i =
        -_root_.deriv p t • R.toFun (a t) x i
      rw [h16, neg_smul, neg_inj]
      replace h15 : F.covExtDeriv (a t) (pathVelocity a t) (i + 1) (i + 2) x + 0 =
        p t • R.deriv (a t) (pathVelocity a t) x i + _root_.deriv p t • R.toFun (a t) x i := h15
      show _ + (-p t) • R.deriv (a t) (pathVelocity a t) x i = _
      rw [← add_zero (F.covExtDeriv _ _ _ _ _), h15, neg_smul]
      abel
  simp only [hw'']
  rw [← inner_formPair hw, ← isSymmetric_hessian hA, h12, inner_formPair]
  simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul]

end SliceTerm

end FurtherProofs.Orbifold
