/-
Paths of connections which leave a flat connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Eigenpairs
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Plain

/-!
# Paths which start at a flat connection

In a window a path of connections runs against the gradient of the Chern-Simons function with a
multiple of a perturbation.  It starts at a flat connection at which the gradient of the
perturbation is not zero, although this gradient vanishes over an open set.  Then the two gradients
are independent at some times near the beginning: otherwise the gradient of the perturbation is an
eigenform of the covariant curl.

## Main result

* `FurtherProofs.Orbifold.IsWindow.frequently_linearIndependent`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The covariant curl of the gradient of a perturbation. -/
private def gradientCurl (S : SliceTerm F) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : N) :
    PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => F.covExtDeriv A (S.toFun A) (i + 1) (i + 2) x

/-- The derivative of the product of a component of the gradient of the perturbed function and one
of the gradient of the perturbation, in the direction of the latter. -/
private def productDeriv (S : SliceTerm F) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x y : N)
    (v w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ℝ :=
  ⟪v, gradientCurl S A x + S.deriv A (S.toFun A) x⟫ * ⟪w, S.toFun A y⟫ +
    ⟪v, S.gradient A x⟫ * ⟪w, S.deriv A (S.toFun A) y⟫

/-- Where the two gradients are dependent along a path which moves along the gradient of the
perturbation. -/
private theorem productDeriv_comm (ha : F.IsConnectionPath a) {t m : ℝ} (hm : m ≠ 0)
    (hv : pathVelocity a t = m • S.toFun (a t))
    (hd : ∀ᶠ s in 𝓝 t, ¬ LinearIndependent ℝ ![S.gradient (a s), S.toFun (a s)]) (x y : N)
    (v w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    productDeriv S (a t) x y v w = productDeriv S (a t) y x w v := by
  have hg := S.isConnection (ha.isConnection t)
  have h0 (x : N) : S.deriv (a t) (pathVelocity a t) x = m • S.deriv (a t) (S.toFun (a t)) x := by
    rw [hv, S.deriv_smul m (ha.isConnection t) hg, Pi.smul_apply]
  have h1 (x : N) : HasDerivAt (fun s => S.toFun (a s) x)
      (m • S.deriv (a t) (S.toFun (a t)) x) t := (S.hasDerivAt t x ha).congr_deriv (h0 x)
  have h2 (x : N) : HasDerivAt (fun s => S.gradient (a s) x)
      (m • (gradientCurl S (a t) x + S.deriv (a t) (S.toFun (a t)) x)) t := by
    refine (S.hasDerivAt_gradient ha t x).congr_deriv (PiLp.ext fun i => ?_)
    show F.covExtDeriv (a t) (pathVelocity a t) (i + 1) (i + 2) x +
      S.deriv (a t) (pathVelocity a t) x i = m • (F.covExtDeriv _ _ _ _ x + _)
    rw [h0, hv, QuaternionBundle.covExtDeriv_smul (hg.1.isDiffAt x), smul_add]
    rfl
  have h3 : ∀ᶠ s in 𝓝 t, ⟪v, S.gradient (a s) x⟫ * ⟪w, S.toFun (a s) y⟫ -
      ⟪w, S.gradient (a s) y⟫ * ⟪v, S.toFun (a s) x⟫ = 0 := by
    filter_upwards [hd] with s hs
    rw [LinearIndependent.pair_iff] at hs
    push Not at hs
    obtain ⟨c, d, h3, h4⟩ := hs
    have h5 (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : N) :
        c * ⟪v, S.gradient (a s) x⟫ + d * ⟪v, S.toFun (a s) x⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      exact (congrArg (⟪v, ·⟫) (congrFun h3 x)).trans (inner_zero_right v)
    refine by_contra fun h6 => h4 ((mul_eq_zero.1 ?_).resolve_right h6)
      ((mul_eq_zero.1 ?_).resolve_right h6)
    · linear_combination ⟪w, S.toFun (a s) y⟫ * h5 v x - ⟪v, S.toFun (a s) x⟫ * h5 w y
    · linear_combination ⟪v, S.gradient (a s) x⟫ * h5 w y - ⟪w, S.gradient (a s) y⟫ * h5 v x
  have h4 := ((((hasDerivAt_const t v).inner ℝ (h2 x)).mul
    ((hasDerivAt_const t w).inner ℝ (h1 y))).sub (((hasDerivAt_const t w).inner ℝ (h2 y)).mul
      ((hasDerivAt_const t v).inner ℝ (h1 x)))).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h3)
  simp only [inner_zero_left, add_zero, real_inner_smul_right] at h4
  refine mul_left_cancel₀ hm ?_
  rw [productDeriv, productDeriv]
  linear_combination h4

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N] in
/-- The path is differentiable at each point. -/
private theorem differentiableAt_path (ha : F.IsConnectionPath a) (t : ℝ) (x : N) :
    DifferentiableAt ℝ (fun s => a s x) t :=
  (MetricBundle.hasDerivAt_cylinder (ha.isSmooth.isDiffAt (t, x))).differentiableAt

/-- The products depend continuously on the time. -/
private theorem continuousAt_productDeriv (ha : F.IsConnectionPath a) (t : ℝ) (x y : N)
    (v w : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    ContinuousAt (fun t => productDeriv S (a t) x y v w) t := by
  have hg := S.isConnectionPath ha
  have hd := S.isConnectionPath_deriv ha hg
  have h1 {f : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : F.IsConnectionPath f) (x : N)
      (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ContinuousAt (fun t => ⟪v, f t x⟫) t :=
    continuousAt_const.inner (differentiableAt_path hf t x).continuousAt
  have h2 : ContinuousAt (fun t => gradientCurl S (a t) x) t :=
    (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i =>
      (ha.hasDerivAt_covExtDeriv hg (i + 1) (i + 2) t x).continuousAt)
  exact ((continuousAt_const.inner (h2.add (differentiableAt_path hd t x).continuousAt)).mul
    (h1 hg y w)).add ((h1 (S.isConnectionPath_gradient ha) x v).mul (h1 hd y w))

variable [CompactSpace N] [T2Space N] [PreconnectedSpace N]

/-- **A path which leaves a flat connection** in a window has independent gradients at some times
near the beginning of the window. -/
theorem IsWindow.frequently_linearIndependent {L : ℝ} {b : ℝ → ℝ} (hb : IsWindow L b) (hL : 0 < L)
    (ha : F.IsConnectionPath a)
    (hv : ∀ t ∈ Ioo 0 L, ∀ x, pathVelocity a t x = -(b t • S).gradient (a t) x)
    (h0 : (0 : SliceTerm F).IsCritical (a 0)) (h1 : S.toFun (a 0) ≠ 0) {O : Set N} (hO : IsOpen O)
    (hO' : O.Nonempty) (hSO : ∀ x ∈ O, S.toFun (a 0) x = 0) :
    ∃ᶠ t in 𝓝[>] 0, LinearIndependent ℝ ![S.gradient (a t), S.toFun (a t)] := by
  intro hd
  obtain ⟨x₀, hx₀⟩ : ∃ x, S.toFun (a 0) x ≠ 0 := Function.ne_iff.1 h1
  have hg := S.isConnectionPath ha
  have hΓ : S.gradient (a 0) = S.toFun (a 0) := funext fun x => PiLp.ext fun i =>
    (congrArg (· + S.toFun (a 0) x i) ((add_zero _).symm.trans (h0.2 i x))).trans (zero_add _)
  have hv' (t : ℝ) (ht : t ∈ Ioo 0 L) (x : N) :
      pathVelocity a t x = -(S.gradient (a t) x + (b t - 1) • S.toFun (a t) x) := by
    refine (hv t ht x).trans (congrArg (-·) (PiLp.ext fun i => ?_))
    show _ + b t • S.toFun (a t) x i = _ + S.toFun (a t) x i + (b t - 1) • S.toFun (a t) x i
    module
  -- the path moves at some times near the beginning
  have h2 : ∃ᶠ t in 𝓝[>] 0, pathVelocity a t ≠ 0 := by
    intro h2
    simp only [not_not] at h2
    obtain ⟨ε, hε, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h2.and (Ioo_mem_nhdsGT hL))
    have h4 (x : N) : a ε x = a 0 x := by
      refine constant_of_has_deriv_right_zero (f := fun s => a s x)
        (fun s _ => (differentiableAt_path ha s x).continuousAt.continuousWithinAt) (fun s hs => ?_)
          ε (right_mem_Icc.2 (le_of_lt hε))
      refine ((differentiableAt_path ha s x).hasDerivAt.congr_deriv ?_).hasDerivWithinAt
      obtain rfl | h4 := hs.1.eq_or_lt
      · exact tendsto_nhds_unique
          (differentiableAt_path ha.velocity 0 x).continuousAt.continuousWithinAt
          (tendsto_const_nhds.congr' (h2.mono fun t ht => (congrFun ht x).symm))
      · exact congrFun (h3 ⟨h4, hs.2.le⟩).1 x
    obtain ⟨h5, h6⟩ := h3 (right_mem_Ioc.2 hε)
    have h7 := hv' ε h6 x₀
    rw [congrFun h5 x₀, show a ε = a 0 from funext h4, hΓ] at h7
    refine smul_ne_zero (hb.pos ε h6).ne' hx₀ ?_
    linear_combination (norm := (simp only [Pi.zero_apply]; module)) h7
  -- the gradient of the perturbation is an eigenform of the covariant curl
  have h3 (x : N) (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      ⟪v, gradientCurl S (a 0) x⟫ * ⟪S.toFun (a 0) x₀, S.toFun (a 0) x₀⟫ =
        ⟪S.toFun (a 0) x₀, gradientCurl S (a 0) x₀⟫ * ⟪v, S.toFun (a 0) x⟫ := by
    have h4 : productDeriv S (a 0) x x₀ v (S.toFun (a 0) x₀) =
        productDeriv S (a 0) x₀ x (S.toFun (a 0) x₀) v := by
      refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝[>] 0)
        (continuousAt_productDeriv ha 0 x x₀ v _).continuousWithinAt
        (continuousAt_productDeriv ha 0 x₀ x _ v).continuousWithinAt ?_
      have h5 : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 L ∧
          ∀ᶠ s in 𝓝 t, ¬LinearIndependent ℝ ![S.gradient (a s), S.toFun (a s)] := by
        obtain ⟨ε, hε, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hd
        filter_upwards [Ioo_mem_nhdsGT hL, Ioo_mem_nhdsGT hε] with t ht ht'
        exact ⟨ht, mem_of_superset (isOpen_Ioo.mem_nhds ht') h5⟩
      refine (h2.and_eventually (h5.and ((differentiableAt_path hg 0
        x₀).continuousAt.continuousWithinAt.eventually_ne hx₀))).mono ?_
      rintro t ⟨h5, ⟨h6, hd⟩, h7⟩
      obtain ⟨m, hm⟩ : ∃ m : ℝ, pathVelocity a t = m • S.toFun (a t) := by
        have h8 := hd.self_of_nhds
        rw [LinearIndependent.pair_iff] at h8
        push Not at h8
        obtain ⟨c, d, h8, h9⟩ := h8
        have hc : c ≠ 0 := by
          rintro rfl
          rw [zero_smul, zero_add] at h8
          exact h7 (congrFun ((smul_eq_zero.1 h8).resolve_left (h9 rfl)) x₀)
        refine ⟨d / c + 1 - b t, funext fun y => smul_right_injective _ hc ?_⟩
        have h10 : c • S.gradient (a t) y + d • S.toFun (a t) y = 0 := congrFun h8 y
        show c • pathVelocity a t y = c • (d / c + 1 - b t) • S.toFun (a t) y
        rw [hv' t h6]
        linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -h10
      refine productDeriv_comm ha ?_ hm hd _ _ _ _
      rintro rfl
      exact h5 (hm.trans (zero_smul _ _))
    rw [productDeriv, productDeriv, hΓ, inner_add_right, inner_add_right] at h4
    linear_combination h4
  have h4 : F.hessian h0.1.1 (formPair (hg.isConnection 0)) =
      (⟪S.toFun (a 0) x₀, gradientCurl S (a 0) x₀⟫ / ⟪S.toFun (a 0) x₀, S.toFun (a 0) x₀⟫) •
        formPair (hg.isConnection 0) := by
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact ((QuaternionBundle.hessian_fst h0.1.1 (formPair (hg.isConnection 0)) x).trans
        (S.divergence_toFun h0.1 x)).trans (smul_zero _).symm
    · refine Eq.trans (b := gradientCurl S (a 0) x) (PiLp.ext fun i =>
        add_right_cancel (S.hessian_formPair_snd h0.1 _ x i)) (ext_inner_left ℝ fun v => ?_)
      have h5 := inner_self_ne_zero (𝕜 := ℝ).2 hx₀
      refine mul_right_cancel₀ h5 ((h3 x v).trans ?_)
      refine Eq.trans ?_ (congrArg (· * _) (real_inner_smul_right _ _ _).symm)
      field_simp
      rfl
  have h5 := QuaternionBundle.eq_zero_of_hessian_eq_smul h0.1.1 h4 hO hO' fun x hx =>
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (hSO x hx)))
  exact h1 (funext fun x => congrArg (fun u : SmoothSection F.imaginaryPairs => (u x).1.snd) h5)

end FurtherProofs.Orbifold
