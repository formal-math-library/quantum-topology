/-
The linearised equation of a holomorphic polygon does not depend on the chart.
-/
import Canon.Lemmas.Links2.HolomorphicPolygon.Model
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The linearised equation in another chart

At a solution of the equation `∂u/∂x + J ∂u/∂y = 0` the linearised equation has the same values in
all charts: the second derivatives of the change of charts cancel.

## Main results

* `Published2.HolomorphicPolygon.linearization_change`: the equation under a change of coordinates.
* `Published2.HolomorphicPolygon.inChart_linearization`: the linearisation in any chart.
-/

open scoped Manifold ContDiff Topology

open FloerAnalysis HeegaardFloer Metric

noncomputable section

namespace Published2.HolomorphicPolygon

section Change

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Change of coordinates.**  Let `ψ` carry the endomorphisms `A` to `A'`, and let `f` solve the
equation of `A` at `z`.  The linearised equation for `ψ ∘ f` and the image of a vector field `ν` is
the image of that for `f` and `ν`. -/
theorem linearization_change {ψ : V → V} {A A' : V → V →L[ℝ] V} {f ν : ℂ → V} {z : ℂ}
    (hψ : ContDiffAt ℝ 2 ψ (f z)) (hA : DifferentiableAt ℝ A (f z))
    (hA' : DifferentiableAt ℝ A' (ψ (f z)))
    (h : ∀ᶠ p in 𝓝 (f z), ∀ v, A' (ψ p) (fderiv ℝ ψ p v) = fderiv ℝ ψ p (A p v))
    (hf : DifferentiableAt ℝ f z) (hν : DifferentiableAt ℝ ν z)
    (heq : fderiv ℝ f z 1 + A (f z) (fderiv ℝ f z Complex.I) = 0) :
    fderiv ℝ (fun w => fderiv ℝ ψ (f w) (ν w)) z 1 +
        A' (ψ (f z)) (fderiv ℝ (fun w => fderiv ℝ ψ (f w) (ν w)) z Complex.I) +
        fderiv ℝ A' (ψ (f z)) (fderiv ℝ ψ (f z) (ν z)) (fderiv ℝ (ψ ∘ f) z Complex.I) =
      fderiv ℝ ψ (f z) (fderiv ℝ ν z 1 + A (f z) (fderiv ℝ ν z Complex.I) +
        fderiv ℝ A (f z) (ν z) (fderiv ℝ f z Complex.I)) := by
  have hψ1 : DifferentiableAt ℝ ψ (f z) := hψ.differentiableAt two_ne_zero
  have hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) (f z) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  set D := fderiv ℝ (fderiv ℝ ψ) (f z) with hD
  have hsymm : ∀ a b, D a b = D b a := fun a b =>
    (hψ.isSymmSndFDerivAt (by simp)) a b
  have h1 : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ ψ (f w) (ν w)) z v =
      D (fderiv ℝ f z v) (ν z) + fderiv ℝ ψ (f z) (fderiv ℝ ν z v) := fun v => by
    have h2 : HasFDerivAt (fun w => fderiv ℝ ψ (f w)) (D.comp (fderiv ℝ f z)) z :=
      hψ2.hasFDerivAt.comp z hf.hasFDerivAt
    rw [(h2.clm_apply hν.hasFDerivAt).fderiv]
    simp [add_comm]
  have h3 : fderiv ℝ (ψ ∘ f) z Complex.I = fderiv ℝ ψ (f z) (fderiv ℝ f z Complex.I) := by
    rw [fderiv_comp z hψ1 hf]
    rfl
  -- the derivative of the relation between the two families
  have h4 : ∀ a v, fderiv ℝ A' (ψ (f z)) (fderiv ℝ ψ (f z) a) (fderiv ℝ ψ (f z) v) +
      A' (ψ (f z)) (D a v) =
      D a (A (f z) v) + fderiv ℝ ψ (f z) (fderiv ℝ A (f z) a v) := fun a v => by
    have h5 : HasFDerivAt (fun p => A' (ψ p))
        ((fderiv ℝ A' (ψ (f z))).comp (fderiv ℝ ψ (f z))) (f z) :=
      hA'.hasFDerivAt.comp (f z) hψ1.hasFDerivAt
    have h6 := h5.clm_apply (hψ2.hasFDerivAt.clm_apply (hasFDerivAt_const v (f z)))
    have h7 := hψ2.hasFDerivAt.clm_apply (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v (f z)))
    have h8 := DFunLike.congr_fun (h6.unique (h7.congr_of_eventuallyEq
      (h.mono fun p hp => hp v))) a
    simp only [ContinuousLinearMap.comp_zero, zero_add, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at h8
    rw [add_comm, h8, add_comm]
  have h9 := h4 (ν z) (fderiv ℝ f z Complex.I)
  rw [h1, h1, h3, map_add, eq_sub_of_add_eq h9, map_add, map_add, ← h.self_of_nhds,
    eq_neg_of_add_eq_zero_left heq, hsymm _ (ν z), hsymm _ (ν z), map_neg]
  abel

/-- **The decay at a vertex in other coordinates.**  If `f` tends to `p` exponentially with its
first derivatives, then a field `ν` that decays so does it in other coordinates too. -/
theorem DecaysAt.change {ψ : V → V} {f ν : ℂ → V} {p : V} {v : ℂ} (hv : ‖v‖ = 1)
    (hψ : ContDiffAt ℝ 2 ψ p) (hfd : ∀ᶠ z in 𝓝[ball 0 1] v, DifferentiableAt ℝ f z)
    (hνd : ∀ᶠ z in 𝓝[ball 0 1] v, DifferentiableAt ℝ ν z) (hf : DecaysAt (fun z => f z - p) v)
    (hν : DecaysAt ν v) : DecaysAt (fun z => fderiv ℝ ψ (f z) (ν z)) v := by
  have hlim : Filter.Tendsto f (𝓝[ball 0 1] v) (𝓝 p) := tendsto_sub_nhds_zero_iff.1 hf.tendsto
  obtain ⟨δ', hδ', C', h'⟩ := hf
  obtain ⟨δ, hδ, C, h⟩ := hν
  have hψ2 : ContDiffAt ℝ 1 (fderiv ℝ ψ) p := hψ.fderiv_right (m := 1) (by norm_num)
  set K := max (‖fderiv ℝ ψ p‖ + 1) (‖fderiv ℝ (fderiv ℝ ψ) p‖ + 1) with hK
  have hK0 : 0 ≤ K := le_max_of_le_left (by positivity)
  have h1 : ∀ᶠ q in 𝓝 p, ‖fderiv ℝ ψ q‖ < ‖fderiv ℝ ψ p‖ + 1 :=
    hψ2.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ q in 𝓝 p, ‖fderiv ℝ (fderiv ℝ ψ) q‖ < ‖fderiv ℝ (fderiv ℝ ψ) p‖ + 1 :=
    (hψ2.continuousAt_fderiv one_ne_zero).norm.eventually_lt_const (lt_add_one _)
  have h3 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 (fderiv ℝ ψ) q := hψ2.eventually (by simp)
  refine ⟨δ, hδ, K * |C| + K * |C'| * |C|, ?_⟩
  filter_upwards [h, h', hlim.eventually h1, hlim.eventually h2, hlim.eventually h3,
    self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds v one_pos), hfd, hνd] with z hz hz'
      k1 k2 k3 hzb hz1 d1 d2
  have hzv : 0 < ‖z - v‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by simp [e, hv] at hzb)
  have hz1' : ‖z - v‖ ≤ 1 := by rwa [← dist_eq_norm]
  have hC : ∀ c e : ℝ, c * ‖z - v‖ ^ e ≤ |c| * ‖z - v‖ ^ e := fun c e =>
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have k1' : ‖fderiv ℝ ψ (f z)‖ ≤ K := k1.le.trans (le_max_left _ _)
  have k2' : ‖fderiv ℝ (fderiv ℝ ψ) (f z)‖ ≤ K := k2.le.trans (le_max_right _ _)
  have a1 := hz.1.trans (hC C δ)
  have a2 := hz.2.trans (hC C (δ - 1))
  have a3 : ‖fderiv ℝ f z‖ ≤ |C'| * ‖z - v‖ ^ (δ' - 1) := by
    have := hz'.2.trans (hC C' (δ' - 1))
    rwa [fderiv_sub_const] at this
  constructor
  · calc ‖fderiv ℝ ψ (f z) (ν z)‖ ≤ K * (|C| * ‖z - v‖ ^ δ) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul k1' a1 (norm_nonneg _) hK0)
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have d3 : HasFDerivAt (fun z => fderiv ℝ ψ (f z))
        ((fderiv ℝ (fderiv ℝ ψ) (f z)).comp (fderiv ℝ f z)) z :=
      (k3.differentiableAt one_ne_zero).hasFDerivAt.comp z d1.hasFDerivAt
    rw [(d3.clm_apply d2.hasFDerivAt).fderiv]
    have e1 : ‖(fderiv ℝ ψ (f z)).comp (fderiv ℝ ν z)‖ ≤ K * (|C| * ‖z - v‖ ^ (δ - 1)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul k1' a2 (norm_nonneg _) hK0)
    have e2 : ‖((fderiv ℝ (fderiv ℝ ψ) (f z)).comp (fderiv ℝ f z)).flip (ν z)‖ ≤
        K * (|C'| * ‖z - v‖ ^ (δ' - 1)) * (|C| * ‖z - v‖ ^ δ) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul k2' a3 (norm_nonneg _) hK0)) a1 (norm_nonneg _) (by positivity)
    have e3 : ‖z - v‖ ^ (δ' - 1) * ‖z - v‖ ^ δ ≤ ‖z - v‖ ^ (δ - 1) := by
      rw [← Real.rpow_add hzv]
      exact Real.rpow_le_rpow_of_exponent_ge hzv hz1' (by linarith)
    calc _ ≤ K * (|C| * ‖z - v‖ ^ (δ - 1)) +
          K * (|C'| * ‖z - v‖ ^ (δ' - 1)) * (|C| * ‖z - v‖ ^ δ) := (norm_add_le _ _).trans
            (add_le_add e1 e2)
      _ = K * |C| * ‖z - v‖ ^ (δ - 1) +
          K * |C'| * |C| * (‖z - v‖ ^ (δ' - 1) * ‖z - v‖ ^ δ) := by ring
      _ ≤ K * |C| * ‖z - v‖ ^ (δ - 1) + K * |C'| * |C| * ‖z - v‖ ^ (δ - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 (by positivity))
      _ = _ := by ring

end Change

section Manifold

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A vector in the coordinates of the chart at `q`. -/
def inChart (q : X) {x : X} (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Fin d → ℂ :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q) x v

theorem contDiffAt_change {p q x : X} (hp : x ∈ (chartAt (Fin d → ℂ) p).source)
    (hq : x ∈ (chartAt (Fin d → ℂ) q).source) : ContDiffAt ℝ ∞
      (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) p x) := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) q p
    (y := extChartAt 𝓘(ℝ, Fin d → ℂ) p x) (by
      rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)] at hp hq
      refine ⟨(extChartAt 𝓘(ℝ, Fin d → ℂ) p).map_source hp, ?_⟩
      rwa [Set.mem_preimage, PartialEquiv.symm_symm, PartialEquiv.left_inv _ hp])
  rwa [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h

/-- The change of charts carries coordinates to coordinates. -/
theorem fderiv_change_inChart {p q x : X} (hp : x ∈ (chartAt (Fin d → ℂ) p).source)
    (hq : x ∈ (chartAt (Fin d → ℂ) q).source) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) p x) (inChart p v) = inChart q v := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hψ := (contDiffAt_change hp hq).differentiableAt (by simp)
  have h1 : (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm) ∘
      extChartAt 𝓘(ℝ, Fin d → ℂ) p =ᶠ[𝓝 x] extChartAt 𝓘(ℝ, Fin d → ℂ) q := by
    filter_upwards [(chartAt (Fin d → ℂ) p).open_source.mem_nhds hp] with y hy
    exact congrArg _ ((extChartAt 𝓘(ℝ, Fin d → ℂ) p).left_inv (by rwa [extChartAt_source]))
  have h2 := mfderiv_comp x hψ.mdifferentiableAt (mdifferentiableAt_extChartAt hp)
  rw [h1.mfderiv_eq, mfderiv_eq_fderiv] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- Every vector of the model is the coordinates of a tangent vector. -/
theorem exists_inChart_eq {q x : X} (hq : x ∈ (chartAt (Fin d → ℂ) q).source) (e : Fin d → ℂ) :
    ∃ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x, inChart q v = e := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  exact ⟨_, DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm'
    (I := 𝓘(ℝ, Fin d → ℂ)) (by rwa [extChartAt_source])) e⟩

/-- The chart expression of a family acts on coordinates as the family on vectors. -/
theorem familyInChart_inChart
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    {q x : X} (hq : x ∈ (chartAt (Fin d → ℂ) q).source) (z : ℂ)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, extChartAt 𝓘(ℝ, Fin d → ℂ) q x) (inChart q v) =
      inChart q (J z x v) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hs : x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) q).source := by rwa [extChartAt_source]
  have h1 := DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, Fin d → ℂ)) hs) v
  have h2 := (extChartAt 𝓘(ℝ, Fin d → ℂ) q).left_inv hs
  change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q)
    ((extChartAt 𝓘(ℝ, Fin d → ℂ) q).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) q x))
    (J z ((extChartAt 𝓘(ℝ, Fin d → ℂ) q).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) q x))
      (mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q).symm
        (Set.range 𝓘(ℝ, Fin d → ℂ)) (extChartAt 𝓘(ℝ, Fin d → ℂ) q x)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q) x v))) =
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q) x (J z x v)
  have h3 : (mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q).symm
        (Set.range 𝓘(ℝ, Fin d → ℂ)) (extChartAt 𝓘(ℝ, Fin d → ℂ) q x)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) q) x v) :
        Fin d → ℂ) = v := h1
  rw [h3, h2]

/-- The derivative of a map in a chart. -/
theorem fderiv_extChartAt_comp {u : ℂ → X} {z : ℂ} {q : X}
    (hq : u z ∈ (chartAt (Fin d → ℂ) q).source)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z) :
    DifferentiableAt ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ u) z ∧
      ∀ c : ℂ, fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ u) z c =
        inChart q (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z c) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hq).comp z hu
  refine ⟨h.differentiableAt, fun c => ?_⟩
  have h2 := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hq) hu
  rw [mfderiv_eq_fderiv] at h2
  exact DFunLike.congr_fun h2 c

/-- The coordinates of a differentiable field along a map are differentiable. -/
theorem differentiableAt_inChart {u : ℂ → X} {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {z : ℂ}
    {q : X} (hq : u z ∈ (chartAt (Fin d → ℂ) q).source)
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z ∧
      DifferentiableAt ℝ (fun w => inChart q (ξ w)) z := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := (Bundle.Trivialization.mdifferentiableAt_totalSpace_iff (IB := 𝓘(ℝ, Fin d → ℂ))
    (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) q)
    (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (x₀ := z)
    (by simpa using hq)).1 hξ
  refine ⟨h.1, h.2.differentiableAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [h.1.continuousAt.preimage_mem_nhds
    ((chartAt (Fin d → ℂ) q).open_source.mem_nhds hq)] with w hw
  have h1 := DFunLike.congr_fun
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, Fin d → ℂ)) hw) (ξ w)
  refine h1.symm.trans ?_
  exact (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))
    q).continuousLinearMapAt_apply_of_mem (R := ℝ) (by simpa using hw) (ξ w)

/-- In the chart at its base point a vector is its own coordinates. -/
theorem inChart_self {x : X} (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : inChart x v = v := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := x)
  unfold inChart
  rw [h]
  rfl

/-- The change of charts carries the chart expressions of a family to each other. -/
theorem familyInChart_change
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    {p q x : X} (hp : x ∈ (chartAt (Fin d → ℂ) p).source) (hq : x ∈ (chartAt (Fin d → ℂ) q).source)
    (z : ℂ) : ∀ᶠ e in 𝓝 (extChartAt 𝓘(ℝ, Fin d → ℂ) p x), ∀ v : Fin d → ℂ,
      familyInChart 𝓘(ℝ, Fin d → ℂ) J q
          (z, (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm) e)
          (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm) e v) =
        fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm) e
          (familyInChart 𝓘(ℝ, Fin d → ℂ) J p (z, e) v) := by
  have hs : x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).source := by rwa [extChartAt_source]
  have h1 := (continuousAt_extChartAt_symm' (I := 𝓘(ℝ, Fin d → ℂ)) hs).preimage_mem_nhds
    ((chartAt (Fin d → ℂ) q).open_source.mem_nhds (by
      rwa [(extChartAt 𝓘(ℝ, Fin d → ℂ) p).left_inv hs]))
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, Fin d → ℂ)) p).mem_nhds
    ((extChartAt 𝓘(ℝ, Fin d → ℂ) p).map_source hs), h1] with e he hy v
  obtain ⟨y, hy', rfl⟩ : ∃ y, (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm e = y ∧
      extChartAt 𝓘(ℝ, Fin d → ℂ) p y = e :=
    ⟨_, rfl, (extChartAt 𝓘(ℝ, Fin d → ℂ) p).right_inv he⟩
  have h2 : y ∈ (chartAt (Fin d → ℂ) p).source := by
    rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ), ← hy']
    exact (extChartAt 𝓘(ℝ, Fin d → ℂ) p).map_target he
  rw [Set.mem_preimage, hy'] at hy
  obtain ⟨v, rfl⟩ := exists_inChart_eq h2 v
  rw [fderiv_change_inChart h2 hy, familyInChart_inChart J h2, fderiv_change_inChart h2 hy,
    Function.comp_apply, hy', familyInChart_inChart J hy]

/-- The expression of the linearisation in the chart at `q`. -/
def linearizationIn
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p) (q : X)
    (u : ℂ → X) (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) (z : ℂ) : Fin d → ℂ :=
  fderiv ℝ (fun w => inChart q (ξ w)) z 1 +
    familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, extChartAt 𝓘(ℝ, Fin d → ℂ) q (u z))
      (fderiv ℝ (fun w => inChart q (ξ w)) z Complex.I) +
    fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, e))
      (extChartAt 𝓘(ℝ, Fin d → ℂ) q (u z)) (inChart q (ξ z))
      (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ u) z Complex.I)

/-- The linearisation in the chart at the value of the map. -/
theorem linearization_eq_inChart
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (u : ℂ → X) (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) (z : ℂ) :
    linearization J u ξ z = linearizationIn J (u z) u ξ z := by
  have h1 : ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z), familyInChart 𝓘(ℝ, Fin d → ℂ) J (u z)
      (z, extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)) v = J z (u z) v := fun v => by
    have h2 := familyInChart_inChart J (mem_chart_source (Fin d → ℂ) (u z)) z v
    rwa [inChart_self, inChart_self] at h2
  have h3 := h1 (fderiv ℝ (fun w => inChart (u z) (ξ w)) z Complex.I)
  rw [linearizationIn, inChart_self, h3]
  rfl

/-- **The linearisation in any chart.**  At a solution of the equation the value of the
linearisation has the same expression in every chart. -/
theorem inChart_linearization
    {J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {u : ℂ → X} {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {z : ℂ} {q : X}
    (hq : u z ∈ (chartAt (Fin d → ℂ) q).source)
    (hJ : ∀ q, u z ∈ (chartAt (Fin d → ℂ) q).source → DifferentiableAt ℝ
      (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, e)) (extChartAt 𝓘(ℝ, Fin d → ℂ) q (u z)))
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) z)
    (heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z (1 : ℂ) +
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z Complex.I) = 0) :
    inChart q (linearization J u ξ z) = linearizationIn J q u ξ z := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hp := mem_chart_source (Fin d → ℂ) (u z)
  obtain ⟨hu, hν⟩ := differentiableAt_inChart hp hξ
  obtain ⟨hf, hfd⟩ := fderiv_extChartAt_comp hp hu
  have hψ := contDiffAt_change hp hq
  have hψp := congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) q)
    (extChartAt_to_inv (I := 𝓘(ℝ, Fin d → ℂ)) (u z))
  have hA' := hJ q hq
  rw [← hψp] at hA'
  have hfz : fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) ∘ u) z 1 +
      familyInChart 𝓘(ℝ, Fin d → ℂ) J (u z) (z, extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z))
        (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) ∘ u) z Complex.I) = 0 := by
    rw [hfd, hfd, familyInChart_inChart J hp, inChart_self, inChart_self]
    exact heq
  have h := linearization_change (ψ := extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)).symm) (f := extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) ∘ u)
    (A := fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J (u z) (z, e))
    (A' := fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J q (z, e)) (ν := fun w => inChart (u z) (ξ w))
    (z := z) (mod_cast contDiffAt_infty.1 hψ 2) (hJ (u z) hp) hA' (familyInChart_change J hp hq z)
    hf hν hfz
  -- the image of the field near `z`
  have h1 : (fun w => fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)).symm) ((extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) ∘ u) w)
        (inChart (u z) (ξ w))) =ᶠ[𝓝 z] fun w => inChart q (ξ w) := by
    filter_upwards [hu.continuousAt.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) (u z)).open_source.mem_nhds hp), hu.continuousAt.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) q).open_source.mem_nhds hq)] with w hw hw'
    exact fderiv_change_inChart hw hw' (ξ w)
  have h2 : (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)).symm) ∘
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) ∘ u) =ᶠ[𝓝 z] extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘ u := by
    filter_upwards [hu.continuousAt.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) (u z)).open_source.mem_nhds hp)] with w hw
    exact congrArg _ ((extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)).left_inv (by rwa [extChartAt_source]))
  rw [h1.fderiv_eq, h2.fderiv_eq] at h
  have h3 := congrArg (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) q ∘
    (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)).symm) (extChartAt 𝓘(ℝ, Fin d → ℂ) (u z) (u z)))
    ((inChart_self (linearization J u ξ z)).trans (linearization_eq_inChart J u ξ z))
  rw [fderiv_change_inChart hp hq] at h3
  refine (h3.trans h.symm).trans ?_
  rw [linearizationIn, ← fderiv_change_inChart hp hq (ξ z), ← hψp]
  rfl

/-- **The decay of a field at a vertex in any chart**, for a map that tends to its value there
exponentially with its first derivatives. -/
theorem decaysAt_inChart {u : ℂ → X} {η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {v : ℂ} {p q : X}
    (hv : ‖v‖ = 1) (hp : u v ∈ (chartAt (Fin d → ℂ) p).source)
    (hq : u v ∈ (chartAt (Fin d → ℂ) q).source) (hc : ContinuousWithinAt u (ball 0 1) v)
    (hη : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent
      (fun z => (⟨u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) z)
    (hu : DecaysAt (fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) p (u z) -
      extChartAt 𝓘(ℝ, Fin d → ℂ) p (u v)) v)
    (h : DecaysAt (fun z => inChart p (η z)) v) : DecaysAt (fun z => inChart q (η z)) v := by
  have h1 : ∀ᶠ z in 𝓝[ball 0 1] v, u z ∈ (chartAt (Fin d → ℂ) p).source :=
    hc.preimage_mem_nhdsWithin ((chartAt (Fin d → ℂ) p).open_source.mem_nhds hp)
  have h2 : ∀ᶠ z in 𝓝[ball 0 1] v, u z ∈ (chartAt (Fin d → ℂ) q).source :=
    hc.preimage_mem_nhdsWithin ((chartAt (Fin d → ℂ) q).open_source.mem_nhds hq)
  have h3 := DecaysAt.change hv (mod_cast contDiffAt_infty.1 (contDiffAt_change hp hq) 2)
    (f := extChartAt 𝓘(ℝ, Fin d → ℂ) p ∘ u) (by
      filter_upwards [h1, self_mem_nhdsWithin] with z hz hzb
      exact (fderiv_extChartAt_comp hz (differentiableAt_inChart hz (hη z hzb)).1).1) (by
      filter_upwards [h1, self_mem_nhdsWithin] with z hz hzb
      exact (differentiableAt_inChart hz (hη z hzb)).2) hu h
  refine (decaysAt_congr ?_).1 h3
  filter_upwards [h1, h2] with z hz hz'
  exact fderiv_change_inChart hz hz' (η z)

end Manifold

end Published2.HolomorphicPolygon

end
