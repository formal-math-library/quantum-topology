/-
The plaques of a Lipschitz foliation in a tube about a closed curve in a leaf.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Glue
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Tube
import Mathlib.Analysis.ODE.Gronwall

/-!
# Plaques in a tube

A leaf in a tube, cut open along a disc, is a graph.  A plaque that meets this graph is contained in
it near the common point, as both are tangent to the kernel of a Lipschitz form and graphs with this
property are unique.

## Main results

* `FurtherProofs.TautFoliation.IsLeafHeight.eventually_eq`: the plaques are in the graphs.
-/

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A function that vanishes at a point vanishes near it if its derivative is bounded by a multiple
of the function. -/
theorem eventually_eq_zero_of_norm_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : E → F} {u₀ : E} {K : ℝ} (h0 : d u₀ = 0)
    (hd : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ d u ∧ ‖fderiv ℝ d u‖ ≤ K * ‖d u‖) :
    ∀ᶠ u in 𝓝 u₀, d u = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hd
  filter_upwards [Metric.ball_mem_nhds u₀ hr] with u hu
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, u₀ + s • (u - u₀) ∈ Metric.ball u₀ r := fun s hs =>
    (convex_ball u₀ r).add_smul_sub_mem (Metric.mem_ball_self hr) hu hs
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => d (u₀ + s • (u - u₀)))
      (fderiv ℝ d (u₀ + s • (u - u₀)) (u - u₀)) s := fun s hs => by
    refine (hball _ (hmem s hs)).1.hasFDerivAt.comp_hasDerivAt s ?_
    simpa using ((hasDerivAt_id s).smul_const (u - u₀)).const_add u₀
  have h1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K * ‖u - u₀‖)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simpa using h0)
    (fun s hs => ?_) 1 (right_mem_Icc.2 zero_le_one)
  · simpa using h1
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (hball _ (hmem s (Ico_subset_Icc_self hs))).2
      (norm_nonneg (u - u₀))
    linarith

/-- Two vectors with the same horizontal part, in the kernels of two forms, differ by the difference
of the forms. -/
theorem abs_sub_le_of_apply_eq_zero {B B' : Space3 [⋀^Fin 1]→L[ℝ] ℝ} {q r : Space3}
    (hB' : B' (fun _ => EuclideanSpace.single 2 1) = 1) (h0 : q 0 = r 0) (h1 : q 1 = r 1)
    (hq : B (fun _ => q) = 0) (hr : B' (fun _ => r) = 0) :
    |q 2 - r 2| ≤ ‖B' - B‖ * ‖q‖ := by
  have h2 : q = r + (q 2 - r 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [h0, h1]
  have h3 : B' (fun _ => q) = q 2 - r 2 := by
    have h : ∀ v, B' (fun _ => v) = (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := Space3) (F := ℝ) (0 : Fin 1)).symm B' v := fun _ => rfl
    rw [h, h2, map_add, map_smul, ← h, ← h, hr, hB', zero_add, smul_eq_mul, mul_one, ← h2]
  have h4 := (B' - B).le_opNorm fun _ => q
  rw [ContinuousAlternatingMap.sub_apply, h3, hq, sub_zero, Real.norm_eq_abs] at h4
  simpa using h4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {S : Set (OpenPartialHomeomorph M (Plane × Line))}
  {Z : (x : M) → TangentSpace (𝓡 3) x} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {γ : ℝ → M}

/-- A plaque that meets a leaf of the tube is contained in it near the common point. -/
theorem IsLeafHeight.eventually_eq (h : IsLipschitzFoliation S Z α) {ε : ℝ} {X : Space3 → M}
    (hX : IsTube o Z α γ ε X) {ρ : ℝ} {L : ℝ≥0} {w : ℝ → ℝ → ℝ → ℝ} (hw : IsLeafHeight α ε X ρ L w)
    (hρ : ρ ≤ ε) {t y l : ℝ} (ht : t ∈ Ioo (-ρ) (1 + ρ)) (hy : y ∈ Ioo (-ρ) ρ) (hl : l ∈ Ioo (-ρ) ρ)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S)
    (hx : X !₂[t, y, w t y l] ∈ φ.source) :
    ∀ᶠ z in 𝓝 (!₂[t, y, w t y l] : Space3),
      (φ (X z)).2 = (φ (X !₂[t, y, w t y l])).2 → z 2 = w (z 0) (z 1) l := by
  set z₀ : Space3 := !₂[t, y, w t y l] with hz₀
  obtain ⟨f, hf, hfz, hXf, hfX, -⟩ := exists_localInverse hX.contMDiff
    (hX.preservesAt t y (Ioo_subset_Ioo (neg_le_neg hρ) hρ hy) _ (hw.mem t ht y hy l hl))
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_pullbackForm hX.contMDiff h.isLipschitzAt z₀
  set p := φ (X z₀) with hp
  have hpt : p ∈ φ.target := φ.map_source hx
  let P : Plane → Space3 := fun u => f (φ.symm (u, p.2))
  let W : ℝ × ℝ → ℝ := fun q => w q.1 q.2 l
  have hsymm : φ.symm (p.1, p.2) = X z₀ := φ.left_inv hx
  have hP0 : P p.1 = z₀ := (congrArg f hsymm).trans hfz
  have hP0' : ∀ i, P p.1 i = z₀ i := fun i => by rw [hP0]
  have hXα : ∀ z v : Space3, pullbackForm X α z (fun _ => v) =
      α (X z) fun _ => mfderiv (𝓡 3) (𝓡 3) X z v := fun _ _ => rfl
  have hP : ContDiffAt ℝ ∞ P p.1 :=
    ((hsymm ▸ hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (φ.symm (p.1, p.2))).comp p.1
      (h.contMDiffAt_plaque φ hφ p hpt)).contDiffAt
  have hW : ContDiffAt ℝ ∞ W (P p.1 0, P p.1 1) := by
    rw [hP0]
    exact hw.contDiffAt t ht y hy l hl
  have hd : ∀ᶠ u in 𝓝 p.1, P u 2 - W (P u 0, P u 1) = 0 := by
    refine eventually_eq_zero_of_norm_fderiv_le (K := K * (‖fderiv ℝ P p.1‖ + 1)) ?_ ?_
    · rw [hP0]; simp [W, hz₀]
    · have hsc : ContinuousAt (fun u => φ.symm (u, p.2)) p.1 :=
        (h.contMDiffAt_plaque φ hφ p hpt).continuousAt
      have h1 : ∀ᶠ u in 𝓝 p.1, (u, p.2) ∈ φ.target :=
        (φ.open_target.preimage (by fun_prop : Continuous fun u : Plane => (u, p.2))).mem_nhds hpt
      have h2 : ∀ᶠ u in 𝓝 p.1, X (P u) = φ.symm (u, p.2) := hsc.eventually (hsymm.symm ▸ hXf)
      have hc : ∀ i, ContinuousAt (fun u => P u i) p.1 := fun i =>
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).continuous.continuousAt.comp hP.continuousAt
      have hcW : ContinuousAt (fun u => W (P u 0, P u 1)) p.1 :=
        ContinuousAt.comp (f := fun u => (P u 0, P u 1)) hW.continuousAt ((hc 0).prodMk (hc 1))
      have h3 : ∀ᶠ u in 𝓝 p.1, P u ∈ U := hP.continuousAt.eventually (hP0.symm ▸ hU)
      have h4 : ∀ᶠ u in 𝓝 p.1, !₂[P u 0, P u 1, W (P u 0, P u 1)] ∈ U := by
        have h9 : ContinuousAt (fun u => (!₂[P u 0, P u 1, W (P u 0, P u 1)] : Space3)) p.1 := by
          refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
          fin_cases i
          exacts [hc 0, hc 1, hcW]
        refine h9.eventually ?_
        show U ∈ 𝓝 (!₂[P p.1 0, P p.1 1, W (P p.1 0, P p.1 1)] : Space3)
        rw [hP0]
        exact hU
      have h5 : ∀ᶠ u in 𝓝 p.1, P u 0 ∈ Ioo (-ρ) (1 + ρ) :=
        (hc 0).eventually (isOpen_Ioo.mem_nhds (show P p.1 0 ∈ _ from (hP0' 0).symm ▸ ht))
      have h6 : ∀ᶠ u in 𝓝 p.1, P u 1 ∈ Ioo (-ρ) ρ :=
        (hc 1).eventually (isOpen_Ioo.mem_nhds (show P p.1 1 ∈ _ from (hP0' 1).symm ▸ hy))
      have h7 : ∀ᶠ u in 𝓝 p.1, ‖fderiv ℝ P u‖ < ‖fderiv ℝ P p.1‖ + 1 :=
        (hP.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt continuousAt_const
          (lt_add_one _)
      have h8 : ∀ᶠ u in 𝓝 p.1, DifferentiableAt ℝ P u :=
        ((hP.of_le (m := 1) (by simp)).eventually (by simp)).mono fun u hu =>
          hu.differentiableAt one_ne_zero
      filter_upwards [h1, h2.eventually_nhds, h3, h4, h5, h6, h7, h8] with u h1 h2 h3 h4 h5 h6 h7 h8
      have hWu : HasFDerivAt W (fderiv ℝ W (P u 0, P u 1)) (P u 0, P u 1) :=
        ((hw.contDiffAt _ h5 _ h6 l hl).differentiableAt (by simp)).hasFDerivAt
      have hPi : ∀ i, HasFDerivAt (fun u => P u i)
          ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) ∘L fderiv ℝ P u) u := fun i =>
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp u h8.hasFDerivAt
      have hD : HasFDerivAt (fun u => P u 2 - W (P u 0, P u 1)) _ u :=
        (hPi 2).sub (HasFDerivAt.comp (f := fun u => (P u 0, P u 1)) u hWu
          ((hPi 0).prodMk (hPi 1)))
      refine ⟨hD.differentiableAt, ?_⟩
      rw [hD.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hq : pullbackForm X α (P u) (fun _ => fderiv ℝ P u v) = 0 := by
        have h9 : mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => φ.symm (u, p.2)) u =
            (mfderiv (𝓡 3) (𝓡 3) X (P u)).comp (mfderiv 𝓘(ℝ, Plane) (𝓡 3) P u) := by
          rw [← mfderiv_comp u ((hX.contMDiff _).mdifferentiableAt (by simp))
            h8.mdifferentiableAt]
          exact (Filter.EventuallyEq.mfderiv_eq h2).symm
        have h10 : ∀ x, x = φ.symm (u, p.2) → ∀ v' : Space3,
            v' = mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => φ.symm (u, p.2)) u v →
              α x (fun _ => v') = 0 := by
          rintro _ rfl _ rfl
          exact h.apply_plaque φ hφ (u, p.2) h1 v
        refine (hXα _ _).trans (h10 _ h2.self_of_nhds _ ?_)
        rw [h9, mfderiv_eq_fderiv]
        rfl
      refine (abs_sub_le_of_apply_eq_zero (q := fderiv ℝ P u v) (r := !₂[fderiv ℝ P u v 0,
        fderiv ℝ P u v 1, fderiv ℝ W (P u 0, P u 1) (fderiv ℝ P u v 0, fderiv ℝ P u v 1)])
        (B' := pullbackForm X α !₂[P u 0, P u 1, W (P u 0, P u 1)]) ?_ rfl rfl hq
        (hw.apply_eq_zero _ h5 _ h6 l hl _ _)).trans ?_
      · refine (hXα _ _).trans ?_
        rw [hX.mfderiv_apply]
        exact h.apply_eq_one _
      · have h9 := hK.norm_sub_le h4 h3
        have h10 : ‖(!₂[P u 0, P u 1, W (P u 0, P u 1)] : Space3) - P u‖ =
            ‖P u 2 - W (P u 0, P u 1)‖ := by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs, abs_sub_comm]
        rw [h10] at h9
        calc _ ≤ K * ‖P u 2 - W (P u 0, P u 1)‖ * ((‖fderiv ℝ P p.1‖ + 1) * ‖v‖) := by
              gcongr
              exact ((fderiv ℝ P u).le_opNorm v).trans (by gcongr)
          _ = _ := by ring
  have h1 : ContinuousAt (fun z => φ (X z)) z₀ :=
    (φ.continuousAt hx).comp hX.contMDiff.continuous.continuousAt
  filter_upwards [hfX, (continuous_fst.continuousAt.comp h1).eventually hd,
    hX.contMDiff.continuous.continuousAt.eventually (φ.open_source.mem_nhds hx)] with z h2 h3 h4 h5
  have h6 : P (φ (X z)).1 = z := by
    show f (φ.symm ((φ (X z)).1, p.2)) = z
    rw [← h5, Prod.mk.eta, φ.left_inv h4, h2]
  have h7 := sub_eq_zero.1 h3
  simpa [h6] using h7

end FurtherProofs.TautFoliation
