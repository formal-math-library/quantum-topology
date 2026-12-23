/-
The derivative of an injective map of class C¹ is injective somewhere.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Basic

/-!
# Injective maps have an injective derivative somewhere

Let `f` be continuously differentiable and injective on a non-empty open set.  At a point where the
rank of the derivative is maximal the derivative is injective: otherwise `f` would be constant on a
curve.

## Main result

* `LaszloVacuum.exists_injective_fderiv`
-/

open Set Filter Function
open scoped Topology

namespace LaszloVacuum

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If the rank of the derivative near a point is at most that at the point, and the derivative
there is not injective, the map is constant along a curve through the point that is not constant. -/
theorem exists_curve {f : E → F} {x₀ : E} (hf : ContDiffAt 𝕜 1 f x₀) {k : E} (hk : k ≠ 0)
    (hk0 : fderiv 𝕜 f x₀ k = 0) (hr : ∀ᶠ x in 𝓝 x₀,
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f x).toLinearMap) ≤
        Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f x₀).toLinearMap)) :
    ∃ γ : 𝕜 → E, γ 0 = x₀ ∧ ContinuousAt γ 0 ∧
      ∀ᶠ t in 𝓝 0, f (γ t) = f x₀ ∧ (t ≠ 0 → γ t ≠ x₀) := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let A : E →L[𝕜] F := fderiv 𝕜 f x₀
  let R : Submodule 𝕜 F := LinearMap.range A.toLinearMap
  let K : Submodule 𝕜 E := LinearMap.ker A.toLinearMap
  obtain ⟨pr, hpr⟩ := Submodule.ClosedComplemented.of_finiteDimensional R
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  let h : E → R × K := fun x => (pr (f x), π x)
  let h' : E → E →L[𝕜] R × K := fun x => (pr ∘L fderiv 𝕜 f x).prod π
  have hinj : Injective (h' x₀) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : A v = 0 :=
      congrArg Subtype.val ((hpr ⟨A v, v, rfl⟩).symm.trans (congrArg Prod.fst hv))
    exact congrArg Subtype.val ((hπ ⟨v, h1⟩).symm.trans (congrArg Prod.snd hv))
  let e' : E ≃L[𝕜] R × K := (LinearEquiv.ofInjectiveOfFinrankEq (h' x₀).toLinearMap hinj (by
    rw [Module.finrank_prod]
    exact (LinearMap.finrank_range_add_finrank_ker A.toLinearMap).symm)).toContinuousLinearEquiv
  have he' : (e' : E →L[𝕜] R × K) = h' x₀ := ContinuousLinearMap.ext fun _ => rfl
  have hd : ∀ x, DifferentiableAt 𝕜 f x → HasFDerivAt h (h' x) x := fun x hx =>
    (pr.hasFDerivAt.comp x hx.hasFDerivAt).prodMk π.hasFDerivAt
  have hh : ContDiffAt 𝕜 1 h x₀ :=
    (pr.contDiff.contDiffAt.comp x₀ hf).prodMk π.contDiff.contDiffAt
  have hh₀ : HasFDerivAt h (e' : E →L[𝕜] R × K) x₀ :=
    he' ▸ hd x₀ (hf.differentiableAt one_ne_zero)
  let e := hh.toOpenPartialHomeomorph h hh₀ one_ne_zero
  have hs : x₀ ∈ e.source := hh.mem_toOpenPartialHomeomorph_source hh₀ one_ne_zero
  -- near the point the derivative of `h` is invertible, and `pr` loses nothing of that of `f`
  have hev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt 𝕜 f x ∧
      ∃ l : E ≃L[𝕜] R × K, (l : E →L[𝕜] R × K) = h' x ∧
        ∀ v, pr (fderiv 𝕜 f x v) = 0 → fderiv 𝕜 f x v = 0 := by
    have h1 : ContinuousAt (fderiv 𝕜 h) x₀ := (hh.fderiv_right (m := 0) (by simp)).continuousAt
    filter_upwards [hr, hf.eventually (by simp),
      h1.eventually (ContinuousLinearEquiv.isOpen.eventually_mem ⟨e', hh₀.fderiv.symm⟩)]
      with x hx hfx ⟨l, hl⟩
    rw [(hd x (hfx.differentiableAt one_ne_zero)).fderiv] at hl
    refine ⟨hfx.differentiableAt one_ne_zero, l, hl, fun v hv => ?_⟩
    let B := fderiv 𝕜 f x
    have hx' : Module.finrank 𝕜 (LinearMap.range B.toLinearMap) ≤ Module.finrank 𝕜 R := hx
    let p : LinearMap.range B.toLinearMap →ₗ[𝕜] R :=
      pr.toLinearMap ∘ₗ (LinearMap.range B.toLinearMap).subtype
    have hsurj : Surjective p := fun y => by
      obtain ⟨w, hw⟩ := l.surjective (y, 0)
      refine ⟨⟨B w, w, rfl⟩, ?_⟩
      have h2 := congrArg Prod.fst (DFunLike.congr_fun hl w)
      exact h2.symm.trans (congrArg Prod.fst hw)
    have hpi : Injective p := by
      have h2 := LinearMap.finrank_range_add_finrank_ker p
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
      exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
    have h3 : (⟨B v, v, rfl⟩ : LinearMap.range B.toLinearMap) = 0 := hpi (by
      rw [map_zero]
      exact hv)
    exact congrArg Subtype.val h3
  -- the curve on which `h` moves in the direction of the kernel only
  let c : 𝕜 → R × K := fun t => h x₀ + t • (0, ⟨k, hk0⟩)
  have hc : ∀ t, HasDerivAt c (0, ⟨k, hk0⟩) t := fun t =>
    (((hasDerivAt_id t).smul_const _).const_add _).congr_deriv (one_smul _ _)
  have hc0 : c 0 = e x₀ := by
    show h x₀ + (0 : 𝕜) • _ = h x₀
    rw [zero_smul, add_zero]
  have hγ0 : e.symm (c 0) = x₀ := by rw [hc0, e.left_inv hs]
  have hcont : ContinuousAt (fun t => e.symm (c t)) 0 :=
    ContinuousAt.comp (g := e.symm) (hc0 ▸ e.continuousAt_symm (e.map_source hs))
      (hc 0).continuousAt
  have hcont' : Tendsto (fun t => e.symm (c t)) (𝓝 0) (𝓝 x₀) := by
    simpa only [hγ0] using hcont.tendsto
  have ht : ∀ᶠ t in 𝓝 (0 : 𝕜), c t ∈ e.target :=
    (hc 0).continuousAt.eventually (e.open_target.mem_nhds (hc0 ▸ e.map_source hs))
  have hev' : ∀ᶠ t in 𝓝 (0 : 𝕜), HasDerivAt (fun t => f (e.symm (c t))) 0 t := by
    filter_upwards [ht, hcont'.eventually hev] with t h1 ⟨h2, l, hl, h3⟩
    have h4 : HasFDerivAt e (l : E →L[𝕜] R × K) (e.symm (c t)) := hl ▸ hd _ h2
    have h5 := (e.hasFDerivAt_symm h1 h4).comp_hasDerivAt t (hc t)
    refine (h2.hasFDerivAt.comp_hasDerivAt t h5).congr_deriv (h3 _ ?_)
    have h6 := congrArg Prod.fst (DFunLike.congr_fun hl (l.symm (0, ⟨k, hk0⟩)))
    exact h6.symm.trans (congrArg Prod.fst (l.apply_symm_apply _))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev'.and ht)
  refine ⟨fun t => e.symm (c t), hγ0, hcont, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t hmem
  refine ⟨?_, fun ht0 h1 => ?_⟩
  · have h1 := (convex_ball (0 : 𝕜) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs => (hball s hs).1.hasDerivWithinAt) (fun _ _ => norm_zero.le)
      (Metric.mem_ball_self hδ) hmem
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hγ0] at h1
    exact h1
  · have h2 : c t = c 0 := by
      rw [hc0, ← h1, e.right_inv (hball t hmem).2]
    have h3 : t • ((0, ⟨k, hk0⟩) : R × K) = 0 := by
      simpa [c] using h2
    exact hk (congrArg (fun y : R × K => (y.2 : E)) ((smul_eq_zero.1 h3).resolve_left ht0))

/-- **An injective map of class `C¹` has an injective derivative somewhere.** -/
theorem exists_injective_fderiv {f : E → F} {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hf : ContDiffOn 𝕜 1 f U) (hinj : InjOn f U) : ∃ x ∈ U, Injective (fderiv 𝕜 f x) := by
  let r : E → ℕ := fun x => Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 f x).toLinearMap)
  have hb : ∀ x, r x ≤ Module.finrank 𝕜 E := fun x => LinearMap.finrank_range_le _
  obtain ⟨x₀, hx₀, hmax⟩ : ∃ x₀ ∈ U, ∀ x ∈ U, r x ≤ r x₀ := by
    have hfin : (r '' U).Finite := (Set.finite_Iic (Module.finrank 𝕜 E)).subset (by
      rintro _ ⟨x, -, rfl⟩
      exact hb x)
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, h⟩ := hfin.exists_maximal (hne.image r)
    exact ⟨x₀, hx₀, fun x hx => (le_total (r x) (r x₀)).elim id fun h' => h ⟨x, hx, rfl⟩ h'⟩
  refine ⟨x₀, hx₀, (injective_iff_map_eq_zero _).2 fun k hk0 => ?_⟩
  by_contra hk
  obtain ⟨γ, hγ0, hγc, hγ⟩ := exists_curve (hf.contDiffAt (hU.mem_nhds hx₀)) hk hk0
    ((hU.eventually_mem hx₀).mono hmax)
  have hmem : ∀ᶠ t in 𝓝 (0 : 𝕜), γ t ∈ U := hγc.eventually (by
    rw [hγ0]
    exact hU.eventually_mem hx₀)
  obtain ⟨t, ht, ht0⟩ := ((hγ.and hmem).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (a := (0 : 𝕜)) (s := {0}ᶜ))).exists
  exact ht.1.2 ht0 (hinj ht.2 hx₀ ht.1.1)

end LaszloVacuum
