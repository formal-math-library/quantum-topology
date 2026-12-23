/-
Kernel vectors of a family of operators with parameters.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Kernel vectors of a family of operators

Let `D p` be a smooth family of operators between Banach spaces and `A s` a linear family of
perturbations.  If at one parameter `D` has a kernel vector `e` and the vectors `A s e` complement
its range, then for nearby `p` there is exactly one small `s` for which `D p - A s` has a kernel
vector, and `s` is a smooth function of `p`.

## Main results

* `FurtherTheory.Faithful.exists_smooth_implicit`: a smooth implicit function, near a point.
* `FurtherTheory.Faithful.exists_kernelFamily`: the family of kernel vectors.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {𝕜 : Type*} [RCLike 𝕜]

section Implicit

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **The smooth implicit function theorem**, with smoothness at all nearby points. -/
theorem exists_smooth_implicit {f : E₁ × E₂ → F} {u : E₁ × E₂}
    (hf : ∀ᶠ v in 𝓝 u, ContDiffAt 𝕜 ∞ f v)
    (hi : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ → E₂, ψ u.1 = u.2 ∧ ∀ᶠ x in 𝓝 u.1, ContDiffAt 𝕜 ∞ ψ x ∧ f (x, ψ x) = f u ∧
      (fderiv 𝕜 f (x, ψ x) ∘L .inr 𝕜 E₁ E₂).IsInvertible := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 := hf.self_of_nhds
  set ψ := h0.implicitFunction hn hi with hψ
  have hψ0 : ψ u.1 = u.2 := h0.implicitFunction_apply_self hn hi
  have hψd : ContDiffAt 𝕜 ∞ ψ u.1 := h0.contDiffAt_implicitFunction hn hi
  have hcont : ∀ᶠ x in 𝓝 u.1, ContinuousAt ψ x :=
    ((hψd.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun x hx => hx.continuousAt
  have hgraph : Tendsto (fun x => (x, ψ x)) (𝓝 u.1) (𝓝 u) := by
    have h := (continuousAt_id (x := u.1)).prodMk hψd.continuousAt
    rw [ContinuousAt, id, hψ0] at h
    exact h
  have hinv : ∀ᶠ v in 𝓝 u, (fderiv 𝕜 f v ∘L .inr 𝕜 E₁ E₂).IsInvertible := by
    have hc : ContinuousAt (fun v => fderiv 𝕜 f v ∘L .inr 𝕜 E₁ E₂) u :=
      ((h0.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_comp continuousAt_const
    obtain ⟨M, hM⟩ := hi
    have hO := (ContinuousLinearEquiv.nhds M)
    rw [hM] at hO
    filter_upwards [hc hO] with v hv using hv
  refine ⟨ψ, hψ0, ?_⟩
  filter_upwards [hgraph.eventually hf, hgraph.eventually hinv, hcont,
    (h0.eventually_apply_implicitFunction hn hi).eventually_nhds] with x hx hix hcx hex
  refine ⟨?_, hex.self_of_nhds, hix⟩
  have h1 := hx.eventually_apply_eq_iff_implicitFunction hn hix
  have hg : Tendsto (fun y => (y, ψ y)) (𝓝 x) (𝓝 (x, ψ x)) := continuousAt_id.prodMk hcx
  refine (hx.contDiffAt_implicitFunction hn hix).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually h1, hex] with y hy hey
  exact (hy.1 (hey.trans hex.self_of_nhds.symm)).symm

end Implicit

variable {P W Y S : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] [CompleteSpace Y] [NormedAddCommGroup S] [NormedSpace 𝕜 S] [CompleteSpace S]

/-- **Kernel vectors of a family of operators.**  Let `e` be a kernel vector of `D p₀`, normalised
by a functional `l`, such that the vectors `A s e` complement the image of the kernel of `l`.  Then
for `p` near `p₀` there are `ζ p` and a kernel vector `X p` of `D p - A (ζ p)`, smooth in `p`, and
the vectors `A s (X p)` with `s ≠ 0` are not in the range of this operator. -/
theorem exists_kernelFamily {D : P → W →L[𝕜] Y} {A : S →L[𝕜] W →L[𝕜] Y} {p₀ : P} {e : W}
    {l : W →L[𝕜] 𝕜} (hD : ∀ᶠ p in 𝓝 p₀, ContDiffAt 𝕜 ∞ D p) (he : D p₀ e = 0) (hl : l e = 1)
    (hbij : Function.Bijective fun x : LinearMap.ker l.toLinearMap × S => D p₀ x.1 - A x.2 e) :
    ∃ (X : P → W) (ζ : P → S), X p₀ = e ∧ ζ p₀ = 0 ∧ ∀ᶠ p in 𝓝 p₀, ContDiffAt 𝕜 ∞ X p ∧
      ContDiffAt 𝕜 ∞ ζ p ∧ D p (X p) = A (ζ p) (X p) ∧
        ∀ E s, D p E - A (ζ p) E = A s (X p) → s = 0 := by
  set K := LinearMap.ker l.toLinearMap with hK
  have hKc : IsClosed (K : Set W) := l.isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  let f : P × K × S → Y := fun v => D v.1 (e + v.2.1) - A v.2.2 (e + v.2.1)
  -- the derivative in the last two variables
  let L : P × K × S → K × S →L[𝕜] Y := fun v =>
    (D v.1 - A v.2.2) ∘L K.subtypeL ∘L .fst 𝕜 K S - (A.flip (e + v.2.1)) ∘L .snd 𝕜 K S
  have hx : ∀ v : K × S, HasFDerivAt (fun x : K × S => e + (x.1 : W))
      (K.subtypeL ∘L .fst 𝕜 K S) v := fun v =>
    ((K.subtypeL ∘L .fst 𝕜 K S).hasFDerivAt).const_add e
  have hf : ∀ v, ContDiffAt 𝕜 ∞ D v.1 → ContDiffAt 𝕜 ∞ f v := fun v hv => by
    have h1 : ContDiffAt 𝕜 ∞ (fun v : P × K × S => e + (v.2.1 : W)) v :=
      contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp v contDiffAt_snd.fst)
    exact ((hv.comp v contDiffAt_fst).clm_apply h1).sub
      ((A.contDiff.contDiffAt.comp v contDiffAt_snd.snd).clm_apply h1)
  have hL : ∀ v, ContDiffAt 𝕜 ∞ D v.1 → fderiv 𝕜 f v ∘L .inr 𝕜 P (K × S) = L v := fun v hv => by
    have h1 : HasFDerivAt (fun x : K × S => f (v.1, x)) (fderiv 𝕜 f v ∘L .inr 𝕜 P (K × S)) v.2 :=
      HasFDerivAt.comp (g := f) (f := fun x => (v.1, id x)) v.2
        ((hf v hv).differentiableAt (by simp)).hasFDerivAt
        ((hasFDerivAt_const v.1 v.2).prodMk (hasFDerivAt_id v.2))
    refine h1.unique ((((D v.1).hasFDerivAt.comp v.2 (hx v.2)).sub
      ((A.hasFDerivAt.comp v.2 hasFDerivAt_snd).clm_apply (hx v.2))).congr_fderiv ?_)
    ext x <;> simp [L]
  have h0 : (L (p₀, 0, 0)).IsInvertible := by
    have hb : Function.Bijective (L (p₀, 0, 0)) := by
      convert hbij using 2 with x
      simp [L]
    exact ⟨.ofBijective (L (p₀, 0, 0)) (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2), ContinuousLinearMap.ext fun x => rfl⟩
  obtain ⟨ψ, hψ0, hψ⟩ := exists_smooth_implicit (f := f) (u := (p₀, 0, 0))
    ((continuousAt_fst.eventually hD).mono fun v hv => hf v hv) (by
      rw [hL _ hD.self_of_nhds]
      exact h0)
  have hf0 : f (p₀, 0, 0) = 0 := by simp [f, he]
  refine ⟨fun p => e + (ψ p).1, fun p => (ψ p).2, by simp [hψ0], by simp [hψ0], ?_⟩
  filter_upwards [hψ, hD] with p ⟨hp, hfp, hip⟩ hDp
  refine ⟨contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp p hp.fst), hp.snd,
    sub_eq_zero.1 (hfp.trans hf0), fun E s hE => ?_⟩
  rw [hL _ hDp] at hip
  have hlX : l (e + (ψ p).1) = 1 := by
    rw [map_add, hl, show l (ψ p).1 = 0 from (ψ p).1.2, add_zero]
  let k : K := ⟨E - l E • (e + (ψ p).1), by
    simp only [hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, hlX,
      smul_eq_mul, mul_one, sub_self]⟩
  have hk : L (p, ψ p) (k, s) = 0 := by
    have e1 : D p (e + (ψ p).1) = A (ψ p).2 (e + (ψ p).1) := sub_eq_zero.1 (hfp.trans hf0)
    simp only [L, k, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply, map_sub, map_smul,
      ContinuousLinearMap.flip_apply, e1, ← hE]
    module
  exact congrArg Prod.snd (hip.injective (hk.trans (map_zero _).symm))

omit [CompleteSpace P] [CompleteSpace W] [CompleteSpace Y] [CompleteSpace S] in
/-- The derivative of the equation of a family of kernel vectors, along a line on which the
operators change linearly. -/
theorem fderiv_kernelFamily {D : P → W →L[𝕜] Y} {A : S →L[𝕜] W →L[𝕜] Y} {X : P → W} {ζ : P → S}
    {p v : P} {Q : W →L[𝕜] Y} (hX : DifferentiableAt 𝕜 X p) (hζ : DifferentiableAt 𝕜 ζ p)
    (he : ∀ᶠ q in 𝓝 p, D q (X q) = A (ζ q) (X q))
    (hQ : ∀ (t : 𝕜) x, D (p + t • v) x = D p x + t • Q x) :
    D p (fderiv 𝕜 X p v) + Q (X p) =
      A (fderiv 𝕜 ζ p v) (X p) + A (ζ p) (fderiv 𝕜 X p v) := by
  let c : 𝕜 → P := fun t => p + t • v
  have hc0 : c 0 = p := by simp [c]
  have hc : HasDerivAt c v 0 :=
    (((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add p).congr_deriv (one_smul _ _)
  have hXc := hX.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hζc := hζ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have h1 := ((D p).hasFDerivAt.comp_hasDerivAt 0 hXc).add
    ((hasDerivAt_id (0 : 𝕜)).smul (Q.hasFDerivAt.comp_hasDerivAt 0 hXc))
  have h2 := (A.hasFDerivAt.comp_hasDerivAt 0 hζc).clm_apply hXc
  have h4 := hc.continuousAt.tendsto
  rw [hc0] at h4
  have h3 := h1.unique (h2.congr_of_eventuallyEq ((h4.eventually he).mono fun t ht =>
    (hQ t (X (c t))).symm.trans ht))
  simpa [hc0] using h3

end FurtherTheory.Faithful
