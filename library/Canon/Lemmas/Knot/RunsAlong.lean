/-
Curves that run along a link.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Curves along a link

A curve runs along a link at a time if it is near this time a component of the link, in a
parametrisation of positive speed.

## Main definitions

* `Knot.Link.RunsAlong L γ s`: the curve `γ` runs along the link `L` at the time `s`.

## Main results

* `Knot.Link.exists_smoothParameter`: near a point of a link its parameter is a smooth function.
-/

open Filter Set Function
open scoped Manifold ContDiff Topology

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Each point of a link belongs to one component. -/
theorem eq_of_mem_range (L : Link I M n) {x : M} {a a' : Fin n} (h : x ∈ range (L a))
    (h' : x ∈ range (L a')) : a = a' :=
  (L.injective (h.choose_spec.trans h'.choose_spec.symm)).1

/-- The curve `γ` runs along the link `L` at the time `s`: near this time it is a component of `L`,
in a parametrisation of positive speed. -/
def RunsAlong (L : Link I M n) (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ (a : Fin n) (φ : ℝ → ℝ), 0 < deriv φ s ∧ ∀ᶠ t in 𝓝 s, γ t = L a (φ t)

theorem RunsAlong.congr {L : Link I M n} {γ γ' : ℝ → M} {s : ℝ} (h : L.RunsAlong γ s)
    (e : γ' =ᶠ[𝓝 s] γ) : L.RunsAlong γ' s := by
  obtain ⟨a, φ, hφ, hγ⟩ := h
  exact ⟨a, φ, hφ, e.trans hγ⟩

/-- A curve that runs along a link does so in other parametrisations of positive speed. -/
theorem RunsAlong.comp_of_deriv_pos {L : Link I M n} {γ : ℝ → M} {σ : ℝ → ℝ} {s : ℝ}
    (h : L.RunsAlong γ (σ s)) (hσ : 0 < deriv σ s) : L.RunsAlong (γ ∘ σ) s := by
  obtain ⟨a, φ, hφ, hγ⟩ := h
  have hd := differentiableAt_of_deriv_ne_zero hσ.ne'
  refine ⟨a, φ ∘ σ, ?_, hd.continuousAt.eventually hγ⟩
  rw [deriv_comp s (differentiableAt_of_deriv_ne_zero hφ.ne') hd]
  exact mul_pos hφ hσ

/-- The parameter of a link near one of its points, as a smooth function on the manifold. -/
theorem exists_smoothParameter (L : Link I M n) (a : Fin n) (s : ℝ) :
    ∃ h : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h (L a s) ∧ (∀ᶠ t in 𝓝 s, h (L a t) = t) ∧
      ∀ᶠ x in 𝓝 (L a s), x ∈ L.carrier → L a (h x) = x := by
  have := L.isManifold
  have := L.t2Space
  have hc := L.contMDiff a
  let c : ℝ → E := extChartAt I (L a s) ∘ L a
  have hcs : ContDiffAt ℝ ∞ c s := ((contMDiffAt_extChartAt' (I := I) (n := ∞)
    (mem_chart_source H (L a s))).comp s hc.contMDiffAt).contDiffAt
  let c' : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (L a) s
  have hcd : HasFDerivAt c c' s := by
    have h := (hc.mdifferentiableAt (x := s) (by simp)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id] at h
    exact hasFDerivWithinAt_univ.1 h
  have hc0 : c' 1 ≠ 0 := fun h => L.mfderiv_ne_zero a s
    (ContinuousLinearMap.ext_ring h : c' = 0)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hc0
  let r : M → ℝ := ℓ ∘ extChartAt I (L a s)
  have hrM : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ r (L a s) := ℓ.contMDiff.contMDiffAt.comp (L a s)
    (contMDiffAt_extChartAt' (mem_chart_source H (L a s)))
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hℓ)
  have hr : ContDiffAt ℝ ∞ (r ∘ L a) s := ℓ.contDiff.contDiffAt.comp s hcs
  have hrd : HasFDerivAt (r ∘ L a) (e : ℝ →L[ℝ] ℝ) s := by
    have h : (e : ℝ →L[ℝ] ℝ) = ℓ.comp c' := ContinuousLinearMap.ext_ring (by simp [e])
    rw [h]
    exact ℓ.hasFDerivAt.comp s hcd
  have hinv := (hr.hasStrictFDerivAt' hrd (by simp)).eventually_left_inverse
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (hr.localInverse hrd (by simp)) (r (L a s)) :=
    (hr.to_localInverse hrd (by simp)).contMDiffAt
  refine ⟨hr.localInverse hrd (by simp) ∘ r, hg.comp (L a s) hrM, hinv, ?_⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hinv
  let K : Set M := ⋃ b, L b '' (Icc (s - Real.pi) (s + Real.pi) ∩ {t | a = b → δ ≤ dist t s})
  have hK : IsClosed K := (isCompact_iUnion fun b => (isCompact_Icc.inter_right (by
    by_cases h : a = b
    · simpa [h] using isClosed_le continuous_const (continuous_id.dist continuous_const)
    · simp [h])).image (L.contMDiff b).continuous).isClosed
  have hsK : L a s ∉ K := fun hs => by
    obtain ⟨b, t, ⟨⟨h₁, h₂⟩, h₃⟩, ht⟩ := mem_iUnion.1 hs
    obtain ⟨rfl, m, hm⟩ := L.injective ht
    obtain rfl : m = 0 := by
      have h : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [← hm, abs_lt]
        constructor <;> linarith [Real.pi_pos]
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)
    rw [Int.cast_zero, zero_mul, sub_eq_zero] at hm
    exact hδ.not_ge ((h₃ rfl).trans_eq (by rw [hm, dist_self]))
  filter_upwards [hK.isOpen_compl.mem_nhds hsK] with x hx hxL
  obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hxL
  obtain ⟨y, hy, hty⟩ := (L.periodic b).exists_mem_Ico Real.two_pi_pos t (s - Real.pi)
  rw [hty] at hx ⊢
  obtain ⟨rfl, hys⟩ : a = b ∧ dist y s < δ := by
    by_contra h
    exact hx (mem_iUnion.2 ⟨b, y, ⟨⟨hy.1, by linarith [hy.2]⟩, fun hab =>
      not_lt.1 fun hlt => h ⟨hab, hlt⟩⟩, rfl⟩)
  exact congrArg (L a) (hδs hys)

/-- A smooth curve on a link is a component with a smooth change of parameter, near each time. -/
theorem exists_reparam_at (L : Link I M n) {γ : ℝ → M} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s) (hL : ∀ᶠ t in 𝓝 s, γ t ∈ L.carrier) {a : Fin n} {u : ℝ}
    (h : γ s = L a u) :
    ∃ φ : ℝ → ℝ, ContDiffAt ℝ ∞ φ s ∧ φ s = u ∧ ∀ᶠ t in 𝓝 s, γ t = L a (φ t) := by
  obtain ⟨p, hp, hpL, hLp⟩ := L.exists_smoothParameter a u
  rw [← h] at hp hLp
  refine ⟨p ∘ γ, (hp.comp s hγ).contDiffAt, ?_, ?_⟩
  · rw [comp_apply, h, hpL.self_of_nhds]
  · filter_upwards [hL, hγ.continuousAt.eventually hLp] with t ht ht'
    exact (ht' ht).symm

/-- Two changes of parameter of components of a link give the same curve near a time only if they
differ by a multiple of the period. -/
theorem exists_eventually_eq_add (L : Link I M n) {a b : Fin n} {φ ψ : ℝ → ℝ} {s : ℝ}
    (hφ : ContinuousAt φ s) (hψ : ContinuousAt ψ s) (h : ∀ᶠ t in 𝓝 s, L a (φ t) = L b (ψ t)) :
    ∃ m : ℤ, ∀ᶠ t in 𝓝 s, φ t = ψ t + m * (2 * Real.pi) := by
  obtain ⟨rfl, m, hm⟩ := L.injective h.self_of_nhds
  obtain ⟨p, -, hpL, -⟩ := L.exists_smoothParameter a (φ s)
  have hψ' : ContinuousAt (fun t => ψ t + m * (2 * Real.pi)) s := hψ.add continuousAt_const
  have hs : ψ s + m * (2 * Real.pi) = φ s := by linarith
  refine ⟨m, ?_⟩
  filter_upwards [h, hφ.eventually hpL, hψ'.eventually (hs ▸ hpL)] with t h₁ h₂ h₃
  rw [← h₂, h₁, ← h₃, (L.periodic a).int_mul m]

/-- A regular curve on a link runs along it if the change of parameter has positive speed. -/
theorem runsAlong_iff (L : Link I M n) {γ : ℝ → M} {a : Fin n} {φ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (h : ∀ᶠ t in 𝓝 s, γ t = L a (φ t)) :
    L.RunsAlong γ s ↔ 0 < deriv φ s := by
  refine ⟨fun ⟨b, ψ, hψ, hb⟩ => ?_, fun h' => ⟨a, φ, h', h⟩⟩
  have hd := differentiableAt_of_deriv_ne_zero hψ.ne'
  obtain ⟨m, hm⟩ := L.exists_eventually_eq_add hd.continuousAt hφ.continuousAt
    (by filter_upwards [h, hb] with t h₁ h₂ using h₂.symm.trans h₁)
  rwa [EventuallyEq.deriv_eq hm, deriv_add_const] at hψ

/-- The change of parameter of a regular curve on a link has no stationary point. -/
theorem deriv_reparam_ne_zero (L : Link I M n) {γ : ℝ → M} {a : Fin n} {φ : ℝ → ℝ} {s : ℝ}
    (hγ : mfderiv 𝓘(ℝ, ℝ) I γ s ≠ 0) (hφ : DifferentiableAt ℝ φ s)
    (h : ∀ᶠ t in 𝓝 s, γ t = L a (φ t)) : deriv φ s ≠ 0 := by
  intro h0
  have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s (0 : ℝ →L[ℝ] ℝ) := by
    have := hφ.hasDerivAt.hasFDerivAt
    rw [h0] at this
    simpa using this.hasMFDerivAt
  refine hγ ?_
  have hev : γ =ᶠ[𝓝 s] L a ∘ φ := h
  rw [hev.mfderiv_eq,
    (((L.contMDiff a).mdifferentiableAt (x := φ s) (by simp)).hasMFDerivAt.comp s h').mfderiv]
  exact ContinuousLinearMap.comp_zero _

/-- **A regular curve on a link keeps its direction**: it runs along the link at all times if it
does so once. -/
theorem RunsAlong.of_isPreconnected {L : Link I M n} {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J)
    (hJ' : IsPreconnected J) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (hd : ∀ t ∈ J, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hL : ∀ t ∈ J, γ t ∈ L.carrier) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (h : L.RunsAlong γ s) : L.RunsAlong γ t := by
  refine (hJ'.induction₂ (fun x y => L.RunsAlong γ x ↔ L.RunsAlong γ y) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hs ht).1 h
  obtain ⟨a, u, hu⟩ := mem_iUnion.1 (hL x hx)
  obtain ⟨φ, hφ, -, hγφ⟩ := L.exists_reparam_at (hγ.contMDiffAt (hJ.mem_nhds hx))
    (eventually_of_mem (hJ.mem_nhds hx) hL) hu.symm
  have hd0 := L.deriv_reparam_ne_zero (hd x hx) (hφ.differentiableAt (by simp)) hγφ
  have hc : ContinuousAt (deriv φ) x :=
    (hφ.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have hsign : ∀ᶠ y in 𝓝 x, 0 < deriv φ x ↔ 0 < deriv φ y := by
    rcases lt_or_gt_of_ne hd0 with h' | h'
    · filter_upwards [hc.eventually_lt_const h'] with y hy
      exact ⟨fun h => (h'.not_gt h).elim, fun h => (hy.not_gt h).elim⟩
    · filter_upwards [hc.eventually_const_lt h'] with y hy
      exact ⟨fun _ => hy, fun _ => h'⟩
  filter_upwards [nhdsWithin_le_nhds hsign, nhdsWithin_le_nhds hγφ.eventually_nhds,
    nhdsWithin_le_nhds ((hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y h₁ h₂ h₃
  rw [L.runsAlong_iff (hφ.differentiableAt (by simp)) hγφ,
    L.runsAlong_iff (h₃.differentiableAt one_ne_zero) h₂, h₁]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {n' : ℕ}
  {L : Link I M n} {L' : Link I' M' n'} {i : M' → M} {γ : ℝ → M'} {s : ℝ}

/-- A local diffeomorphism carries regular curves to regular curves. -/
theorem mfderiv_comp_ne_zero (hi : IsLocalDiffeomorphAt I' I ∞ i (γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ s) (h : mfderiv 𝓘(ℝ, ℝ) I' γ s ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (i ∘ γ) s ≠ 0 := by
  have hinj : Injective (mfderiv I' I i (γ s)) :=
    (hi.mfderivToContinuousLinearEquiv (by simp)).injective
  intro h0
  rw [mfderiv_comp s (hi.mdifferentiableAt (by simp)) hγ] at h0
  refine h (ContinuousLinearMap.ext fun v => hinj ?_)
  have h1 := congrArg (fun L => L v) h0
  simpa using h1

/-- **An isotopy that preserves a link** keeps its direction. -/
theorem runsAlong_of_isotopy (L : Link I M n) {Φ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hL : ∀ t, ∀ x ∈ L.carrier, Φ t x ∈ L.carrier) (t : ℝ) (c : Fin n) (s : ℝ) :
    L.RunsAlong (Φ t ∘ L c) s := by
  refine ((isPreconnected_univ (α := ℝ)).induction₂
    (fun x y => L.RunsAlong (Φ x ∘ L c) s ↔ L.RunsAlong (Φ y ∘ L c) s) (fun u _ => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (mem_univ 0) (mem_univ t)).1
    ⟨c, id, by simp, Eventually.of_forall fun s => h0 _⟩
  have hLc := L.contMDiff c
  obtain ⟨a, v, hv⟩ := mem_iUnion.1 (hL u _ (mem_iUnion.2 ⟨c, s, rfl⟩))
  obtain ⟨p, hp, -, hpL⟩ := L.exists_smoothParameter a v
  rw [hv] at hp hpL
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun q : ℝ × ℝ => Φ q.1 (L c q.2) :=
    hΦ.comp (contMDiff_fst.prodMk (hLc.comp contMDiff_snd))
  let φ : ℝ × ℝ → ℝ := fun q => p (Φ q.1 (L c q.2))
  have hφ : ContDiffAt ℝ ∞ φ (u, s) := by
    have h := hp.comp (u, s) hF.contMDiffAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt
  have hev : ∀ᶠ q in 𝓝 (u, s), Φ q.1 (L c q.2) = L a (φ q) := by
    filter_upwards [hF.continuous.continuousAt.eventually hpL] with q hq
    exact (hq (hL _ _ (mem_iUnion.2 ⟨c, q.2, rfl⟩))).symm
  have hx : Tendsto (fun x : ℝ => (x, s)) (𝓝 u) (𝓝 (u, s)) :=
    (Continuous.prodMk_left s).continuousAt
  have hd : ∀ x : ℝ, DifferentiableAt ℝ φ (x, s) →
      HasDerivAt (fun s => φ (x, s)) (fderiv ℝ φ (x, s) (0, 1)) s := fun x h =>
    h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  have hd0 := hφ.differentiableAt (by simp)
  have hiff : ∀ᶠ x in 𝓝 u, L.RunsAlong (Φ x ∘ L c) s ↔ 0 < fderiv ℝ φ (x, s) (0, 1) := by
    filter_upwards [hx.eventually ((hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      hev.curry_nhds] with x h₁ h₂
    have h := hd x (h₁.differentiableAt one_ne_zero)
    exact (L.runsAlong_iff h.differentiableAt h₂).trans (by rw [h.deriv])
  have hc : ContinuousAt (fun x => fderiv ℝ φ (x, s) (0, 1)) u :=
    ((hφ.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).tendsto.comp hx
  have hne : fderiv ℝ φ (u, s) (0, 1) ≠ 0 := by
    rw [← (hd u hd0).deriv]
    exact L.deriv_reparam_ne_zero (mfderiv_comp_ne_zero ((Φ u).isLocalDiffeomorph _)
      (hLc.mdifferentiableAt (by simp)) (L.mfderiv_ne_zero c s)) (hd u hd0).differentiableAt
      hev.curry_nhds.self_of_nhds
  refine nhdsWithin_le_nhds ?_
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hiff, hc.eventually_lt_const h] with x h₁ h₂
    rw [hiff.self_of_nhds, h₁]
    exact ⟨fun h' => (h.not_gt h').elim, fun h' => (h₂.not_gt h').elim⟩
  · filter_upwards [hiff, hc.eventually_const_lt h] with x h₁ h₂
    rw [hiff.self_of_nhds, h₁]
    exact ⟨fun _ => h₂, fun _ => h⟩

/-- A curve along a link is carried to one along another link if this is so for the components of
the first. -/
theorem RunsAlong.comp (h : L'.RunsAlong γ s)
    (hi : ∀ c u, L' c u = γ s → L.RunsAlong (i ∘ L' c) u) : L.RunsAlong (i ∘ γ) s := by
  obtain ⟨c, φ, hφ, hγ⟩ := h
  obtain ⟨a, ψ, hψ, hiψ⟩ := hi c (φ s) hγ.self_of_nhds.symm
  have hφd := differentiableAt_of_deriv_ne_zero hφ.ne'
  refine ⟨a, ψ ∘ φ, ?_, ?_⟩
  · rw [deriv_comp s (differentiableAt_of_deriv_ne_zero hψ.ne') hφd]
    exact mul_pos hψ hφ
  · filter_upwards [hγ, hφd.continuousAt.eventually hiψ] with t h₁ h₂
    exact (congrArg i h₁).trans h₂

/-- A smooth curve on a link runs along it if its image runs along another link, and the images of
the components do so. -/
theorem RunsAlong.of_comp (h : L.RunsAlong (i ∘ γ) s) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I' ∞ γ s)
    (hγL : ∀ᶠ t in 𝓝 s, γ t ∈ L'.carrier)
    (hi : ∀ c u, L' c u = γ s → L.RunsAlong (i ∘ L' c) u) : L'.RunsAlong γ s := by
  obtain ⟨c, u, hu⟩ := mem_iUnion.1 hγL.self_of_nhds
  obtain ⟨φ, hφ, rfl, hγφ⟩ := L'.exists_reparam_at hγ hγL hu.symm
  obtain ⟨a, χ, hχ, hiχ⟩ := h
  obtain ⟨b, ψ, hψ, hiψ⟩ := hi c (φ s) hu
  have hφd : DifferentiableAt ℝ φ s := hφ.differentiableAt (by simp)
  have hψd := differentiableAt_of_deriv_ne_zero hψ.ne'
  have hχd := differentiableAt_of_deriv_ne_zero hχ.ne'
  have hev : ∀ᶠ t in 𝓝 s, L a (χ t) = L b ((ψ ∘ φ) t) := by
    filter_upwards [hiχ, hγφ, hφd.continuousAt.eventually hiψ] with t h₁ h₂ h₃
    rw [← h₁, comp_apply, comp_apply, h₂]
    exact h₃
  obtain ⟨m, hm⟩ := L.exists_eventually_eq_add hχd.continuousAt
    (hψd.continuousAt.comp hφd.continuousAt) hev
  rw [EventuallyEq.deriv_eq hm, deriv_add_const, deriv_comp s hψd hφd] at hχ
  exact ⟨c, φ, (mul_pos_iff_of_pos_left hψ).1 hχ, hγφ⟩

end Knot.Link
