/-
Contact forms on the results of surgeries on the three-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.GaugeAnalysis.ContactExistence.TubeForm
import Canon.Lemmas.Manifold.DifferentialForm.LocalDiffeomorph
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Contact forms and surgery

A surgery on a three-manifold takes tubes about closed curves away and puts solid tori in, with the
meridian and the longitude exchanged. Let the manifold have a contact form that is positive along
the curves. Near the boundary of a solid torus the form of the manifold and the rotational contact
form of the solid torus can be mixed, so the result of the surgery has a contact form that agrees
with the given one outside the tubes.

## Main definitions

* `GaugeAnalysis.ContactSurgery.IsTubeSurgery`: the result of a surgery along tubes.
* `GaugeAnalysis.ContactSurgery.IsTubeSurgery.cores`: the link of the cores of the tubes.

## Main results

* `GaugeAnalysis.ContactSurgery.IsTubeSurgery.exists_contactVolume_ne_zero`: the contact form on the
  result of the surgery.
-/

open Set Filter Function Module GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis.ContactSurgery

/-- The value on the directions of the coordinates. -/
theorem tubeVolume_ne_zero_iff (c : TubePoint → TubePoint [⋀^Fin 1]→L[ℝ] ℝ) (x : TubePoint) :
    tubeVolume c x ≠ 0 ↔ Manifold.wedgeOne 𝓘(ℝ, TubePoint) (ContinuousLinearMap.mul ℝ ℝ) c
      (Manifold.extDeriv 𝓘(ℝ, TubePoint) c) x ≠ 0 := by
  set Ω : TubePoint [⋀^Fin 3]→L[ℝ] ℝ := Manifold.wedgeOne 𝓘(ℝ, TubePoint)
    (ContinuousLinearMap.mul ℝ ℝ) c (Manifold.extDeriv 𝓘(ℝ, TubePoint) c) x with hΩ
  let e : Fin 3 → TubePoint := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  have he : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp [e, Fin.sum_univ_three, Prod.ext_iff] at hg
    intro i
    fin_cases i
    exacts [hg.1, hg.2.1, hg.2.2]
  have h1 : Ω e = tubeVolume c x := by
    refine (Manifold.wedgeOne_apply_two (I := 𝓘(ℝ, TubePoint)) _ _ _ x _ _ _).trans ?_
    rw [Manifold.extDeriv_self]
    rfl
  let b : Basis (Fin 3) ℝ TubePoint := basisOfLinearIndependentOfCardEqFinrank he (by simp)
  have h2 : ⇑b = e := coe_basisOfLinearIndependentOfCardEqFinrank he _
  have h3 := AlternatingMap.map_basis_ne_zero_iff b Ω.toAlternatingMap
  rw [← h1, ← h2]
  refine h3.trans (not_congr ⟨fun h => ?_, fun h => ?_⟩)
  · exact ContinuousAlternatingMap.toAlternatingMap_injective h
  · rw [h]
    rfl

/-- The form of the solid torus is contact along the core. -/
theorem wedgeOne_solidForm_ne_zero {ε : ℝ} (hε : ε ^ 2 = 1) (t : ℝ) :
    Manifold.wedgeOne 𝓘(ℝ, ℝ × ℂ) (ContinuousLinearMap.mul ℝ ℝ) (solidForm ε)
      (Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (solidForm ε)) (t, 0) ≠ 0 := by
  intro h
  rw [Manifold.extDeriv_self] at h
  have h1 : solidForm ε (t, 0) ![(1, 0)] *
        extDeriv (solidForm ε) (t, 0) ![(0, 1), (0, Complex.I)] -
      solidForm ε (t, 0) ![(0, 1)] *
        extDeriv (solidForm ε) (t, 0) ![(1, 0), (0, Complex.I)] +
      solidForm ε (t, 0) ![(0, Complex.I)] *
        extDeriv (solidForm ε) (t, 0) ![(1, 0), (0, 1)] = 0 :=
    (Manifold.wedgeOne_apply_two (I := 𝓘(ℝ, ℝ × ℂ)) _ _ _ _ _ _ _).symm.trans
      (DFunLike.congr_fun h _)
  simp only [solidForm_apply, extDeriv_solidForm, Complex.inner] at h1
  norm_num at h1
  simp [h1] at hε

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space3 N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ}

/-- The maps `ψ` and `σ i` show that `M` is the result of a surgery on `N` along the tubes `f i`:
the map `ψ` embeds the complement of the cores of the tubes, and each `σ i` is a solid torus whose
punctured part is the punctured tube with the two circles exchanged. -/
structure IsTubeSurgery (f : Fin n → ℝ × ℂ → N) (ψ : N → M) (σ : Fin n → ℝ × ℂ → M) : Prop where
  contMDiff i : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (f i)
  periodic i t z : f i (t + 1, z) = f i (t, z)
  eq_imp i j p q : f i p = f j q → i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k
  mfderiv_ne_zero i t : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) (t, 0) ((1 : ℝ), (0 : ℂ)) ≠ 0
  exterior p : (∀ i t, f i (t, 0) ≠ p) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ p
  exterior_injective : InjOn ψ {p | ∀ i t, f i (t, 0) ≠ p}
  solid i q : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) q
  solid_periodic i t z : σ i (t + 1, z) = σ i (t, z)
  gluing i (x : TubePoint) : 0 < x.2.1 →
    σ i (solidPoint x) = ψ (f i (x.1, Manifold.polar (2 * π) x.2))
  core_eq_imp i j s t : σ i (s, 0) = σ j (t, 0) → i = j ∧ ∃ k : ℤ, t = s + k
  core_ne i t p : (∀ j s, f j (s, 0) ≠ p) → σ i (t, 0) ≠ ψ p
  cover y : (∃ p, (∀ i t, f i (t, 0) ≠ p) ∧ ψ p = y) ∨ ∃ i t, σ i (t, 0) = y

/-- Off the core the points of a solid torus have coordinates of the tube. -/
theorem exists_solidPoint_eq {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    ∃ x : TubePoint, x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 = ‖q.2‖ ∧ x.2.2 = q.1 ∧ solidPoint x = q := by
  set u := Complex.arg q.2 / (2 * π) with hu
  have h1 : Manifold.polar (2 * π) (‖q.2‖, u) = q.2 := by
    rw [Manifold.polar, hu, mul_div_cancel₀ _ (by positivity)]
    exact Complex.norm_mul_exp_arg_mul_I q.2
  have h2 : Manifold.polar (2 * π) (‖q.2‖, Int.fract u) = q.2 := by
    refine Eq.trans ((Manifold.polar_eq_iff (p := (‖q.2‖, Int.fract u)) (q := (‖q.2‖, u))
      (norm_pos_iff.2 hq) (norm_pos_iff.2 hq)).2 ⟨rfl, -⌊u⌋, ?_⟩) h1
    simp only [Int.fract]
    push_cast
    ring
  exact ⟨(Int.fract u, ‖q.2‖, q.1), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl, rfl,
    Prod.ext rfl h2⟩

namespace IsTubeSurgery

variable {f : Fin n → ℝ × ℂ → N} {ψ : N → M} {σ : Fin n → ℝ × ℂ → M}

/-- The core of a tube, as a curve of period `2 * π`, moves with the speed of the tube. -/
theorem hasMFDerivAt_core (h : IsTubeSurgery f ψ σ) (i : Fin n) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f i (s / (2 * π), 0)) t
      ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) (t / (2 * π), 0)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * π), (0 : ℂ)))) :=
  HasMFDerivAt.comp t ((h.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt
    (((hasDerivAt_id' t).div_const (2 * π)).prodMk (hasDerivAt_const t (0 : ℂ))
      |>.hasFDerivAt.hasMFDerivAt)

/-- The velocity of a core. -/
theorem mfderiv_core (h : IsTubeSurgery f ψ σ) (i : Fin n) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f i (s / (2 * π), 0)) t : ℝ →L[ℝ] Space3) 1 =
      (2 * π)⁻¹ • (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) (t / (2 * π), 0) : ℝ × ℂ →L[ℝ] Space3)
        ((1 : ℝ), (0 : ℂ)) := by
  rw [(h.hasMFDerivAt_core i t).mfderiv]
  refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) (t / (2 * π), 0) :
    ℝ × ℂ →L[ℝ] Space3) (?_ : (1 : ℝ) • (1 / (2 * π), (0 : ℂ)) = (2 * π)⁻¹ • ((1 : ℝ), (0 : ℂ))))
      (map_smul _ _ _)
  simp

/-- The cores of the tubes, as a link. -/
def cores [IsManifold (𝓡 3) ∞ N] [T2Space N] (h : IsTubeSurgery f ψ σ) :
    Knot.Link (𝓡 3) N n where
  toFun i t := f i (t / (2 * π), 0)
  contMDiff' i := (h.contMDiff i).comp
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (t / (2 * π), (0 : ℂ))).contMDiff
  periodic' i t := by
    show f i ((t + 2 * π) / (2 * π), 0) = _
    rw [add_div, div_self (by positivity), h.periodic]
  mfderiv_ne_zero' i t h0 := by
    have h1 := h.mfderiv_core i t
    rw [h0] at h1
    exact smul_ne_zero (by positivity) (h.mfderiv_ne_zero i _) h1.symm
  injective' i j s t hst := by
    obtain ⟨hij, -, k, hk⟩ := h.eq_imp _ _ _ _ hst
    refine ⟨hij, -k, ?_⟩
    simp only at hk
    field_simp at hk
    push_cast
    linear_combination -hk

/-- Points of a tube off the core are off all cores. -/
theorem ne_of_ne_zero (h : IsTubeSurgery f ψ σ) {i : Fin n} {q : ℝ × ℂ} (hq : q.2 ≠ 0) (j : Fin n)
    (s : ℝ) : f j (s, 0) ≠ f i q := fun hs => hq (h.eq_imp _ _ _ _ hs).2.1.symm

/-- The points of the solid tori are distinct up to the period. -/
theorem solid_eq_imp (h : IsTubeSurgery f ψ σ) {i j : Fin n} {p q : ℝ × ℂ} (hpq : σ i p = σ j q) :
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have hne : ∀ {i j : Fin n} {p q : ℝ × ℂ}, σ i p = σ j q → p.2 = 0 → q.2 = 0 := by
    intro i j p q hpq hp
    by_contra hq
    obtain ⟨x, -, hr, -, rfl⟩ := exists_solidPoint_eq hq
    have hx : 0 < x.2.1 := hr ▸ norm_pos_iff.2 hq
    rw [h.gluing j x hx, ← Prod.eta p, hp] at hpq
    refine h.core_ne i p.1 _ (h.ne_of_ne_zero (norm_ne_zero_iff.1 ?_)) hpq
    rw [Manifold.norm_polar _ hx.le]
    exact hx.ne'
  by_cases hp : p.2 = 0
  · have hq := hne hpq hp
    have h1 := h.core_eq_imp i j p.1 q.1 (by rwa [← hp, Prod.mk.eta, hp, ← hq, Prod.mk.eta])
    exact ⟨h1.1, hp.trans hq.symm, h1.2⟩
  · have hq : q.2 ≠ 0 := fun hq => hp (hne hpq.symm hq)
    obtain ⟨x, -, hr, -, rfl⟩ := exists_solidPoint_eq hp
    obtain ⟨y, -, hr', -, rfl⟩ := exists_solidPoint_eq hq
    have hx : 0 < x.2.1 := hr ▸ norm_pos_iff.2 hp
    have hy : 0 < y.2.1 := hr' ▸ norm_pos_iff.2 hq
    rw [h.gluing i x hx, h.gluing j y hy] at hpq
    have hpol : ∀ z : TubePoint, 0 < z.2.1 → Manifold.polar (2 * π) z.2 ≠ 0 := fun z hz =>
      norm_ne_zero_iff.1 (by rw [Manifold.norm_polar _ hz.le]; exact hz.ne')
    obtain ⟨hij, h2, k, hk⟩ := h.eq_imp _ _ _ _ (h.exterior_injective
      (h.ne_of_ne_zero (hpol x hx)) (h.ne_of_ne_zero (hpol y hy)) hpq)
    obtain ⟨h3, m, hm⟩ := (Manifold.polar_eq_iff hx hy).1 h2
    refine ⟨hij, (Manifold.polar_eq_iff (p := (x.2.1, x.1)) (q := (y.2.1, y.1)) hx hy).2
      ⟨h3, -k, ?_⟩, -m, ?_⟩
    · simp only at hk ⊢
      rw [hk]
      push_cast
      ring
    · have : (2 * π) * y.2.2 = (2 * π) * (x.2.2 + (-m : ℤ)) := by
        push_cast
        linear_combination -hm
      exact mul_left_cancel₀ (by positivity) this

/-- A form on `N` gives one on the complement of the cores in `M`. -/
theorem exists_exteriorForm (h : IsTubeSurgery f ψ σ)
    (α : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    ∃ A : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ,
      ∀ p, (∀ i t, f i (t, 0) ≠ p) → Manifold.pullback (𝓡 3) (𝓡 3) ψ A p = α p := by
  refine Manifold.exists_form_pullback_eq (O := {p | ∀ i t, f i (t, 0) ≠ p}) h.exterior ?_
  intro p hp q hq hpq v w hvw
  obtain rfl := h.exterior_injective hp hq hpq
  rw [funext fun i => ((h.exterior p hp).mfderivToContinuousLinearEquiv (by simp)).injective
    (hvw i)]

/-- The form of a solid torus gives one on `M`. -/
theorem exists_solidForm (h : IsTubeSurgery f ψ σ) (i : Fin n) (ε : ℝ) :
    ∃ B : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ,
      ∀ q, Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) B q = solidForm ε q := by
  refine (Manifold.exists_form_pullback_eq (O := univ) (fun q _ => h.solid i q)
    (η := solidForm ε) fun p _ q _ hpq v w hvw => ?_).imp fun B hB q => hB q trivial
  obtain ⟨-, h2, k, hk⟩ := h.solid_eq_imp hpq
  have hT : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun x => x + ((k : ℝ), (0 : ℂ))) p
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id p).add_const _).hasMFDerivAt
  have hq : p + ((k : ℝ), (0 : ℂ)) = q := Prod.ext hk.symm (by simp [h2])
  have h3 := ((h.solid i (p + ((k : ℝ), 0))).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hT
  have h4 : σ i ∘ (fun x => x + ((k : ℝ), (0 : ℂ))) = σ i := funext fun x => by
    rw [comp_apply, show x + ((k : ℝ), (0 : ℂ)) = (x.1 + k, x.2) from Prod.ext rfl (add_zero _)]
    simpa using (show Periodic (fun t => σ i (t, x.2)) 1 from
      fun t => h.solid_periodic i t x.2).int_mul k x.1
  rw [h4] at h3
  have h5 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p : ℝ × ℂ →L[ℝ] Space3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q := by
    rw [← hq]
    exact h3.mfderiv
  have h6 : v = w := funext fun j =>
    ((h.solid i q).mfderivToContinuousLinearEquiv (by simp)).injective
      ((DFunLike.congr_fun h5 (v j)).symm.trans (hvw j))
  have h7 : solidForm ε p = solidForm ε q :=
    ContinuousAlternatingMap.ext_fin_one fun v => by rw [solidForm_apply, solidForm_apply, h2]
  rw [h6]
  exact DFunLike.congr_fun h7 w

/-- Near a point off the cores the points are off the cores. -/
theorem eventually_ne [T2Space N] (h : IsTubeSurgery f ψ σ) {p : N} (hp : ∀ i t, f i (t, 0) ≠ p) :
    ∀ᶠ p' in 𝓝 p, ∀ i t, f i (t, 0) ≠ p' := by
  have hcl : IsClosed (⋃ i, range fun t => f i (t, 0)) := isClosed_iUnion_of_finite fun i =>
    (Periodic.compact_of_continuous (fun t => h.periodic i t 0) one_ne_zero
      ((h.contMDiff i).continuous.comp
        (by fun_prop : Continuous fun t : ℝ => (t, (0 : ℂ))))).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds (show p ∉ _ from fun hmem => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hmem
    exact hp i t ht)] with p' hp' i t ht
  exact hp' (mem_iUnion.2 ⟨i, t, ht⟩)

/-- Near a point that is not in given parts of the solid tori the points are not in them. -/
theorem eventually_lt_norm [T2Space M] (h : IsTubeSurgery f ψ σ) (ρ : Fin n → ℝ) {y : M}
    (hy : ∀ i q, σ i q = y → ρ i < ‖q.2‖) : ∀ᶠ y' in 𝓝 y, ∀ i q, σ i q = y' → ρ i < ‖q.2‖ := by
  have hcl : IsClosed (⋃ i, σ i '' (Icc 0 1 ×ˢ Metric.closedBall 0 (ρ i))) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (IsLocalDiffeomorph.contMDiff (h.solid i)).continuous).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds (show y ∉ _ from fun hmem => by
    obtain ⟨i, q, hq, hqy⟩ := mem_iUnion.1 hmem
    exact (hy i q hqy).not_ge (mem_closedBall_zero_iff.1 hq.2))] with y' hy' i q hq
  by_contra hle
  refine hy' (mem_iUnion.2 ⟨i, (Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, ?_⟩)
  rw [← hq, Int.fract]
  simpa using (show Periodic (fun t => σ i (t, q.2)) 1 from
    fun t => h.solid_periodic i t q.2).sub_int_mul_eq ⌊q.1⌋ (x := q.1)

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M]

/-- **Contact forms and surgery.** A contact form that is positive along the cores of the tubes
gives a contact form on the result of the surgery. -/
theorem exists_contactVolume_ne_zero [T2Space N] [T2Space M] (h : IsTubeSurgery f ψ σ)
    {α : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hv : ∀ p, contactVolume α p ≠ 0) (hpos : ∀ i u, 0 < α (f i (u, 0)) fun _ =>
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) (u, 0) ((1 : ℝ), (0 : ℂ))) :
    ∃ β : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) β ∧
      (∀ y, contactVolume β y ≠ 0) ∧ ∀ p, (∀ i q, f i q ≠ p) →
        ∀ᶠ p' in 𝓝 p, Manifold.pullback (𝓡 3) (𝓡 3) ψ β p' = α p' := by
  obtain ⟨A, hA⟩ := h.exists_exteriorForm α
  -- the exterior
  have hAev : ∀ p, (∀ i t, f i (t, 0) ≠ p) →
      ∀ᶠ p' in 𝓝 p, Manifold.pullback (𝓡 3) (𝓡 3) ψ A p' = α p' := fun p hp =>
    (h.eventually_ne hp).mono hA
  have hAv : ∀ p, (∀ i t, f i (t, 0) ≠ p) → contactVolume A (ψ p) ≠ 0 := fun p hp =>
    mt (Manifold.wedgeOne_extDeriv_eq_zero_iff_of_pullback_eq (h.exterior p hp)
      (hα.contDiffWithinAt p) (hAev p hp)).1 (hv p)
  -- the tubes
  let F : Fin n → TubePoint → N := fun i x => f i (x.1, Manifold.polar (2 * π) x.2)
  have hF : ∀ i, ContMDiff 𝓘(ℝ, TubePoint) (𝓡 3) ∞ (F i) := fun i =>
    (h.contMDiff i).comp (contDiff_fst.prodMk
      ((Manifold.contDiff_polar (2 * π)).comp contDiff_snd)).contMDiff
  have hFne : ∀ i x, 0 < x.2.1 → ∀ j t, f j (t, 0) ≠ F i x := fun i x hx =>
    h.ne_of_ne_zero (norm_ne_zero_iff.1 (by rw [Manifold.norm_polar _ hx.le]; exact hx.ne'))
  let a : Fin n → TubePoint → TubePoint [⋀^Fin 1]→L[ℝ] ℝ := fun i =>
    Manifold.pullback 𝓘(ℝ, TubePoint) (𝓡 3) (F i) α
  have ha : ∀ i, ContDiff ℝ ∞ (a i) := fun i =>
    (Manifold.isSmoothForm_self_iff _).1 (hα.pullback (hF i))
  have hΦ : ∀ i x, 0 < x.2.1 → IsLocalDiffeomorphAt 𝓘(ℝ, TubePoint) (𝓡 3) ∞
      (σ i ∘ solidPoint) x := fun i x hx =>
    (isLocalDiffeomorphAt_solidPoint hx.ne').comp (𝓡 3) M (h.solid i _)
  have hΦA : ∀ i x, 0 < x.2.1 →
      Manifold.pullback 𝓘(ℝ, TubePoint) (𝓡 3) (σ i ∘ solidPoint) A x = a i x := by
    intro i x hx
    have h1 : σ i ∘ solidPoint =ᶠ[𝓝 x] ψ ∘ F i := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun x : TubePoint =>
        x.2.1)).mem_nhds hx] with x hx using h.gluing i x hx
    rw [Manifold.pullback_congr h1, ← Manifold.pullback_pullback_apply
      ((hF i x).mdifferentiableAt (by simp))
      ((h.exterior _ (hFne i x hx)).mdifferentiableAt (by simp))]
    exact congrArg (fun L : Space3 [⋀^Fin 1]→L[ℝ] ℝ => L.compContinuousLinearMap
      (mfderiv 𝓘(ℝ, TubePoint) (𝓡 3) (F i) x)) (hA _ (hFne i x hx))
  have hr : ∀ x : TubePoint, 0 < x.2.1 → ∀ᶠ x' : TubePoint in 𝓝 x, 0 < x'.2.1 := fun x hx =>
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx
  have hav : ∀ i x, 0 < x.2.1 → tubeVolume (a i) x ≠ 0 := fun i x hx =>
    (tubeVolume_ne_zero_iff _ _).2 (mt (Manifold.wedgeOne_extDeriv_eq_zero_iff_of_pullback_eq
      (hΦ i x hx) (((Manifold.isSmoothForm_self_iff (a i)).2 (ha i)).contDiffWithinAt x)
      ((hr x hx).mono (hΦA i))).2 (by
        show contactVolume A (σ i (solidPoint x)) ≠ 0
        rw [h.gluing i x hx]
        exact hAv _ (hFne i x hx)))
  have h0 : ∀ i u t, 0 < a i (u, 0, t) ![(1, 0, 0)] := by
    intro i u t
    have h1 : HasFDerivAt (fun x : TubePoint => (x.1, Manifold.polar (2 * π) x.2))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((Manifold.polarFDeriv (2 * π) (0, t)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (u, 0, t) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk (HasFDerivAt.comp
        (g := Manifold.polar (2 * π)) (u, 0, t) (Manifold.hasFDerivAt_polar (2 * π) (0, t))
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
    have h2 := ((h.contMDiff i _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (u, 0, t)
      h1.hasMFDerivAt
    have h3 : ∀ q : ℝ × ℂ, q = (u, 0) → 0 < α (f i q) fun _ =>
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) q ((1 : ℝ), (0 : ℂ)) := by
      rintro _ rfl
      exact hpos i u
    refine lt_of_lt_of_eq (h3 (u, Manifold.polar (2 * π) (0, t)) (by simp [Manifold.polar])) ?_
    refine congrArg (fun v : Fin 1 → Space3 => (α (F i (u, 0, t)) : Space3 [⋀^Fin 1]→L[ℝ] ℝ) v)
      (funext fun j => ?_)
    have h4 := DFunLike.congr_fun h2.mfderiv ((1 : ℝ), (0 : ℝ), (0 : ℝ))
    fin_cases j
    refine Eq.trans ?_ h4.symm
    exact congrArg (fun v : ℝ × ℂ => (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i)
      (u, Manifold.polar (2 * π) (0, t)) : ℝ × ℂ →L[ℝ] Space3) v) (Prod.ext rfl
        (map_zero (Manifold.polarFDeriv (2 * π) (0, t))).symm)
  choose ε hε hεv using fun i => exists_sign (ha i) (hav i)
  choose χ hχ hδ hρ hmix using fun i => exists_mixedForm (ha i) (hε i) (h0 i) (hεv i)
  choose δ hδ0 hδ using hδ
  choose ρ hρ using hρ
  choose B hB using fun i => h.exists_solidForm i (ε i)
  have hΦB : ∀ i x, Manifold.pullback 𝓘(ℝ, TubePoint) (𝓡 3) (σ i ∘ solidPoint) (B i) x =
      coreForm (ε i) x := by
    intro i x
    rw [← Manifold.pullback_pullback_apply (hasFDerivAt_solidPoint x).hasMFDerivAt.mdifferentiableAt
      ((h.solid i _).mdifferentiableAt (by simp)), ← solidForm_comp_solidPoint, ← hB]
    rw [Manifold.pullback, (hasFDerivAt_solidPoint x).hasMFDerivAt.mfderiv]
    rfl
  -- the form
  have key : ∀ y, ∃ L : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ i q, σ i q = y → L = χ i ‖q.2‖ • A y + (1 - χ i ‖q.2‖) • B i y) ∧
        ((∀ i q, σ i q ≠ y) → L = A y) := by
    intro y
    by_cases hy : ∃ i q, σ i q = y
    · obtain ⟨i, q, hq⟩ := hy
      refine ⟨χ i ‖q.2‖ • A y + (1 - χ i ‖q.2‖) • B i y, fun j q' hq' => ?_,
        fun h => (h i q hq).elim⟩
      obtain ⟨rfl, h2, -⟩ := h.solid_eq_imp (hq.trans hq'.symm)
      rw [h2]
    · push Not at hy
      exact ⟨A y, fun i q hq => (hy i q hq).elim, fun _ => rfl⟩
  choose β hβ hβA using key
  have hβA' : ∀ y, (∀ i q, σ i q = y → ρ i < ‖q.2‖) → β y = A y := by
    intro y hy
    by_cases hy' : ∃ i q, σ i q = y
    · obtain ⟨i, q, hq⟩ := hy'
      rw [hβ y i q hq, hρ i _ (hy i q hq).le]
      simp
    · push Not at hy'
      exact hβA y hy'
  have hext : ∀ p, (∀ i t, f i (t, 0) ≠ p) → (∀ i q, σ i q = ψ p → ρ i < ‖q.2‖) →
      ∀ᶠ p' in 𝓝 p, Manifold.pullback (𝓡 3) (𝓡 3) ψ β p' = α p' := by
    intro p hp hy
    filter_upwards [hAev p hp, (h.exterior p hp).contMDiffAt.continuousAt.eventually
      (h.eventually_lt_norm ρ hy)] with p' h1 h2
    rw [← h1, Manifold.pullback, Manifold.pullback, hβA' _ h2]
  have hgood : ∀ y, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) y β) (range (𝓡 3))
      (extChartAt (𝓡 3) y y) ∧ contactVolume β y ≠ 0 := by
    intro y
    rcases h.cover y with ⟨p, hp, rfl⟩ | ⟨i, t, rfl⟩
    · by_cases hy : ∀ i q, σ i q = ψ p → ρ i < ‖q.2‖
      · exact ⟨Manifold.contDiffWithinAt_formInChart_of_pullback_eq (h.exterior p hp)
          (hα.contDiffWithinAt p) (hext p hp hy),
          mt (Manifold.wedgeOne_extDeriv_eq_zero_iff_of_pullback_eq (h.exterior p hp)
            (hα.contDiffWithinAt p) (hext p hp hy)).1 (hv p)⟩
      · push Not at hy
        obtain ⟨i, q, hq, -⟩ := hy
        have hq0 : q.2 ≠ 0 := fun hq0 => h.core_ne i q.1 p hp (by rw [← hq, ← hq0])
        obtain ⟨x, hu, hxr, hxt, hx⟩ := exists_solidPoint_eq (q := (Int.fract q.1, q.2)) hq0
        have hr0 : 0 < x.2.1 := hxr ▸ norm_pos_iff.2 hq0
        have hxy : ψ p = (σ i ∘ solidPoint) x := by
          rw [comp_apply, hx, ← hq, Int.fract]
          simpa using (show Periodic (fun t => σ i (t, q.2)) 1 from
            fun t => h.solid_periodic i t q.2).sub_int_mul_eq ⌊q.1⌋ (x := q.1) |>.symm
        have hs : Manifold.IsSmoothForm 𝓘(ℝ, TubePoint) (mixedForm (ε i) (χ i) (a i)) :=
          (Manifold.isSmoothForm_self_iff _).2 (contDiff_mixedForm (hχ i) (ha i))
        have hev : ∀ᶠ x' in 𝓝 x, Manifold.pullback 𝓘(ℝ, TubePoint) (𝓡 3) (σ i ∘ solidPoint) β x' =
            mixedForm (ε i) (χ i) (a i) x' := by
          filter_upwards [hr x hr0] with x' hx'
          rw [mixedForm, ← hΦA i x' hx', ← hΦB i x', Manifold.pullback, comp_apply,
            hβ _ i (solidPoint x') rfl, show ‖(solidPoint x').2‖ = x'.2.1 from
              Manifold.norm_polar _ hx'.le]
          rfl
        rw [hxy]
        exact ⟨Manifold.contDiffWithinAt_formInChart_of_pullback_eq (hΦ i x hr0)
          (hs.contDiffWithinAt x) hev,
          mt (Manifold.wedgeOne_extDeriv_eq_zero_iff_of_pullback_eq (hΦ i x hr0)
            (hs.contDiffWithinAt x) hev).1 ((tubeVolume_ne_zero_iff _ _).1 (hmix i x hu (by
              rw [hxt]
              exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) hr0))⟩
    · have hs : Manifold.IsSmoothForm 𝓘(ℝ, ℝ × ℂ) (solidForm (ε i)) :=
        (Manifold.isSmoothForm_self_iff _).2 (contDiff_solidForm (ε i))
      have hev : ∀ᶠ q in 𝓝 (t, (0 : ℂ)), Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) β q =
          solidForm (ε i) q := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℂ => ‖q.2‖)
          continuous_const).mem_nhds (show ‖(t, (0 : ℂ)).2‖ < δ i by simpa using hδ0 i)] with q hq
        rw [← hB, Manifold.pullback, Manifold.pullback, hβ _ i q rfl, hδ i _ hq.le]
        simp
      exact ⟨Manifold.contDiffWithinAt_formInChart_of_pullback_eq (h.solid i _)
        (hs.contDiffWithinAt _) hev,
        mt (Manifold.wedgeOne_extDeriv_eq_zero_iff_of_pullback_eq (h.solid i _)
          (hs.contDiffWithinAt _) hev).1 (wedgeOne_solidForm_ne_zero (hε i) t)⟩
  refine ⟨β, Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y => (hgood y).1,
    fun y => (hgood y).2, fun p hp => hext p (fun i t => hp i (t, 0)) fun i q hq => ?_⟩
  by_cases hq0 : q.2 = 0
  · exact (h.core_ne i q.1 p (fun i t => hp i (t, 0)) (by rw [← hq, ← hq0])).elim
  · obtain ⟨x, -, hxr, -, rfl⟩ := exists_solidPoint_eq hq0
    have hr0 : 0 < x.2.1 := hxr ▸ norm_pos_iff.2 hq0
    rw [h.gluing i x hr0] at hq
    exact (hp i _ (h.exterior_injective (hFne i x hr0) (fun i t => hp i (t, 0)) hq)).elim

end IsTubeSurgery

/-- A local diffeomorphism that preserves orientations carries positive contact volumes to positive
ones. -/
theorem isPositiveAt_contactVolume_of_pullback_eq [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) M} {ψ : N → M} {p : N}
    (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ p) (ho : o.PreservesAt o' ψ p)
    {α : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {β : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (h : ∀ᶠ p' in 𝓝 p, Manifold.pullback (𝓡 3) (𝓡 3) ψ β p' = α p')
    (hp : IsPositiveAt o (contactVolume α) p) : IsPositiveAt o' (contactVolume β) (ψ p) := by
  obtain ⟨A, hA, hAo⟩ := ho
  obtain ⟨b, hb⟩ := exists_positive_basis o p
  have hb' : (b.map A).orientation = o'.toFun (ψ p) := by
    rw [Basis.orientation_map, hb]
    refine Eq.trans ?_ hAo
    generalize Orientation.map (Fin (finrank ℝ Space3)) A (o.toFun p) = w
    induction w using Module.Ray.ind with | _ u hu => ?_
    rfl
  refine (isPositiveAt_iff _ hb').2 (lt_of_lt_of_eq (hp b hb) ?_)
  refine (Manifold.wedgeOne_extDeriv_apply_of_pullback_eq hψ (hα.contDiffWithinAt p) h
    (frame b)).symm.trans (congrArg _ (funext fun i => (hA _).symm))

/-- On a connected manifold a form with contact volume without zeros is a contact form for the
orientation that it gives at one point. -/
theorem isContactForm_of_contactVolume_ne_zero [IsManifold (𝓡 3) ∞ M] [PreconnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {β : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (h : ∀ y, contactVolume β y ≠ 0) {y₀ : M}
    (h₀ : IsPositiveAt o (contactVolume β) y₀) : Manifold3.IsContactForm o β := by
  have hs := isSmoothForm_contactVolume hβ
  have hcl : IsClosed {y | IsPositiveAt o (contactVolume β) y} :=
    isClosed_of_closure_subset fun y hy b hb => lt_of_le_of_ne
      (isNonnegAt_of_mem_closure hs (fun x hx b hb => (hx b hb).le) hy b hb) fun h0 => h y <| by
        let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
        have hb : ⇑(b.reindex e) = frame b := funext fun i => by simp [frame, e]
        exact ContinuousAlternatingMap.toAlternatingMap_injective
          ((AlternatingMap.map_basis_eq_zero_iff (b.reindex e) _).1 (hb ▸ h0.symm))
  exact isContactForm_iff.2 ⟨hβ, eq_univ_iff_forall.1
    (IsClopen.eq_univ ⟨hcl, isOpen_setOf_isPositiveAt hs⟩ ⟨y₀, h₀⟩)⟩

end GaugeAnalysis.ContactSurgery
