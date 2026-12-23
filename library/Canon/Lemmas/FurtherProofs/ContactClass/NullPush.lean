/-
Closed curves in a three-manifold whose pushes bound discs off the curve.
-/
import Canon.Lemmas.Knot.IsotopyExtensionCompact
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Null pushes of closed curves

Let `A (·, 0)` be a closed curve of a closed three-manifold, given together with the loops
`A (·, s)` near it. It has a null push if these loops bound discs that miss the curve, for small
`s > 0`.

## Main results

* `HasNullPush.of_isotopy`: null pushes go along with isotopies of a simple closed curve and of a
  strip along it.
* `HasNullPush.of_sameSide`: the strip matters only through the side of the curve on which it
  starts.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- The curves near a simple closed curve `f (l, ·, 0)` in a smooth family are immersed and simple,
and do not meet it, uniformly in the parameter `l` of the family. -/
theorem eventually_isSimple_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ × ℝ → E} (hf : ContDiff ℝ 1 f)
    (hper : ∀ l u s, f (l, u + 2 * Real.pi, s) = f (l, u, s))
    (hinj : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u v, f (l, u, 0) = f (l, v, 0) →
      ∃ k : ℤ, u - v = k * (2 * Real.pi))
    (himm : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u a b, fderiv ℝ f (l, u, 0) (0, a, b) = 0 → a = 0 ∧ b = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1, ∀ u v, fderiv ℝ f (l, u, s) (0, 1, 0) ≠ 0 ∧
      (f (l, u, s) = f (l, v, s) → ∃ k : ℤ, u - v = k * (2 * Real.pi)) ∧
      (f (l, u, 0) = f (l, v, s) → s = 0) := by
  have hper' : ∀ (l u s : ℝ) (k : ℤ), f (l, u + k * (2 * Real.pi), s) = f (l, u, s) :=
    fun l u s k => (Periodic.int_mul (f := fun u => f (l, u, s)) (fun u => hper l u s) k) u
  have hc := hf.continuous
  have key : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi) ×ˢ
      Icc 0 (2 * Real.pi), fderiv ℝ f (p.1, p.2.1, s) (0, 1, 0) ≠ 0 ∧
      (f (p.1, p.2.1, s) = f (p.1, p.2.2, s) → ∃ k : ℤ, p.2.1 - p.2.2 = k * (2 * Real.pi)) ∧
      (f (p.1, p.2.1, 0) = f (p.1, p.2.2, s) → s = 0) := by
    refine IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) fun p hp => ?_
    obtain ⟨l, u, v⟩ := p
    have hl : l ∈ Icc (0 : ℝ) 1 := hp.1
    refine Eventually.and ?_ ?_
    · have h1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
          fderiv ℝ f (z.2.1, z.2.2.1, z.1) (0, 1, 0) :=
        ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
      refine h1.continuousAt.eventually_ne fun h => ?_
      exact one_ne_zero (himm l hl u 1 0 h).1
    by_cases huv : f (l, u, 0) = f (l, v, 0)
    · obtain ⟨k, hk⟩ := hinj l hl u v huv
      have hG : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => (q.1, f q) := contDiff_fst.prodMk hf
      have hGi : Injective (fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, f q)) (l, u, 0)) := by
        rw [(hasFDerivAt_fst.prodMk
          (hf.differentiable one_ne_zero (l, u, 0)).hasFDerivAt).fderiv]
        refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
        obtain ⟨c, a, b⟩ := q
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero]
          at hq
        obtain ⟨rfl, hq⟩ := hq
        simpa using himm l hl u a b hq
      obtain ⟨t, ht, hti⟩ := Manifold.exists_mem_nhdsWithin_injOn_of_injective_fderivWithin
        convex_univ uniqueDiffOn_univ (mem_univ (l, u, (0 : ℝ))) hG.contDiffAt.contDiffWithinAt
        (by rwa [fderivWithin_univ])
      rw [nhdsWithin_univ] at ht
      have hv : v + k * (2 * Real.pi) = u := by linarith
      have e1 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, l, u, v), (z.2.1, z.2.2.1, z.1) ∈ t :=
        (Continuous.continuousAt (by fun_prop)).eventually_mem ht
      have e2 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, l, u, v),
          (z.2.1, z.2.2.2 + k * (2 * Real.pi), z.1) ∈ t :=
        (Continuous.continuousAt (by fun_prop)).eventually_mem (by simpa only [hv] using ht)
      have e3 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, l, u, v), (z.2.1, z.2.2.1, (0 : ℝ)) ∈ t :=
        (Continuous.continuousAt (by fun_prop)).eventually_mem ht
      filter_upwards [e1, e2, e3] with z h1 h2 h3
      refine ⟨fun h => ⟨k, ?_⟩, fun h => ?_⟩
      · have := hti h1 h2 (Prod.ext rfl (h.trans (hper' _ _ _ _).symm))
        simp only [Prod.mk.injEq, true_and, and_true] at this
        linarith
      · have := hti h3 h2 (Prod.ext rfl (h.trans (hper' _ _ _ _).symm))
        simp only [Prod.mk.injEq, true_and] at this
        exact this.2.symm
    · have c1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => f (z.2.1, z.2.2.1, z.1) := by fun_prop
      have c2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => f (z.2.1, z.2.2.2, z.1) := by fun_prop
      have c3 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => f (z.2.1, z.2.2.1, 0) := by fun_prop
      filter_upwards [(c1.continuousAt.ne_iff_eventually_ne c2.continuousAt).1 huv,
        (c3.continuousAt.ne_iff_eventually_ne c2.continuousAt).1 huv] with z h1 h2
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hred : ∀ u : ℝ, ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := fun u => by
    obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos u 0
    refine ⟨-m, ?_⟩
    rw [zero_add, zsmul_eq_mul] at hm
    push_cast
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  filter_upwards [key] with s hs l hl u v
  obtain ⟨k, hk⟩ := hred u
  obtain ⟨m, hm⟩ := hred v
  obtain ⟨h1, h2, h3⟩ := hs (l, u + k * (2 * Real.pi), v + m * (2 * Real.pi)) ⟨hl, hk, hm⟩
  simp only [hper'] at h2 h3
  refine ⟨fun h => h1 ?_, fun h => ?_, h3⟩
  · have e : (fun q : ℝ × ℝ × ℝ => f (q + (0, k * (2 * Real.pi), 0))) = f := by
      funext q
      obtain ⟨a, b, c⟩ := q
      simpa using hper' a b c k
    have e' := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (l, u, s)) (0, k * (2 * Real.pi), 0)
    simp only [e, Prod.mk_add_mk, add_zero] at e'
    exact (DFunLike.congr_fun e' _).symm.trans h
  · obtain ⟨n, hn⟩ := h2 h
    refine ⟨n - k + m, ?_⟩
    push_cast
    linarith

variable {M : Type*} [TopologicalSpace M]

/-- The closed curve `A (·, 0)` has a *null push* along `A`: for small `s > 0` the loop `A (·, s)`
bounds a disc that misses the curve. -/
def HasNullPush (A : ℝ × ℝ → M) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ D : ℂ → M, Continuous D ∧
    (∀ u : ℝ, D (Complex.exp (u * Complex.I)) = A (u, s)) ∧ ∀ z u, D z ≠ A (u, 0)

/-- Null pushes depend on the map near the curve only. -/
theorem HasNullPush.congr {A B : ℝ × ℝ → M} (h : HasNullPush A)
    (hAB : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u, A (u, s) = B (u, s)) : HasNullPush B := by
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds hAB] with s hs hs'
  simpa only [← hs', ← hAB.self_of_nhds] using hs

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The differential of a smooth retraction is left inverse to that of the embedding. -/
theorem mfderiv_retraction_apply {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin N))} {r : EuclideanSpace ℝ (Fin N) → M}
    (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι) (hU : IsOpen U) (hr : ContMDiffOn (𝓡 N) (𝓡 3) ∞ r U)
    (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x) (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 N) (𝓡 3) r (ι x) (mfderiv (𝓡 3) (𝓡 N) ι x v) = v := by
  have h1 : MDifferentiableAt (𝓡 N) (𝓡 3) r (ι x) :=
    (hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp)
  have h2 := h1.hasMFDerivAt.comp x (hι.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
  have h3 : r ∘ ι = id := funext hinv
  rw [h3] at h2
  exact DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_id x)) v

/-- **Null pushes go along with isotopies.** -/
theorem HasNullPush.of_isotopy {A : ℝ → ℝ × ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => A p.1 p.2)
    (hper : ∀ l u s, A l (u + 2 * Real.pi, s) = A l (u, s))
    (hinj : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u v, A l (u, 0) = A l (v, 0) →
      ∃ k : ℤ, u - v = k * (2 * Real.pi))
    (himm : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (A l) (u, 0)))
    (h : HasNullPush (A 0)) : HasNullPush (A 1) := by
  have : Nonempty M := ⟨A 0 0⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 3) (M := M)
  have hιi : Injective ι := LeftInverse.injective hinv
  set f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin N) := fun p => ι (A p.1 p.2) with hf
  have hfs : ContDiff ℝ ∞ f := (hι.comp hA).contDiff
  have hAl : ∀ l, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (A l) := fun l =>
    hA.comp (g := fun p : ℝ × ℝ × ℝ => A p.1 p.2) (f := fun q : ℝ × ℝ => (l, q))
      (contDiff_const.prodMk contDiff_id).contMDiff
  have hfd : ∀ l u s a b, fderiv ℝ f (l, u, s) (0, a, b) =
      mfderiv (𝓡 3) (𝓡 N) ι (A l (u, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (A l) (u, s) (a, b)) := by
    intro l u s a b
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => f (l, q)) _ (u, s) :=
      (hfs.differentiable (by simp) (l, u, s)).hasFDerivAt.comp (u, s)
        ((hasFDerivAt_const l (u, s)).prodMk (hasFDerivAt_id (u, s)))
    have h2 := (hι.mdifferentiableAt (by simp) (x := A l (u, s))).hasMFDerivAt.comp (u, s)
      ((hAl l).mdifferentiableAt (by simp) (x := (u, s))).hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1.hasMFDerivAt h2) (a, b)
  have key := eventually_isSimple_push (hfs.of_le (by simp)) (fun l u s => by simp [hf, hper])
    (fun l hl u v h => hinj l hl u v (hιi h)) (fun l hl u a b h => by
      rw [hfd] at h
      have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (A l) (u, 0) (a, b) = 0 := by
        have h3 := mfderiv_retraction_apply hι hU hr hmem hinv (A l (u, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (A l) (u, 0) (a, b))
        exact h3.symm.trans ((congrArg _ h).trans (map_zero _))
      exact Prod.mk_eq_zero.1 ((injective_iff_map_eq_zero _).1 (himm l hl u) _ h1))
  have hσ : ∀ l : ℝ, Real.smoothTransition l ∈ Icc (0 : ℝ) 1 := fun l =>
    ⟨Real.smoothTransition.nonneg l, Real.smoothTransition.le_one l⟩
  have hne : ∀ l u s, fderiv ℝ f (l, u, s) (0, 1, 0) ≠ 0 →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => A l (u, s)) u ≠ 0 := by
    intro l u s h0 h1
    have h2 := ((hAl l).mdifferentiableAt (by simp) (x := (u, s))).hasMFDerivAt.comp u
      ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const s u)).hasMFDerivAt
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (A l) (u, s) (1, 0) = 0 :=
      (DFunLike.congr_fun h2.mfderiv (1 : ℝ)).symm.trans (DFunLike.congr_fun h1 (1 : ℝ))
    exact h0 ((hfd l u s 1 0).trans ((congrArg _ h3).trans (map_zero _)))
  filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds key] with s hs hs0 hk
  obtain ⟨D, hD, hDs, hD0⟩ := hs
  let F : ℝ → Knot.Link (𝓡 3) M 2 := fun l => {
    toFun := fun i u => A (Real.smoothTransition l) (u, ![0, s] i)
    contMDiff' := fun i => (hAl _).comp (contDiff_id.prodMk contDiff_const).contMDiff
    periodic' := fun i u => hper _ _ _
    mfderiv_ne_zero' := fun i u => by
      fin_cases i
      · exact hne _ _ _ (key.self_of_nhds _ (hσ l) u u).1
      · exact hne _ _ _ (hk _ (hσ l) u u).1
    injective' := fun i j u v h => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, hinj _ (hσ l) u v h⟩
      · exact absurd ((hk _ (hσ l) u v).2.2 (congrArg ι h)) (ne_of_gt hs0)
      · exact absurd ((hk _ (hσ l) v u).2.2 (congrArg ι h.symm)) (ne_of_gt hs0)
      · exact ⟨rfl, (hk _ (hσ l) u v).2.1 (congrArg ι h)⟩ }
  have hF : Knot.Link.IsSmoothFamily F := fun i => by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2, ![0, s] i) :=
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_snd.prodMk_space contMDiff_const)
    exact hA.comp h1
  obtain ⟨ψ, hψ, -⟩ := Knot.Link.exists_homeomorph_of_isotopy F hF isOpen_univ
    (fun _ _ _ _ => mem_univ _)
  have h0 : ∀ u, ψ (A 0 (u, 0)) = A 1 (u, 0) := fun u => by simpa [F] using hψ 0 u
  have h1 : ∀ u, ψ (A 0 (u, s)) = A 1 (u, s) := fun u => by simpa [F] using hψ 1 u
  refine ⟨ψ ∘ D, ψ.continuous.comp hD, fun u => ?_, fun z u h => hD0 z u (ψ.injective ?_)⟩
  · rw [comp_apply, hDs, h1]
  · rw [h0]
    exact h

/-- **The push depends on the side only.** -/
theorem HasNullPush.of_sameSide {A B : ℝ × ℝ → M} (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ A)
    (hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ B)
    (hpA : ∀ u s, A (u + 2 * Real.pi, s) = A (u, s))
    (hpB : ∀ u s, B (u + 2 * Real.pi, s) = B (u, s)) (hAB : ∀ u, B (u, 0) = A (u, 0))
    (hinj : ∀ u v, A (u, 0) = A (v, 0) → ∃ k : ℤ, u - v = k * (2 * Real.pi))
    {t v w : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ht : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) A (u, 0) (1, 0) = t u) (ht0 : ∀ u, t u ≠ 0)
    (hv : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) A (u, 0) (0, 1) = v u)
    (hw : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) B (u, 0) (0, 1) = w u)
    (hside : ∀ u, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, (1 - a) • v u + a • w u ≠ b • t u)
    (h : HasNullPush A) : HasNullPush B := by
  have : Nonempty M := ⟨A 0⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 3) (M := M)
  have hιA : ContDiff ℝ ∞ fun q => ι (A q) := (hι.comp hA).contDiff
  have hιB : ContDiff ℝ ∞ fun q => ι (B q) := (hι.comp hB).contDiff
  have hx0 : ∀ a u : ℝ, (1 - a) • ι (A (u, 0)) + a • ι (B (u, 0)) = ι (A (u, 0)) := fun a u => by
    rw [hAB, ← add_smul, sub_add_cancel, one_smul]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ u,
      (1 - a) • ι (A (u, s)) + a • ι (B (u, s)) ∈ U := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi),
        (1 - p.1) • ι (A (p.2, s)) + p.1 • ι (B (p.2, s)) ∈ U := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
      have h1 : Continuous fun z : ℝ × ℝ × ℝ => (z.2.2, z.1) := by fun_prop
      have h2 : Continuous fun z : ℝ × ℝ × ℝ =>
          (1 - z.2.1) • ι (A (z.2.2, z.1)) + z.2.1 • ι (B (z.2.2, z.1)) :=
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).smul
          (hιA.continuous.comp h1)).add
          ((continuous_fst.comp continuous_snd).smul (hιB.continuous.comp h1))
      exact h2.continuousAt.eventually_mem (hU.mem_nhds (by simpa only [hx0] using hmem _))
    filter_upwards [h1] with s hs a ha u
    obtain ⟨u', hu', e⟩ := Periodic.exists_mem_Ico₀ (f := fun u => (A (u, s), B (u, s)))
      (c := 2 * Real.pi) (fun u => by simp only [hpA, hpB]) Real.two_pi_pos u
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2]
    exact hs (a, u') ⟨ha, Ico_subset_Icc_self hu'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  set φ : ℝ → ℝ := fun s => β s * s with hφ
  have hφs : ContDiff ℝ ∞ φ := β.contDiff.mul contDiff_id
  have hφ0 : ∀ᶠ s in 𝓝 (0 : ℝ), φ s = s := by
    filter_upwards [β.eventuallyEq_one] with s hs
    simp [hφ, hs]
  have hφε : ∀ s, φ s ∈ Metric.ball (0 : ℝ) ε := fun s => by
    rw [mem_ball_zero_iff, hφ, norm_mul, Real.norm_of_nonneg β.nonneg]
    by_cases hs : ‖s‖ < ε
    · exact (mul_le_of_le_one_left (norm_nonneg s) β.le_one).trans_lt hs
    · rwa [β.zero_of_le_dist (by simpa using hs), zero_mul]
  have hσ : ∀ l : ℝ, Real.smoothTransition l ∈ Icc (0 : ℝ) 1 := fun l =>
    ⟨Real.smoothTransition.nonneg l, Real.smoothTransition.le_one l⟩
  let C : ℝ → ℝ × ℝ → M := fun l q => r ((1 - Real.smoothTransition l) • ι (A (q.1, φ q.2)) +
    Real.smoothTransition l • ι (B (q.1, φ q.2)))
  have hC : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => C p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, φ p.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk (hφs.comp (contDiff_snd.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact hr.comp_contMDiff (((contDiff_const.sub h2).smul (hιA.comp h1)).add
      (h2.smul (hιB.comp h1))).contMDiff fun p => hball _ (hφε _) _ (hσ _) _
  have hC0 : ∀ l u, C l (u, 0) = A (u, 0) := fun l u => by
    simp only [C, hφ0.self_of_nhds, hx0, hinv]
  have h0 : HasNullPush (C 0) := h.congr (by
    filter_upwards [hφ0] with s hs u
    simp [C, hs, hinv])
  refine (HasNullPush.of_isotopy hC (fun l u s => by simp only [C, hpA, hpB]) (fun l hl u v h => ?_)
    (fun l hl u => ?_) h0).congr (by
      filter_upwards [hφ0] with s hs u
      simp [C, hs, hinv])
  · rw [hC0, hC0] at h
    exact hinj u v h
  · have h1 := ((hιA.differentiable (by simp) (u, 0)).hasFDerivAt.fun_const_smul
      (1 - Real.smoothTransition l)).fun_add
        ((hιB.differentiable (by simp) (u, 0)).hasFDerivAt.fun_const_smul
          (Real.smoothTransition l))
    have h2 : HasMFDerivAt (𝓡 N) (𝓡 3) r
        ((1 - Real.smoothTransition l) • ι (A (u, 0)) + Real.smoothTransition l • ι (B (u, 0)))
        (mfderiv (𝓡 N) (𝓡 3) r (ι (A (u, 0)))) := by
      rw [hx0]
      exact ((hr.contMDiffAt (hU.mem_nhds (hmem _))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (HasMFDerivAt.comp (u, (0 : ℝ)) h2 h1.hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := C l) (by
        filter_upwards [(continuous_snd.tendsto (u, (0 : ℝ))).eventually hφ0] with q hq
        simp [C, hq])
    rw [h3.mfderiv]
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨a, b⟩ := q
    have hd : ∀ {f : ℝ × ℝ → M} {x y : EuclideanSpace ℝ (Fin 3)},
        ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f → mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (u, 0) (1, 0) = x →
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (u, 0) (0, 1) = y →
        fderiv ℝ (fun q => ι (f q)) (u, 0) (a, b) =
          mfderiv (𝓡 3) (𝓡 N) ι (f (u, 0)) (a • x + b • y) := by
      rintro f x y hf rfl rfl
      have h4 := (hι.mdifferentiableAt (by simp) (x := f (u, 0))).hasMFDerivAt.comp (u, (0 : ℝ))
        (hf.mdifferentiableAt (by simp) (x := (u, (0 : ℝ)))).hasMFDerivAt
      have h5 : ∀ D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
          D (a, b) = a • D (1, 0) + b • D (0, 1) :=
        fun D => by rw [← map_smul, ← map_smul, ← map_add]; simp
      have h6 := h4.mfderiv
      rw [mfderiv_eq_fderiv] at h6
      exact (DFunLike.congr_fun h6 (a, b)).trans
        (congrArg (mfderiv (𝓡 3) (𝓡 N) ι (f (u, 0))) (h5 _))
    have hBt : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) B (u, 0) (1, 0) = t u := by
      have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => (x, (0 : ℝ))) u _ :=
        ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (0 : ℝ) u)).hasMFDerivAt
      have h5 := (hA.mdifferentiableAt (by simp) (x := (u, (0 : ℝ)))).hasMFDerivAt.comp u h4
      have h6 := ((hB.mdifferentiableAt (by simp) (x := (u, (0 : ℝ)))).hasMFDerivAt.comp u
        h4).congr_of_eventuallyEq (f₁ := A ∘ fun x => (x, 0))
          (Eventually.of_forall fun x => (hAB x).symm)
      exact (DFunLike.congr_fun (hasMFDerivAt_unique h6 h5) (1 : ℝ)).trans (ht u)
    have h4 : a • t u + b • ((1 - Real.smoothTransition l) • v u + Real.smoothTransition l • w u) =
        0 := by
      have h5 := hd hA (ht u) (hv u)
      have h6 := hd hB hBt (hw u)
      rw [hAB] at h6
      have h7 := mfderiv_retraction_apply hι hU hr hmem hinv (A (u, 0)) (a • t u +
        b • ((1 - Real.smoothTransition l) • v u + Real.smoothTransition l • w u))
      have h8 : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N)) (c : ℝ),
          L (a • t u + b • ((1 - c) • v u + c • w u)) =
            (1 - c) • L (a • t u + b • v u) + c • L (a • t u + b • w u) := fun L c => by
        simp only [map_add, map_smul]
        module
      exact h7.symm.trans (Eq.trans (congrArg (mfderiv (𝓡 N) (𝓡 3) r (ι (A (u, 0)))) ((h8 _ _).trans
        (congrArg₂ (fun x y => (1 - Real.smoothTransition l) • x + Real.smoothTransition l • y)
          h5.symm h6.symm))) hq)
    have hb : b = 0 := by
      by_contra hb
      refine hside u _ (hσ l) (-(b⁻¹ * a)) ?_
      rw [← inv_smul_smul₀ hb ((1 - Real.smoothTransition l) • v u + _), neg_smul, mul_smul,
        ← smul_neg, eq_neg_of_add_eq_zero_right h4]
    rw [hb, zero_smul, add_zero] at h4
    exact Prod.ext ((smul_eq_zero.1 h4).resolve_right (ht0 u)) hb

end FurtherProofs.ContactClass
