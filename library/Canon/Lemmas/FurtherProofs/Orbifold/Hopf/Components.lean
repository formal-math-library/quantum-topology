/-
The components of sections of a bundle which is given by two complex functions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Factor

/-!
# Components of sections

The fibres of the bundle of a Hopf map are identified with the quaternions.  These identifications
jump with the signs of the square roots, and so do the components of a smooth section.  So where a
component is not zero, its sign and the principal roots give a continuous root.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_root`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- A function is continuous at a point if near each chosen point it is given by a smooth function
on the manifold, at the regular points and at the chosen one. -/
private theorem continuousAt_of_exists (T : MetricFrame I X n) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {s : X → V} {x : X}
    (h : ∀ᶠ z in 𝓝 x, ∃ g : Cover I X → V, ContMDiffAt I 𝓘(ℝ, V) ∞ g (lift z) ∧
      s ∘ proj =ᶠ[𝓝[insert (lift z) regular] lift z] g) : ContinuousAt s x := by
  obtain ⟨g, hg, hs⟩ := h.self_of_nhds
  have h1 : s ∘ proj =ᶠ[𝓝 (lift x)] g :=
    MetricBundle.eventuallyEq_of_exists (F := .trivial T V) h hg
      (hs.filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
  have h2 : ContinuousAt (s ∘ proj) (lift x : Cover I X) :=
    hg.continuousAt.congr h1.symm
  have h3 := map_proj_nhds (lift x : Cover I X)
  rw [proj_lift] at h3
  rw [ContinuousAt, ← h3, tendsto_map'_iff]
  exact h2.tendsto.trans (congrArg (fun y => 𝓝 (s y)) (proj_lift x)).le

private theorem eq_rootSign_mul {u v : ℂ} (h : u ^ 2 = v ^ 2) (hv : rootSign v = 1) :
    u = (rootSign u : ℤ) * v := by
  obtain rfl | h1 := sq_eq_sq_iff_eq_or_eq_neg.1 h
  · simp [hv]
  · obtain rfl | h0 := eq_or_ne v 0
    · simpa using h1
    · have h2 : rootSign u = -1 := by
        simpa [h1, hv] using rootSign_mul (a := -1) (.inr h0)
      rw [h2, h1]
      simp

/-- **The components of a smooth section** give continuous roots where they are not zero.  Here the
signs of two square roots act on the quaternion `e` as `k`, and the same signs turn up in the
function `m` of the square roots. -/
theorem QuaternionBundle.IsHopfBy.exists_root {T : MetricFrame I X n} {F : QuaternionBundle T}
    {ψ : X → ℂ × ℂ} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsHopfBy ψ U) {f : X → ℍ[ℝ]}
    (hf : F.IsSmooth f) {e : ℍ[ℝ]} {k : ℤˣ → ℤˣ → ℤˣ} {m : ℂ × ℂ → ℂ}
    (he : ∀ a b, signTurn a b e = ((k a b : ℤ) : ℝ) • e) (hm : ContDiff ℝ ∞ m)
    (hk : ∀ (a b : ℤˣ) u v, m ((a : ℤ) * u, (b : ℤ) * v) = (k a b : ℤ) * m (u, v)) :
    ∃ ρ : X → ℂ, ∀ x, ⟪U x e, f x⟫ ≠ 0 → ∀ᶠ y in 𝓝 x, ContinuousAt ρ y ∧
      ∃ u v, (u ^ 2, v ^ 2) = ψ y ∧ ρ y ^ 2 = m (u, v) ^ 2 := by
  choose p hp hp' using exists_rootSign_eq_one
  let c (x : X) : ℝ := ⟪U x e, f x⟫
  let q (x : X) : ℂ := m (p (ψ x).1, p (ψ x).2)
  have hsq {K : Type} [Ring K] (a : ℤˣ) : ((a : ℤ) : K) * ((a : ℤ) : K) = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or a <;> simp
  -- the component and the root near a chosen point
  have h1 (x : X) : ∃ (G : Cover I X → ℝ) (R : Cover I X → ℂ), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ G (lift x) ∧
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ R (lift x) ∧ ∀ᶠ y in 𝓝[insert (lift x) regular] lift x,
        ∃ a : ℤˣ, c (proj y) = (a : ℤ) * G y ∧ q (proj y) = (a : ℤ) * R y := by
    obtain ⟨W, r, V, hx, hr, hV, hVU⟩ := h.exists_frame x
    refine ⟨fun y => ⟪V y e, f (proj y)⟫, fun y => m (r y),
      F.cover.isParallelPairing_inner.isSmoothAt (hV e _ hx) (hf.isSmoothAt x),
      hm.contMDiff.contMDiffAt.comp _ (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hx)), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hr.isOpen.mem_nhds hx)]
      with y hy hyW
    have h2 := hr.sq_eq hyW
    refine ⟨k (rootSign (r y).1) (rootSign (r y).2), ?_, ?_⟩
    · rw [hVU y hyW hy, LinearIsometryEquiv.trans_apply, he, map_smul, real_inner_smul_left,
        ← mul_assoc, hsq, one_mul]
    · have h3 : r y = ((rootSign (r y).1 : ℤ) * p (ψ (proj y)).1,
          (rootSign (r y).2 : ℤ) * p (ψ (proj y)).2) :=
        Prod.ext (eq_rootSign_mul (by rw [hp, ← h2]) (hp' _))
          (eq_rootSign_mul (by rw [hp, ← h2]) (hp' _))
      nth_rw 3 [h3]
      rw [hk, ← mul_assoc, hsq, one_mul]
  -- the square of the component is continuous
  have h2 (x : X) : ContinuousAt (fun x => c x ^ 2) x := by
    refine continuousAt_of_exists T (.of_forall fun z => ?_)
    obtain ⟨G, R, hG, -, h2⟩ := h1 z
    refine ⟨fun y => G y ^ 2, hG.pow 2, h2.mono fun y ⟨a, ha, _⟩ => ?_⟩
    obtain rfl | rfl := Int.units_eq_one_or a <;> simp [ha]
  have h3 {x : X} (hx : c x ≠ 0) : ∀ᶠ y in 𝓝 x, c y ≠ 0 :=
    ((h2 x).eventually_ne (pow_ne_zero 2 hx)).mono fun y hy => ne_zero_pow two_ne_zero hy
  refine ⟨fun x => (SignType.sign (c x) : ℝ) • q x, fun x hx => (h3 hx).mono fun y hy =>
    ⟨continuousAt_of_exists T ((h3 hy).mono fun z hz => ?_), p (ψ y).1, p (ψ y).2, by rw [hp, hp],
      ?_⟩⟩
  · obtain ⟨G, R, hG, hR, h4⟩ := h1 z
    have h5 : G (lift z) ≠ 0 := fun h5 => hz (by
      obtain ⟨a, ha, -⟩ := h4.self_of_nhdsWithin (mem_insert _ _)
      rw [← proj_lift (I := I) z, ha, h5, mul_zero])
    have h6 : ∀ᶠ y in 𝓝 (lift z : Cover I X), SignType.sign (G y) = SignType.sign (G (lift z)) :=
      ((continuousAt_sign_of_ne_zero h5).comp hG.continuousAt).eventually_mem
        ((isOpen_discrete {SignType.sign (G (lift z))}).mem_nhds rfl)
    refine ⟨fun y => (SignType.sign (G (lift z)) : ℝ) • R y,
      (contDiff_const_smul _).contMDiff.contMDiffAt.comp _ hR, ?_⟩
    filter_upwards [h4, mem_nhdsWithin_of_mem_nhds h6] with y ⟨a, ha, ha'⟩ hy
    rw [Function.comp_apply, ha, ha', ← hy]
    obtain rfl | rfl := Int.units_eq_one_or a <;> simp [Left.sign_neg]
  · obtain h4 | h4 := lt_or_gt_of_ne hy
    · simp [c, q, sign_neg h4]
    · simp [c, q, sign_pos h4]

end FurtherProofs.Orbifold
