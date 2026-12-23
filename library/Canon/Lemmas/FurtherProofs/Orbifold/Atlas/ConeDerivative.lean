/-
Derivatives of functions on manifolds with a surface of cone angle `π`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# Derivatives along the singular surface

A manifold has the cone angle `π` along a submanifold.  A function which is smooth on the manifold
is smooth on the double cover.  There its derivative at a singular point does not vanish if the
function changes along the submanifold.

## Main results

* `FurtherProofs.Orbifold.IsRootAt.exists_mfderiv_eq`: the derivative of a branched double cover.
* `FurtherProofs.Orbifold.MetricFrame.exists_frameDeriv_ne_zero`: functions which change along a
  curve.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover lift proj)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M]

/-- **The derivative of a branched double cover** has all vectors as values where the function does
not vanish, and those along its zeros elsewhere. -/
theorem IsRootAt.exists_mfderiv_eq {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {p : N → M} {f : M → ℂ} {w : N → ℂ} {y : N} (h : IsRootAt I J p f w y)
    (hE : finrank ℝ E = finrank ℝ F) (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f (p y))
    (hs : f (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y))) {u : TangentSpace J (p y)}
    (hu : f (p y) = 0 → mfderiv J 𝓘(ℝ, ℂ) f (p y) u = 0) : ∃ v, mfderiv I J p y v = u := by
  by_cases h0 : f (p y) = 0
  · obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (hs h0)
    obtain ⟨t, ht, ht0⟩ := exists_coordinates hm (hs h0)
    have hp := h.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
    have ht' := ht.self_of_nhds.mdifferentiableAt (by simp)
    have h1 := h.isLocalDiffeomorphAt (hE.trans hm) hf ht ht0
    obtain ⟨v, hv⟩ := (h1.mfderivToContinuousLinearEquiv (by simp)).surjective
      (0, mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) t (p y) u)
    have h2 := mfderiv_prodMk (h.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
      (ht'.comp y hp)
    have h3 := Prod.ext_iff.1 ((congrArg (fun D : TangentSpace I y →L[ℝ]
      ℂ × EuclideanSpace ℝ (Fin m) => D v) h2).symm.trans hv)
    refine ⟨v, sub_eq_zero.1 (ht0 _ ?_ ?_)⟩
    · rw [map_sub, hu h0, sub_zero]
      exact (h.two_mul_eq hf (c := 0) h3.1 rfl).symm.trans (mul_zero _)
    · rw [map_sub, sub_eq_zero]
      refine Eq.trans ?_ h3.2
      show _ = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (t ∘ p) y v
      rw [mfderiv_comp y ht' hp]
      rfl
  · exact ((h.isLocalDiffeomorphAt_proj hE hf h0).mfderivToContinuousLinearEquiv
      (by simp)).surjective u

/-- **Functions which change along a curve.**  The function `g` on the manifold `M` has a derivative
on the orbifold at a point if it changes along a curve through this point, which lies in the
singular surface if the point does. -/
theorem MetricFrame.exists_frameDeriv_ne_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
    [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : ConeStructure J M} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
    (T : MetricFrame I X n) {h : X → M} {x : X}
    (hh : OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) I 𝓘(ℝ, F) h x) {g : M → ℝ}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (h x)) {c : ℝ → M} (hc : MDifferentiableAt 𝓘(ℝ) J c 0)
    (h0 : c 0 = h x) (hz : h x ∈ D.zeros → ∀ᶠ t in 𝓝 0, c t ∈ D.zeros)
    (hgc : deriv (g ∘ c) 0 ≠ 0) : ∃ i, T.frameDeriv i (g ∘ h) x ≠ 0 := by
  obtain ⟨j, e, he, hj⟩ := hh
  have he' : _root_.IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ e (lift x) :=
    ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, he.contMDiffOn, he.contMDiffOn_symm⟩,
      he.lift_mem_source, fun _ _ => rfl⟩
  obtain ⟨k, w, hk, hw⟩ := (ConeManifold.isCoverAt (e (lift x))).comp he'
  let p : Cover I X → M := (proj : _ → ConeManifold D) ∘ e
  have hx : p (lift x) = h x := by
    show proj (e (lift x)) = h x
    rw [he.proj_apply he.lift_mem_source, OrbifoldSpace.proj_lift]
    exact hj.self_of_nhds.symm
  have hpc : p (lift x) = c 0 := hx.trans h0.symm
  change p (lift x) ∈ _ at hk
  change IsRootAt I J p _ w _ at hw
  have hE : finrank ℝ E = finrank ℝ F :=
    (he'.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have hf := (D.eventually_contMDiffAt hk).self_of_nhds.mdifferentiableAt (by simp)
  have hp := hw.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ := hw.exists_mfderiv_eq hE hf (D.surjective_mfderiv hk)
    (u := mfderiv 𝓘(ℝ) J c 0 (1 : ℝ)) fun h1 => by
      have h2 : D.equation k ∘ c =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hz (hx ▸ (D.isEquationSystem.eq_zero_iff hk).1 h1),
          hc.continuousAt ((D.isEquationSystem.isOpen k).mem_nhds (hpc ▸ hk))] with t ht ht'
          using (D.isEquationSystem.eq_zero_iff ht').2 ht
      have h3 := h2.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ))
      rw [mfderiv_comp 0 (hpc ▸ hf) hc, mfderiv_const] at h3
      rw [hpc]
      exact congrArg (fun D : ℝ →L[ℝ] ℂ => D 1) h3
  have h2 : (g ∘ h) ∘ proj =ᶠ[𝓝 (lift x)] g ∘ p := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      OrbifoldSpace.continuous_proj.continuousAt.eventually (by rwa [OrbifoldSpace.proj_lift])]
      with y hy hy' using congrArg g (hy'.trans (he.proj_apply hy).symm)
  have h3 : mfderiv I 𝓘(ℝ) ((g ∘ h) ∘ proj) (lift x) v =
      deriv (g ∘ c) 0 := by
    have h4 := mfderiv_comp 0 (h0 ▸ hg) hc
    rw [h2.mfderiv_eq, mfderiv_comp _ (hx ▸ hg) hp]
    refine (congrArg (mfderiv J 𝓘(ℝ) g (p (lift x))) hv).trans ?_
    rw [hpc]
    refine (congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) h4).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv
  by_contra! h4
  refine hgc (h3.symm.trans ?_)
  have hk' := T.cover.mem_source_index (lift x)
  refine LinearMap.congr_fun (g := 0) (((T.cover.isLocalFrameOn _).toBasisAt hk').ext (f₁ :=
    (mfderiv I 𝓘(ℝ) ((g ∘ h) ∘ proj) (lift x)).toLinearMap)
    fun i => ?_) v
  rw [IsLocalFrameOn.toBasisAt_coe]
  refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun i' _ => (map_smul _ _ _).trans ?_)
  exact mul_eq_zero_of_right _ (h4 i')

end FurtherProofs.Orbifold
