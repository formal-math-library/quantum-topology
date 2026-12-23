/-
Rays from the points which a four-orbifold is punctured at.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.LoopGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space

/-!
# Rays from the points

Near the points which a four-orbifold is punctured at the lines of the new ends are rays: the time
is the logarithm of the inverse of the radius.  So the frame of the ends gives the radial vectors.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.mfderiv_self_eq`: the radial vectors in the frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [TopologicalSpace M'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [OrbifoldSpace I' M'] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] {n : ℕ} {T₀ : MetricFrame J N n}
  {T : MetricFrame I M (n + 1)} {T' : MetricFrame I' M' (n + 1)} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : M' → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : M' → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}

/-- **Radial vectors.**  In the coordinates `P` of the manifold over the orbifold the lines of the
cylinder are rays. -/
theorem mfderiv_self_eq {c : OpenPartialHomeomorph (ℝ × N) M'}
    (hc : T₀.cylinder.IsIdentification T' c) (hb : F'.IsBundleMap F j U B b) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V → Cover I M} {z : V}
    (hP : MDifferentiableAt 𝓘(ℝ, V) I P z) (hz : P z ∈ regular) {t : ℝ} {y : N}
    (hy : (t, y) ∈ c.source) (hj : c (t, y) ∈ j.source)
    (h : ∀ᶠ s in 𝓝 t, proj (P (Real.exp (t - s) • z)) = j (c (s, y))) :
    mfderiv 𝓘(ℝ, V) I P z z = -∑ l, B (c (t, y)) 0 l • T.cover.frame l (P z) := by
  obtain ⟨e', he'⟩ := hc (t, y) hy
  obtain ⟨e, W, C, c', he⟩ := hb.exists_lift hj
  have h0 : proj (P z) = j (c (t, y)) := by simpa using h.self_of_nhds
  have h1 : lift (proj (P z)) = e (e' (lift (t, y))) := by
    rw [he'.apply_lift, he.apply_lift, h0]
  obtain ⟨O, hO, hzO, -, hi⟩ := exists_injOn_proj hz
  obtain ⟨m, hm, hmz⟩ : ∃ m, IsMatched m (lift (proj (P z))) ∧ move m (lift (proj (P z))) = P z :=
    ⟨_, isMatched_base _, move_base _⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s => Real.exp (t - s) • z) t
      (ContinuousLinearMap.toSpanSingleton ℝ (-z)) := by
    have h3 : HasDerivAt (fun s => Real.exp (t - s) • z) (-z) t := by
      simpa using ((hasDerivAt_id t).const_sub t).exp.smul_const z
    exact h3.hasFDerivAt.hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun s => (s, (lift y : Cover J N))) t
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const _ t)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => P (Real.exp (t - s) • z)) t
      ((mfderiv 𝓘(ℝ, V) I P z).comp (ContinuousLinearMap.toSpanSingleton ℝ (-z))) := by
    have h5 (w : V) (hw : w = z) :
        HasMFDerivAt 𝓘(ℝ, V) I P w (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) I P z) :=
      hw ▸ hP.hasMFDerivAt
    exact (h5 _ (by simp)).comp t h2
  have he0 := he.lift_mem_source
  rw [← he'.apply_lift] at he0
  have hm0 : e (e' (lift (t, y))) ∈ (move m).source := h1 ▸ hm.1
  have h5 := ((he'.contMDiffAt he'.lift_mem_source).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    h3
  have h6 := ((he.contMDiffAt he0).mdifferentiableAt (by simp)).hasMFDerivAt.comp t h5
  have h7 := ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm0)
    |>.mdifferentiableAt (by simp)).hasMFDerivAt.comp t h6
  have h8 : (fun s => P (Real.exp (t - s) • z)) =ᶠ[𝓝 t]
      fun s => move m (e (e' (s, (lift y : Cover J N)))) := by
    have k1 : P (Real.exp (t - t) • z) ∈ O := by simpa using hzO
    have k2 : move m (e (e' (lift (t, y)))) ∈ O := h1 ▸ hmz.symm ▸ hzO
    filter_upwards [h, h4.continuousAt.eventually (hO.mem_nhds k1),
      h7.continuousAt.eventually (hO.mem_nhds k2),
      h3.continuousAt.eventually (e'.open_source.mem_nhds he'.lift_mem_source),
      h5.continuousAt.eventually (e.open_source.mem_nhds he0),
      h6.continuousAt.eventually ((move m).open_source.mem_nhds hm0)] with s hs k3 k4 k5 k6 k7
    refine hi k3 k4 (hs.trans ?_)
    exact ((proj_move m k7).trans ((he.proj_apply k6).trans (congrArg j ((he'.proj_apply k5).trans
      (congrArg (fun x => c (s, x)) (proj_lift y)))))).symm
  have h9 := congrArg (fun L : ℝ →L[ℝ] E => L 1)
    (hasMFDerivAt_unique (h4.congr_of_eventuallyEq h8.symm) h7)
  have h10 := he'.mfderiv_frame 0 he'.lift_mem_source (mem_insert _ _)
  have h11 := he.isBundleMap.mfderiv_frame 0 he.lift_mem_source
  rw [(he.apply_eq he.lift_mem_source (mem_insert _ _)).2.1, proj_lift, ← he'.apply_lift] at h11
  have h12 (i : Fin (n + 1)) : mfderiv I I (move m) (e (e' (lift (t, y))))
      (T.cover.frame i (e (e' (lift (t, y))))) = T.cover.frame i (P z) := by
    have h13 := T.mfderiv_frame i hm
    rwa [hmz, h1] at h13
  have h13 : mfderiv 𝓘(ℝ, V) I P z z = -(mfderiv I I (move m) (e (e' (lift (t, y))))
      (mfderiv I' I e (e' (lift (t, y))) (mfderiv (𝓘(ℝ, ℝ).prod J) I' e' (lift (t, y))
        (T₀.cylinder.cover.frame 0 (lift (t, y)))))) := by
    refine neg_eq_iff_eq_neg.1 ?_
    refine Eq.trans ?_ h9
    show -mfderiv 𝓘(ℝ, V) I P z z = mfderiv 𝓘(ℝ, V) I P z ((1 : ℝ) • -z)
    rw [one_smul]
    exact (map_neg _ _).symm
  rw [h13, h10, h11, map_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg (fun v : E => B (c (t, y)) 0 l • v) (h12 l)))

end FurtherProofs.Orbifold.QuaternionBundle
