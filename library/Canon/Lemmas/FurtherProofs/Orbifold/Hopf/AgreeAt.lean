/-
Frames of a Hopf map for bundles which agree with its bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback

/-!
# Frames of Hopf maps near a point

A bundle may agree near a point with that of a Hopf map, along a map of orbifolds.  Then it has
smooth frames there which belong to the square roots of the two functions, and also to those of
positive multiples of the functions.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_frame_of_agreesAt`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Positive factors do not change the sign of a root. -/
private theorem rootSign_ofReal_mul {s : ℝ} (hs : 0 < s) (u : ℂ) : rootSign (s * u) = rootSign u := by
  simp [rootSign, hs.ne', mul_pos_iff_of_pos_left hs, mul_nonneg_iff_of_pos_left hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]
  [FiniteDimensional ℝ E] [OrbifoldSpace I M] [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I N n} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {ψ : M → ℂ × ℂ}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The frames of a Hopf map** are frames of another bundle which agrees with the given one, and
of functions which are positive multiples of the given ones. -/
theorem QuaternionBundle.IsHopfBy.exists_frame_of_agreesAt (h : F.IsHopfBy ψ U) {G : N → M} {x : N}
    (hG : F'.AgreesAt F.toMetricBundle G x) {ψ' : N → ℂ × ℂ} {c : Cover I N → ℝ × ℝ}
    (hc : ∀ᶠ y in 𝓝 (lift x : Cover I N), ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ c y ∧ 0 < (c y).1 ∧
      0 < (c y).2 ∧ ψ' (proj y) = ((c y).1 * (ψ (G (proj y))).1, (c y).2 * (ψ (G (proj y))).2)) :
    ∃ W r, ∃ V : Cover I N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], lift x ∈ W ∧ IsRoot I ψ' W r ∧
      (∀ p, ∀ y ∈ W, F'.cover.IsSmoothAt (fun z => V z p) y) ∧
        ∀ y ∈ W, y ∈ insert (lift x) regular →
          V y = (signTurn (rootSign (r y).1) (rootSign (r y).2)).trans (U (G (proj y))) := by
  obtain ⟨j, hj, hjG, hF⟩ := hG
  obtain ⟨e, R, he⟩ := hF.isCovered x hj
  obtain ⟨W, r, P, hW, hr, hP, hPU⟩ := h.exists_frame (j x)
  have hp : ∀ᶠ y in 𝓝 (lift x : Cover I N), j (proj y) = G (proj y) := by
    rw [← proj_lift (I := I) x] at hjG
    exact continuous_proj.continuousAt.eventually hjG
  obtain ⟨D, hD, hDo, hxD⟩ := eventually_nhds_iff.1 (hc.and hp)
  have hsm (y) (hy : y ∈ (e.source ∩ e ⁻¹' W) ∩ D) : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞
      (fun y => ((√(c y).1 : ℂ) * (r (e y)).1, (√(c y).2 : ℂ) * (r (e y)).2)) y := by
    obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := hD y hy.2
    have h4 : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ (r ∘ e) y :=
      (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hy.1.2)).comp y
        (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy.1.1))
    have h5 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ × ℂ =>
        ((√p.1.1 : ℂ) * p.2.1, (√p.1.2 : ℂ) * p.2.2)) (c y, r (e y)) := by
      have h6 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ × ℂ => (√p.1.1 : ℂ)) (c y, r (e y)) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _
          (contDiffAt_fst.fst.sqrt h2.ne')
      have h7 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℂ × ℂ => (√p.1.2 : ℂ)) (c y, r (e y)) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _
          (contDiffAt_fst.snd.sqrt h3.ne')
      exact (h6.mul contDiffAt_snd.fst).prodMk (h7.mul contDiffAt_snd.snd)
    exact h5.contMDiffAt.comp y (h1.prodMk_space h4)
  refine ⟨(e.source ∩ e ⁻¹' W) ∩ D,
    fun y => ((√(c y).1 : ℂ) * (r (e y)).1, (√(c y).2 : ℂ) * (r (e y)).2),
    fun z => (P (e z)).trans (R z).symm,
    ⟨⟨he.lift_mem_source, by rwa [mem_preimage, he.apply_lift]⟩, hxD⟩,
    ⟨(e.isOpen_inter_preimage hr.isOpen).inter hDo, fun y hy => (hsm y hy).contMDiffWithinAt,
      fun {y} hy => ?_⟩, fun p y hy => ?_, fun y hy hy' => ?_⟩
  · obtain ⟨⟨-, h2, h3, h4⟩, h5⟩ := hD y hy.2
    have h6 := hr.sq_eq hy.1.2
    rw [he.proj_apply hy.1.1, h5] at h6
    rw [h4, ← h6, mul_pow, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt h2.le,
      Real.sq_sqrt h3.le]
  · refine ((he.isCovered.symm he.contMDiffOn_symm).isSmoothAt (f := fun z => P z p) (y := y)
      he.contMDiffOn hy.1.1 (hP p (e y) hy.1.2)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hy.1.1] with z hz
    exact congrArg (fun u => (R u).symm (P (e z) p)) (e.left_inv hz).symm
  · obtain ⟨⟨-, h2, h3, -⟩, h5⟩ := hD y hy.2
    have h1 : e y ∈ insert (lift (j x)) regular :=
      hy'.imp (fun h2 : y = lift x => by rw [h2, he.apply_lift]) (he.mem_regular_iff hy.1.1).2
    rw [rootSign_ofReal_mul (Real.sqrt_pos.2 h2), rootSign_ofReal_mul (Real.sqrt_pos.2 h3), ← h5,
      ← he.proj_apply hy.1.1, ← hPU (e y) hy.1.2 h1]
    show (P (e y)).trans (R y).symm = P (e y)
    rw [he.apply_eq hy.1.1 hy']
    rfl

end FurtherProofs.Orbifold
