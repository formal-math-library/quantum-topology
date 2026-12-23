/-
Twisted fibres of the bundles of Hopf maps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SignChange
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique

/-!
# Twisted fibres of the bundles of Hopf maps

Near a zero of one of the two functions, the change of the sign of its square root is a symmetry of
the manifold over the orbifold, which acts on the fibre of the bundle as the conjugation by `i` or
that by `j`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.isTwistedAt`: the bundle of a Hopf map is
  twisted along the zeros of the two functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ}

namespace QuaternionBundle.IsHopfBy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
  {T : MetricFrame I M n} {F : QuaternionBundle T} {ψ : M → ℂ × ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsHopfBy ψ U) (hψ : IsHopfMap I ψ) (h' : IsHopfSpace I ψ)
include h hψ h'

/-- **The signs keep the values of smooth sections** at the zeros. -/
theorem signTurn_symm_apply {x : M} {a b : ℤˣ} (ha : a = 1 ∨ (ψ x).1 = 0) (hb : b = 1 ∨ (ψ x).2 = 0)
    {f : M → ℍ[ℝ]} (hf : F.IsSmoothAt f x) :
    signTurn a b ((U x).symm (f x)) = (U x).symm (f x) := by
  obtain ⟨W, r, V, hW, hr, hV, hVU⟩ := h.exists_frame x
  obtain ⟨e, he, her⟩ := h'.exists_isLift_refl hψ ha hb hr hW
  have h2 : Tendsto e (𝓝 (lift x)) (𝓝 (lift x)) := by simpa using he.tendsto_lift
  have h3 (p : ℍ[ℝ]) := tendsto_nhds_unique_of_frequently_eq
    (((hV p _ hW).add hf).continuousAt_norm.tendsto.comp h2)
    ((hV (signTurn a b p) _ hW).add hf).continuousAt_norm
    ((mem_closure_iff_frequently.1 (dense_regular (lift x))).mp (by
      filter_upwards [e.open_source.mem_nhds he.lift_mem_source, hr.isOpen.mem_nhds hW,
        h2 (hr.isOpen.mem_nhds hW)] with y hy hyW hyW' hyr
      have h4 := h'.mem_regular_iff.1 hyr
      rw [← hr.sq_eq hyW] at h4
      have h5 : V (e y) p = V y (signTurn a b p) := by
        rw [hVU _ hyW' (.inr ((he.mem_regular_iff hy).2 hyr)),
          hVU _ hyW (.inr hyr), her y hy, he.proj_apply hy,
          rootSign_mul (.inr (ne_zero_pow two_ne_zero h4.1)),
          rootSign_mul (.inr (ne_zero_pow two_ne_zero h4.2)), mul_comm a, mul_comm b]
        exact congrArg (U (proj y)) (signTurn_signTurn _ _ _ _ p).symm
      exact (congrArg₂ (fun p q => ‖p + f q‖) h5 (he.proj_apply hy) :)))
  obtain ⟨p, hp⟩ := (V (lift x)).surjective (f x)
  have h4 := h3 (-signTurn a b p)
  simp only [Function.comp_apply, map_neg, signTurn_signTurn, Int.units_mul_self, signTurn_one,
    proj_lift, LinearIsometryEquiv.coe_refl, id_eq, hp, neg_add_cancel, norm_zero, norm_eq_zero,
    neg_add_eq_zero] at h4
  have h5 := (V (lift x)).injective (h4.trans hp.symm)
  rw [← hp, hVU _ hW (mem_insert _ _), proj_lift, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, signTurn_signTurn, mul_comm a, mul_comm b,
    ← signTurn_signTurn, h5]

/-- **The bundle of a Hopf map** is twisted along the zeros of the two functions. -/
theorem isTwistedAt {x : M} (hx : (ψ x).1 = 0 ∨ (ψ x).2 = 0) :
    F.toMetricBundle.IsTwistedAt x := by
  obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k.imK = 1 := ⟨⟨0, 0, 0, 1⟩, rfl⟩
  refine ⟨U x k, fun f hf hfx => ?_⟩
  have h1 {a b : ℤˣ} (ha : a = 1 ∨ (ψ x).1 = 0) (hb : b = 1 ∨ (ψ x).2 = 0) :
      ((a : ℤ) : ℝ) * (b : ℤ) = 1 := by
    have h2 := congrArg QuaternionAlgebra.imK (h.signTurn_symm_apply hψ h' ha hb hf)
    rwa [hfx, LinearIsometryEquiv.symm_apply_apply, signTurn_apply, hk, mul_one] at h2
  obtain hx | hx := hx
  · have := h1 (a := -1) (.inr hx) (.inl rfl)
    norm_num at this
  · have := h1 (b := -1) (.inl rfl) (.inr hx)
    norm_num at this

end QuaternionBundle.IsHopfBy

end FurtherProofs.Orbifold

end
