import Canon.Lemmas.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Preimages of submanifolds under smooth maps of open sets

The spaces of embedded bordisms use global linear maps between ambient spaces.  Here a
submanifold is pulled back along a smooth map that is defined on an open set, the situation of
curves read in tubular coordinates.

## Main results

* `HigherFusion.exists_contDiff_eventuallyEq`: a smooth germ has a global smooth representative.
* `HigherFusion.exists_isLocalEquation_preimage`: transverse preimages of local equations.
* `HigherFusion.isSubmersiveOnAt_preimage`: submersivity on a transverse preimage.
-/

open Filter Set
open scoped ContDiff Topology

namespace HigherFusion

open HigherBord

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {M : Set E} {W : Set E'} {ψ : E' → E} {x : E'}

/-- A map smooth on an open neighbourhood of a point agrees near the point with a smooth map
defined everywhere. -/
theorem exists_contDiff_eventuallyEq (hW : IsOpen W) (hx : x ∈ W) (hψ : ContDiffOn ℝ ∞ ψ W) :
    ∃ Ψ : E' → E, ContDiff ℝ ∞ Ψ ∧ Ψ =ᶠ[𝓝 x] ψ := by
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW x hx
  let χ : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨fun z => χ z • ψ z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : z ∈ W
    · exact χ.contDiff.contDiffAt.smul (hψ.contDiffAt (hW.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      have hs : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h => hz (hRW (Metric.closedBall_subset_ball (by simp only [χ]; linarith) h))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hs] with y hy
      simp [hy]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

/-- A local equation at the image of a point pulls back to one at the point when the derivative
of the map is transverse to the set there; its derivative is the composite. -/
theorem exists_isLocalEquation_preimage {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M (ψ x) F) (hW : IsOpen W) (hx : x ∈ W) (hψ : ContDiffOn ℝ ∞ ψ W)
    (ht : ∀ y : Fin c → ℝ, ∃ e : E', fderiv ℝ F (ψ x) (fderiv ℝ ψ x e) = y) :
    ∃ G : E' → Fin c → ℝ, IsLocalEquation (W ∩ ψ ⁻¹' M) x G ∧
      ∀ e, fderiv ℝ G x e = fderiv ℝ F (ψ x) (fderiv ℝ ψ x e) := by
  obtain ⟨hF, -, U, hU, hxU, hMU⟩ := h
  obtain ⟨Ψ, hΨ, hev⟩ := exists_contDiff_eventuallyEq hW hx hψ
  have hd : ∀ e, fderiv ℝ (F ∘ Ψ) x e = fderiv ℝ F (ψ x) (fderiv ℝ ψ x e) := fun e => by
    rw [fderiv_comp x (hF.differentiable (by simp) _) (hΨ.differentiable (by simp) _),
      hev.fderiv_eq, hev.eq_of_nhds]
    rfl
  obtain ⟨V, hV, hVopen, hxV⟩ := eventually_nhds_iff.1 hev
  refine ⟨F ∘ Ψ, ⟨hF.comp hΨ, fun y => ?_, W ∩ V ∩ Ψ ⁻¹' U,
    (hW.inter hVopen).inter (hU.preimage hΨ.continuous), ⟨⟨hx, hxV⟩, ?_⟩, ?_⟩, hd⟩
  · obtain ⟨e, he⟩ := ht y
    exact ⟨e, (hd e).trans he⟩
  · simpa [hev.eq_of_nhds] using hxU
  · ext z
    have hz := Set.ext_iff.1 hMU (Ψ z)
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Function.comp_apply] at hz ⊢
    constructor
    · rintro ⟨⟨-, hzM⟩, ⟨hzW, hzV⟩, hzU⟩
      exact ⟨(hz.1 ⟨(hV z hzV).symm ▸ hzM, hzU⟩).1, ⟨hzW, hzV⟩, hzU⟩
    · rintro ⟨h0, ⟨hzW, hzV⟩, hzU⟩
      exact ⟨⟨hzW, hV z hzV ▸ (hz.2 ⟨h0, hzU⟩).1⟩, ⟨hzW, hzV⟩, hzU⟩

/-- Submersivity passes to a transverse preimage: if `p` is submersive on `M` at the image of a
point and the derivative of the map makes up, with every subspace that `p` maps onto `T`, the
whole space and lifts the new target into it, then the new projection is submersive on the
preimage at the point. -/
theorem isSubmersiveOnAt_preimage {d d' : ℕ} {G G' : Type*} [AddCommGroup G] [Module ℝ G]
    [AddCommGroup G'] [Module ℝ G'] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {p' : E' →ₗ[ℝ] G'}
    {T' : Submodule ℝ G'} (hd : d' + Module.finrank ℝ E = d + Module.finrank ℝ E')
    (h : IsSubmersiveOnAt d M p T (ψ x)) (hW : IsOpen W) (hx : x ∈ W) (hψ : ContDiffOn ℝ ∞ ψ W)
    (h1 : ∀ K : Submodule ℝ E, (∀ w ∈ T, ∃ e ∈ K, p e = w) →
      ∀ y : E, ∃ e' : E', ∃ k ∈ K, y = fderiv ℝ ψ x e' + k)
    (h2 : ∀ K : Submodule ℝ E, (∀ w ∈ T, ∃ e ∈ K, p e = w) →
      ∀ w' ∈ T', ∃ e' : E', fderiv ℝ ψ x e' ∈ K ∧ p' e' = w')
    (h3 : ∀ e' : E', p (fderiv ℝ ψ x e') ∈ T → p' e' ∈ T') :
    IsSubmersiveOnAt d' (W ∩ ψ ⁻¹' M) p' T' x := by
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  have hK : ∀ w ∈ T, ∃ e ∈ LinearMap.ker (fderiv ℝ F (ψ x) : E →ₗ[ℝ] Fin c → ℝ), p e = w := by
    intro w hw
    obtain ⟨e, he, hpe⟩ := hT w hw
    exact ⟨e, by simpa using he, hpe⟩
  obtain ⟨G₀, hG, hd'⟩ := exists_isLocalEquation_preimage hF hW hx hψ fun y => by
    obtain ⟨e, rfl⟩ := hF.2.1 y
    obtain ⟨e', k, hk, rfl⟩ := h1 _ hK e
    refine ⟨e', ?_⟩
    have hk' : fderiv ℝ F (ψ x) k = 0 := by simpa using hk
    rw [map_add, hk', add_zero]
  refine ⟨⟨hx, hxM⟩, c, G₀, by omega, hG, fun e he => h3 e (hmaps _ ((hd' e).symm.trans he)),
    fun w hw => ?_⟩
  obtain ⟨e', he', hpe'⟩ := h2 _ hK w hw
  exact ⟨e', (hd' e').trans (by simpa using he'), hpe'⟩

end HigherFusion
