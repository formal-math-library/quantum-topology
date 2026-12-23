/-
The meridian holonomy at a cone axis.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisCoordinates
import Canon.Lemmas.Hyperbolic.InfiniteCone.Folding

/-!
# The meridian holonomy at a cone axis

In a cone manifold a meridian about a singular point of cone angle `2πa` is developed to a turn
through `2πa` about the vertical axis of hyperbolic space.  Its holonomy is the diagonal matrix with
the entries `exp (± π i a)`.

## Main result

* `Hyperbolic.ConeModel.HasConeChart.exists_meridian`.
-/

open Set Metric Filter Topology Real
open Hyperbolic.InfiniteCone (toHalfSpace)

noncomputable section

namespace Hyperbolic.ConeModel

variable {N : Type*} [TopologicalSpace N] {L : Set N} {m : MetricSpace ↥Lᶜ} {a : ℝ}

/-- **The meridian at a cone axis.** On the space `N` without a closed set `K` let a metric be
given that agrees with `m` near each point, also near the points of `L`.  About a point of `L` of
cone angle `2πa` there is a chart of `N` in which `L` is the axis, and in the logarithm of its
complex coordinate a developing map, which the meridian turns through `2πa` about the vertical
axis. -/
theorem HasConeChart.exists_meridian {K : Set N} (hK : IsClosed K) {Y : Type*}
    [MetricSpace Y] (e : ↥Kᶜ ≃ₜ Y) (hm : ∀ z : Y, ∃ r > 0, ∀ (x x' : ↥Lᶜ) (u u' : ↥Kᶜ),
      (u : N) = x → (u' : N) = x' → e u ∈ ball z r → e u' ∈ ball z r →
        m.dist x x' = dist (e u) (e u'))
    (y : ↥Kᶜ) (hy : (y : N) ∈ L) (ha : 0 < a)
    (hc : HasConeChart Y (e '' {u | (u : N) ∈ L}) (2 * π * a) (e y)) :
    ∃ (φ : OpenPartialHomeomorph N (ℂ × ℝ)) (dev : ℂ × ℝ → UpperHalfSpace)
      (g : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (y : N) ∈ φ.source ∧ φ.target = univ ∧ (∀ x ∈ φ.source, x ∈ L ↔ (φ x).1 = 0) ∧
      (∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, ∀ x x' : ↥Lᶜ,
        φ.symm (Complex.exp q.1, q.2) = x → φ.symm (Complex.exp q'.1, q'.2) = x' →
          dist (dev q) (dev q') = m.dist x x') ∧
      g 1 0 = 0 ∧ g 0 0 = Complex.exp (π * a * Complex.I) ∧
      (∀ w s, dev (w + 2 * π * Complex.I, s) = moebius g (dev (w, s))) ∧
      ∃ ζ : ℂ × ℝ → ℂ, Continuous ζ ∧ (∀ p, (dev p).z = Complex.exp (ζ p)) ∧
        ∀ w s, ζ (w + 2 * π * Complex.I, s) = ζ (w, s) + 2 * π * a * Complex.I := by
  have hα : 0 < 2 * π * a := by positivity
  obtain ⟨C, hCa⟩ := Branched.exists_axisChart hα (mem_image_of_mem e hy) hc
  obtain ⟨φ, v, hyφ, hφt, hφS, hvc, hv, hvs, hφv⟩ := C.exists_coordinates C.radius_pos le_rfl
  have : Nonempty ↥Kᶜ := ⟨y⟩
  set i := hK.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  have hi : ∀ u : ↥Kᶜ, i.symm (u : N) = u := fun u => i.left_inv (mem_univ u)
  set ψ := i.symm.trans (e.toOpenPartialHomeomorph.trans φ)
  have hs : ∀ u : ↥Kᶜ, (u : N) ∈ ψ.source ↔ e u ∈ φ.source := fun u => by
    have h1 : (u : N) ∈ i.symm.source := i.map_source (mem_univ u)
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨fun h => ?_, fun h => ⟨h1, trivial, ?_⟩⟩
    · have := h.2.2
      rwa [mem_preimage, hi] at this
    · rw [mem_preimage, hi]
      exact h
  have htanh : ∀ p, 0 < tanh (v p).rad := fun p => by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 (hv p).2) (cosh_pos _)
  refine ⟨ψ, fun p => toHalfSpace (v p), axisRotation (2 * π * a), (hs y).2 hyφ, ?_, fun x hx => ?_,
    fun p => ?_, rfl, ?_, fun w s => ?_, fun p => ((v p).height + log (tanh (v p).rad) : ℝ) +
      ((v p).ang : ℂ) * Complex.I, ?_, fun p => ?_, fun w s => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target]
    exact eq_univ_of_forall fun p => ⟨⟨hφt ▸ mem_univ p, trivial⟩, trivial⟩
  · obtain ⟨u, rfl⟩ : ∃ u : ↥Kᶜ, (u : N) = x := by
      obtain ⟨u, -, hu⟩ := hx.1
      exact ⟨u, hu⟩
    show _ ↔ (φ (e (i.symm (u : N)))).1 = 0
    rw [hi, ← hφS _ ((hs u).1 hx)]
    exact ⟨fun h => mem_image_of_mem e h, fun ⟨v, hv, hvu⟩ => e.injective hvu ▸ hv⟩
  · obtain ⟨ρ, hρ, hmρ⟩ := hm (C.fold (v p))
    obtain ⟨η, hη, -, hd⟩ := C.exists_ball_dist_fold (hv p)
    refine ⟨(fun q => C.fold (v q)) ⁻¹' ball (C.fold (v p)) ρ ∩ v ⁻¹' ball (v p) (min η (v p).rad),
      inter_mem ((C.continuousOn_fold.comp_continuous hvc hv).continuousAt.preimage_mem_nhds
        (ball_mem_nhds _ hρ)) (hvc.continuousAt.preimage_mem_nhds
          (ball_mem_nhds _ (lt_min hη (hv p).2))), fun q hq q' hq' x x' hx hx' => ?_⟩
    have hx : (e.symm (φ.symm (Complex.exp q.1, q.2)) : N) = x := hx
    have hx' : (e.symm (φ.symm (Complex.exp q'.1, q'.2)) : N) = x' := hx'
    rw [hφv] at hx hx'
    rw [hmρ x x' _ _ hx hx' (by rw [e.apply_symm_apply]; exact hq.1)
      (by rw [e.apply_symm_apply]; exact hq'.1), e.apply_symm_apply, e.apply_symm_apply,
      hd _ (ball_subset_ball (min_le_left _ _) hq.2) _ (ball_subset_ball (min_le_left _ _) hq'.2)]
    exact InfiniteCone.dist_toHalfSpace_of_mem_ball (min_le_right _ _) hq.2 hq'.2
  · show Complex.exp (((2 * π * a / 2 : ℝ) : ℂ) * Complex.I) = _
    push_cast
    ring_nf
  · simp only [hvs, InfiniteCone.toHalfSpace_shift, hCa]
  · have hang : Continuous fun p => (v p).ang := continuous_iff_continuousAt.2 fun p =>
      (InfiniteCone.continuousAt_ang (hv p).2.ne').comp hvc.continuousAt
    have hlog : Continuous fun p => log (tanh (v p).rad) := by
      refine Continuous.log ?_ fun p => (htanh p).ne'
      simp only [tanh_eq_sinh_div_cosh]
      have hr := InfiniteCone.continuous_rad.comp hvc
      exact (continuous_sinh.comp hr).div (continuous_cosh.comp hr) fun p => (cosh_pos _).ne'
    exact (Complex.continuous_ofReal.comp ((InfiniteCone.continuous_height.comp hvc).add hlog)).add
      ((Complex.continuous_ofReal.comp hang).mul continuous_const)
  · rw [Complex.exp_add, ← Complex.ofReal_exp, exp_add, exp_log (htanh p)]
    rfl
  · simp only [hvs, InfiniteCone.height_shift, InfiniteCone.rad_shift,
      InfiniteCone.ang_shift (hv _).2.ne', hCa]
    push_cast
    ring

end Hyperbolic.ConeModel
