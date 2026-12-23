/-
The push-off cables of a framed knot: existence, and isotopy along an isotopy of framed knots.
-/
import Canon.Lemmas.Diagram.Parallel
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Analysis.NormalBand

/-!
# Push-off cables of a framed knot

For a framed knot and a small step `ε`, the push-offs along the field at the levels
`ε, 2ε, …, kε` are disjoint knots: they form a link with `k` components.  An isotopy of framed
knots carries the push-off cables along.

Both statements follow from the tubular band of a framed knot (`NormalBand.exists_pos_band`,
and `NormalBand.exists_pos_band_family` for an isotopy): if the band has width `ε₁`, every step
`ε ≤ ε₁ / (k + 1)` keeps the `k` levels inside the band.

## Main results

* `Knot.FramedLink.exists_pos_isPushoffCable`: push-off cables exist for small steps.
* `Knot.FramedLink.IsotopicB.exists_pos_isotopic_of_isPushoffCable`: the push-off cables of
  isotopic framed knots, for one small step, are isotopic links.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The levels `ε, 2ε, …, kε` of a step `0 < ε ≤ ε₁ / (k + 1)` have absolute value at most
`ε₁`. -/
theorem abs_step_mul_le {ε ε₁ : ℝ} {k : ℕ} (hε : 0 < ε) (hle : ε ≤ ε₁ / (k + 1)) (j : Fin k) :
    |ε * ((j : ℝ) + 1)| ≤ ε₁ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hj : ((j : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast j.isLt.le
    linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  rw [abs_of_nonneg (mul_nonneg hε.le hj0)]
  calc ε * ((j : ℝ) + 1) ≤ ε₁ / (k + 1) * ((k : ℝ) + 1) :=
        mul_le_mul hle hj hj0 (hε.le.trans hle)
    _ = ε₁ := div_mul_cancel₀ _ hk.ne'

/-- Different components of a push-off cable with a nonzero step lie at different levels. -/
theorem eq_of_step_mul_eq {ε : ℝ} (hε : ε ≠ 0) {k : ℕ} {i j : Fin k}
    (h : ε * ((i : ℝ) + 1) = ε * ((j : ℝ) + 1)) : i = j := by
  have h1 : ((i : ℝ) + 1) = (j : ℝ) + 1 := mul_left_cancel₀ hε h
  have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast h2)

/-- The velocity of the push-off of a smooth curve `c` at the level `a` along a smooth field
`v`. -/
theorem deriv_add_const_smul_field {c v : ℝ → F} (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (a t : ℝ) : deriv (fun t => c t + a • v t) t = deriv c t + a • deriv v t := by
  have hc' : DifferentiableAt ℝ c t := (hc.differentiable (by simp)).differentiableAt
  have hv' : DifferentiableAt ℝ v t := (hv.differentiable (by simp)).differentiableAt
  exact (hc'.hasDerivAt.add (hv'.hasDerivAt.const_smul a)).deriv

/-- For every small step `ε > 0` the `k` push-offs of a framed knot at the levels
`ε, 2ε, …, kε` form a link. -/
theorem exists_pos_isPushoffCable (K : FramedLink F 1) (k : ℕ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C : Link 𝓘(ℝ, F) F k, K.IsPushoffCable ε C := by
  have hc : ∀ i, ContDiff ℝ 1 (K.toFun i) := fun i =>
    (K.toLink.contDiff i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 (K.framing i) := fun i =>
    (K.contDiff_framing i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₁, hε₁, hinj, hind⟩ := NormalBand.exists_pos_band (c := K.toFun) (v := K.framing)
    Real.two_pi_pos hc hv (fun i => K.toLink.periodic i) (fun i => K.periodic_framing i)
    (fun i j s t h => K.toLink.injective h)
    (fun i t => (LinearIndependent.pair_iff' (K.toLink.deriv_ne_zero i t)).2
      fun a h => K.not_tangent i t a h.symm)
  refine ⟨ε₁ / (k + 1), by positivity, fun ε hε hle => ?_⟩
  have hlev : ∀ j : Fin k, |ε * ((j : ℝ) + 1)| ≤ ε₁ := abs_step_mul_le hε hle
  refine ⟨Link.ofContDiff (fun j t => K.toFun 0 t + (ε * ((j : ℝ) + 1)) • K.framing 0 t)
    (fun j => (K.toLink.contDiff 0).add ((K.contDiff_framing 0).const_smul _)) ?_ ?_ ?_,
    fun j t => rfl⟩
  · intro j t
    show K.toFun 0 (t + 2 * Real.pi) + _ • K.framing 0 (t + 2 * Real.pi) = _
    rw [K.toLink.periodic 0 t, K.periodic_framing 0 t]
  · intro j t
    rw [deriv_add_const_smul_field (K.toLink.contDiff 0) (K.contDiff_framing 0)]
    simpa using (hind 0 t _ (hlev j)).ne_zero 0
  · intro i j s t h
    obtain ⟨-, hl, hk⟩ := hinj 0 0 s t _ _ (hlev i) (hlev j) h
    exact ⟨eq_of_step_mul_eq hε.ne' hl, hk⟩

/-- **Push-off cables of isotopic framed knots are isotopic.**  If two framed knots are isotopic
as framed knots, then for every small step `ε > 0` their push-off cables with `k` components and
step `ε` are isotopic links. -/
theorem IsotopicB.exists_pos_isotopic_of_isPushoffCable {K K' : FramedLink F 1}
    (h : K.IsotopicB K') (k : ℕ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ C C' : Link 𝓘(ℝ, F) F k,
      K.IsPushoffCable ε C → K'.IsPushoffCable ε C' → C.IsotopicB C' := by
  obtain ⟨G, hG1, hG2, rfl, rfl⟩ := h
  have hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).toFun i p.2 := fun i =>
    (hG1 i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => (G p.1).framing i p.2 := fun i =>
    (hG2 i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₁, hε₁, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u i => (G u).toFun i) (v := fun u i => (G u).framing i) Real.two_pi_pos hc hv
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing i)
    (fun u _ i j s t h => (G u).toLink.injective h)
    (fun u _ i t => (LinearIndependent.pair_iff' ((G u).toLink.deriv_ne_zero i t)).2
      fun a h => (G u).not_tangent i t a h.symm)
  refine ⟨ε₁ / (k + 1), by positivity, fun ε hε hle C C' hC hC' => ?_⟩
  have hlev : ∀ j : Fin k, |ε * ((j : ℝ) + 1)| ≤ ε₁ := abs_step_mul_le hε hle
  refine Link.isotopic_of_curveFamily C C'
    (fun u j t => (G u).toFun 0 t + (ε * ((j : ℝ) + 1)) • (G u).framing 0 t)
    (fun j => (hG1 0).add ((hG2 0).const_smul _)) ?_ ?_ ?_ (fun j t => (hC j t).symm)
    (fun j t => (hC' j t).symm)
  · intro u _ j t
    show (G u).toFun 0 (t + 2 * Real.pi) + _ • (G u).framing 0 (t + 2 * Real.pi) = _
    rw [(G u).toLink.periodic 0 t, (G u).periodic_framing 0 t]
  · intro u hu j t
    rw [deriv_add_const_smul_field ((G u).toLink.contDiff 0) ((G u).contDiff_framing 0)]
    simpa using ((hband u hu).2 0 t _ (hlev j)).ne_zero 0
  · intro u hu i j s t h
    obtain ⟨-, hl, hk⟩ := (hband u hu).1 0 0 s t _ _ (hlev i) (hlev j) h
    exact ⟨eq_of_step_mul_eq hε.ne' hl, hk⟩

end FramedLink

end Knot
