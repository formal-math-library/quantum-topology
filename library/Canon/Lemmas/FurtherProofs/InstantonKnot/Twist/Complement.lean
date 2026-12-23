/-
A curve and a solid torus do not separate a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.BandRemoval
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CurveComplement

/-!
# The complement of a curve and a solid torus

A curve does not separate a connected three-manifold, and a solid torus off the curve does not
separate the complement, since its border is connected.

## Main result

* `FurtherProofs.InstantonKnot.isPreconnected_compl_union_tube`.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M] {θ : M → ℂ} {w : Set M}
  {τ : Circle × ℂ → M} {r : ℝ}

/-- The part of a tube between two radii. -/
private theorem isConnected_ring {r' : ℝ} (hr : 0 < r) (hr' : r < r') :
    IsConnected {p : Circle × ℂ | r < ‖p.2‖ ∧ ‖p.2‖ < r'} := by
  have h1 : {p : Circle × ℂ | r < ‖p.2‖ ∧ ‖p.2‖ < r'} =
      (fun q : ℝ × ℝ × ℝ => (Circle.exp q.1, (q.2.1 : ℂ) * Circle.exp q.2.2)) ''
        (univ ×ˢ Ioo r r' ×ˢ univ) := by
    ext ⟨a, z⟩
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨(Complex.arg a, ‖z‖, Complex.arg z), ⟨trivial, ⟨h2, h3⟩, trivial⟩,
        Prod.ext (Circle.exp_arg a) ?_⟩
      simp [Circle.coe_exp]
    · rintro ⟨q, ⟨-, h2, -⟩, hq⟩
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hq
      have h3 : ‖(q.2.1 : ℂ) * Circle.exp q.2.2‖ = q.2.1 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hr.trans h2.1).le]
      exact ⟨h2.1.trans_eq h3.symm, h3.trans_lt h2.2⟩
  rw [h1]
  exact (isConnected_univ.prod ((isConnected_Ioo hr').prod isConnected_univ)).image _ (by fun_prop)

/-- **A curve and a solid torus** do not separate a connected three-manifold. -/
theorem isPreconnected_compl_union_tube (hw : IsTransverseCurve (𝓡 3) θ w) (hτ : IsTube τ)
    (hr : 0 < r) (hτw : ∀ p, ‖p.2‖ ≤ r → τ p ∉ w) :
    IsPreconnected (w ∪ τ '' {p | ‖p.2‖ ≤ r})ᶜ := by
  obtain ⟨hwc, hws⟩ := isClosed_and_isLocallyStraight hw
  have hτc := hτ.isLocalDiffeomorph.contMDiff.continuous
  have hK (r : ℝ) : IsCompact {p : Circle × ℂ | ‖p.2‖ ≤ r} := by
    have h1 : {p : Circle × ℂ | ‖p.2‖ ≤ r} = univ ×ˢ Metric.closedBall 0 r := by
      ext p
      simp
    exact h1 ▸ isCompact_univ.prod (isCompact_closedBall 0 r)
  -- a larger tube off the curve
  obtain ⟨r', hr', hτw'⟩ : ∃ r', r < r' ∧ ∀ p, ‖p.2‖ < r' → τ p ∉ w := by
    rcases ({p : Circle × ℂ | ‖p.2‖ ≤ r + 1} ∩ τ ⁻¹' w).eq_empty_or_nonempty with h1 | h1
    · exact ⟨r + 1, lt_add_one r, fun p hp hpw => h1.subset ⟨hp.le, hpw⟩⟩
    · obtain ⟨q, hq, hmin⟩ := ((hK (r + 1)).inter_right (hwc.preimage hτc)).exists_isMinOn h1
        (f := fun p => ‖p.2‖) (by fun_prop)
      exact ⟨‖q.2‖, lt_of_not_ge fun h => hτw q h hq.2, fun p hp hpw =>
        hp.not_ge (hmin ⟨hp.le.trans hq.1, hpw⟩)⟩
  have h1 := isConnected_diff_of_isOpen (Q := τ '' {p | ‖p.2‖ < r'})
    (isPreconnected_compl_of_isLocallyStraight hws)
    (hτ.isLocalDiffeomorph.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const))
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact hτw' p hp) ((hK r).image hτc).isClosed
    (by
      rintro _ ⟨-, p, hp, rfl⟩
      exact ⟨p, lt_of_le_of_lt hp hr', rfl⟩)
    (by
      rw [← image_sdiff hτ.injective]
      convert (isConnected_ring hr hr').image τ hτc.continuousOn using 2
      ext p
      simp [and_comm])
  rw [compl_union, ← sdiff_eq]
  exact h1.isPreconnected

end FurtherProofs.InstantonKnot
