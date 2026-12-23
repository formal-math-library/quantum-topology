/-
Variation of a weak gauge transformation in the direction of a section of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Minimiser
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.GaugeVariation

/-!
# Variation of gauge transformations

Let `u` carry `A₀` to `A + b`, and let `η` have the covariant derivative `ζ`.  The product of `u`
and the Cayley transform of `s η` carries `A₀` to `A + c`, where the norm of `c` at a point is that
of `b - 2 s ζ` up to terms of higher order.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallelMap_cayley`: the Cayley transform of
  sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakTransform.variedForm`: the product is a weak
  gauge transformation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The Cayley transform is smooth. -/
theorem contDiff_top_cayley (s : ℝ) : ContDiff ℝ ∞ (cayley s) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  have h1 : ContDiffAt ℝ ∞ Inv.inv (1 + s • v.im) := by
    simpa [Ring.inverse_eq_inv'] using
      contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ (one_add_ne_zero s v))
  have h2 : ContDiffAt ℝ ∞ (fun w : ℍ[ℝ] => 1 + s • w.im) v := by
    simp only [← starProjection_orthogonal_one]
    exact contDiffAt_const.add ((s • (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection).contDiff.contDiffAt)
  exact ((h1.comp v h2).const_smul (2 : ℝ)).sub contDiffAt_const

/-- The derivative of the Cayley transform at a bracket. -/
theorem fderiv_cayley_lie (s : ℝ) (a p : ℍ[ℝ]) :
    fderiv ℝ (cayley s) p ⁅a, p⁆ = ⁅a, cayley s p⁆ := by
  have h1 : ⁅a, p⁆ = ⁅a, p.im⁆ := by
    conv_lhs => rw [← Quaternion.re_add_im p]
    rw [Ring.lie_def, Ring.lie_def, mul_add, add_mul, Quaternion.coe_commutes]
    abel
  have h2 : (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection ⁅a, p.im⁆ = ⁅a, p.im⁆ :=
    Submodule.starProjection_eq_self_iff.2 (mem_orthogonal_one.2 (by
      rw [Ring.lie_def, Quaternion.re_sub, re_mul_comm, sub_self]))
  have h3 := cayley_lie (s := s) a (Quaternion.re_im p)
  have h4 : cayleyInv s p.im = cayleyInv s p := by rw [cayleyInv, cayleyInv, Quaternion.im_idem]
  have h5 : cayley s p.im = cayley s p := by rw [cayley, cayley, h4]
  rw [h4, h5] at h3
  rw [(hasFDerivAt_cayley s p).fderiv, h1]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, h2]
  rw [neg_smul, h3, Ring.lie_def, neg_sub]

/-- The form to which the product of a unit with a Cayley transform leads, at a point. -/
theorem unit_mul_cayley_identity (s : ℝ) {v z : ℍ[ℝ]} (hz : z.re = 0) (a a₀ b u : ℍ[ℝ]) :
    (u * (a + b) - a₀ * u) * cayley s v + u * fderiv ℝ (cayley s) v (z - ⁅a, v⁆) =
      u * cayley s v * (a + star (cayley s v) *
        (b - (2 * s) • (cayleyInv s v * z * star (cayleyInv s v))) * cayley s v) -
          a₀ * (u * cayley s v) := by
  have h4 : (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection z = z :=
    Submodule.starProjection_eq_self_iff.2 (mem_orthogonal_one.2 hz)
  have h6 : cayley s v * star (cayley s v) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_cayley, mul_one,
      Quaternion.coe_one]
  have h7 : star (cayleyInv s v) * cayley s v = cayleyInv s v := by
    rw [← cayleyInv_mul_star_cayley, mul_assoc, Quaternion.star_mul_self,
      ← Quaternion.self_mul_star, h6, mul_one]
  rw [map_sub, fderiv_cayley_lie, (hasFDerivAt_cayley s v).fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, h4]
  set R := cayley s v
  set y := cayleyInv s v
  have h9 : R * (star R * (b - (2 * s) • (y * z * star y)) * R) =
      b * R - (2 * s) • (y * z * y) := by
    rw [← mul_assoc, ← mul_assoc, h6, one_mul, sub_mul, smul_mul_assoc, mul_assoc _ (star y), h7]
  rw [mul_assoc u R, mul_add R, h9, Ring.lie_def, neg_smul]
  noncomm_ring

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The Cayley transform of sections** is parallel. -/
theorem isParallelMap_cayley {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) (s : ℝ) :
    IsParallelMap F.toMetricBundle F.toMetricBundle (cayley s) where
  differentiable := (contDiff_top_cayley s).differentiable (by simp)
  map_turn k x p := by
    have h1 : (F.turn k x p).im = F.turn k x p.im := by
      rw [← Quaternion.sub_re_self, ← Quaternion.sub_re_self, re_turn, map_sub,
        ← mul_one (p.re : ℍ[ℝ]), Quaternion.coe_mul_eq_smul, map_smul, turn_one]
    simp only [cayley, cayleyInv, h1, map_sub, map_smul, turn_inv, map_add, turn_one]
  fderiv_form k i x p := by rw [form_apply, form_apply, fderiv_cayley_lie]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A₀ A b ζ : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {u η : M → ℍ[ℝ]}

/-- **The product with the Cayley transform** is a weak gauge transformation. -/
theorem IsWeakTransform.variedForm (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K))
    (hu : F.IsWeakTransform A₀ A b u) (hη : F.IsCovariantJet A η ζ) (s : ℝ)
    (hs : eLpNorm (variedForm s η ζ b) 2 T.volume < ⊤) :
    F.IsWeakTransform A₀ A (variedForm s η ζ b) fun x => u x * cayley s (η x) where
  memLp := ⟨aestronglyMeasurable_variedForm hη.memLp.1 hu.memLp.1 hη.memLp_deriv.1 s, hs⟩
  re_eq_zero x i := by
    have h1 : ∀ v w : ℍ[ℝ], w.re = 0 → (v * w * star v).re = 0 := fun v w hw => by
      rw [re_mul_comm, ← mul_assoc, Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul,
        Quaternion.re_smul, hw, smul_zero]
    have h2 := h1 (star (cayley s (η x)))
      (b x i - (2 * s) • (cayleyInv s (η x) * ζ x i * star (cayleyInv s (η x)))) (by
        rw [Quaternion.re_sub, Quaternion.re_smul, h1 _ _ (hη.re_deriv_eq_zero x i),
          hu.re_eq_zero x, smul_zero, sub_zero])
    rwa [star_star] at h2
  isWeakGauge := by
    refine ⟨fun x => by rw [norm_mul, hu.isWeakGauge.norm_eq_one, norm_cayley, one_mul], ?_⟩
    have h1 := (hη.isLocalJet hA).comp (F.isParallelMap_cayley s) (contDiff_top_cayley s)
      (C := ⟨2 * |s|, by positivity⟩) fun v => norm_fderiv_cayley_le s v
    refine (hu.isWeakGauge.isLocalJet.pairing F.isParallelPairing_mul h1 (C := 1)
      (fun x => (hu.isWeakGauge.norm_eq_one x).le) fun x => (norm_cayley s _).le).congr
        (ae_eq_refl _) (ae_of_all _ fun x => ?_)
    ext i : 1
    exact unit_mul_cayley_identity s (hη.re_deriv_eq_zero x i) _ _ _ _

end QuaternionBundle

end FurtherProofs.InstantonKnot
