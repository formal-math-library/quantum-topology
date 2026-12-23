/-
Paths of pairs on a three-manifold as fields on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice

/-!
# Fields on a cylinder as paths

A field on the cylinder over a datum of monopole Floer theory is gauge equivalent to one in temporal
gauge, that is, to a path of pairs on the slices.  It solves the equations if the path follows the
gradient, and two paths are gauge equivalent if one gauge transformation of the slice carries one to
the other.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.equation_pathEquiv`: the equations of a path.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isGaugeEquivalent_pathEquiv`: temporal gauge.
* `FurtherProofs.MonopoleKnot.SliceDatum.isGaugeEquivalent_pathEquiv_iff`: gauge equivalence in
  temporal gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A path on the unit circle is constant over an interval where its angle does not move. -/
theorem eq_of_im_inv_mul_deriv_eq_zero {f : ℝ → ℂ} {s : Set ℝ} (hf : DifferentiableOn ℝ f s)
    (h1 : ∀ t, ‖f t‖ = 1) (hs : IsOpen s) (hs' : IsPreconnected s)
    (h : ∀ t ∈ s, ((f t)⁻¹ * deriv f t).im = 0) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    f a = f b := by
  refine hs.is_const_of_deriv_eq_zero hs' hf (fun t ht => ?_) ha hb
  have h2 := (hf.differentiableAt (hs.mem_nhds ht)).hasDerivAt.norm_sq.deriv
  simp only [h1, deriv_const, Complex.inner, ← Complex.inv_eq_conj (h1 _)] at h2
  have h3 : ((f t)⁻¹ * deriv f t).re = 0 := by
    rw [mul_comm]
    simpa using h2.symm
  exact (mul_eq_zero.1 (Complex.ext h3 (h t ht))).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.1 ((h1 _).trans_ne one_ne_zero)))

namespace SliceDatum

variable (D : SliceDatum)

/-- **The equations of a path.** -/
theorem equation_pathEquiv {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (C : Λ → (ℝ × D.Slice → PairSpace) → Φ) (l : Λ) {c : ℝ → D.Slice → ℝ}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun p : ℝ × D.Slice =>
        (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)) :
    ((D.family Λ).problem C).equation (l, D.pathEquiv (c, z)) = D.pathEquiv (0, fun t =>
      timeDeriv 1 z t + gradient D.isLocalFrameOn D.field D.perturbation (z t) +
        orbitDirection D.isLocalFrameOn D.field (z t) (c t)) := by
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, z)) :=
    (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2 hz
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  funext p
  have h1 : D.spinc.theory.equation 1 (D.pathEquiv (c, z)) p =
      D.spinc.equation (D.pathEquiv (c, z)) p :=
    D.spinc.theory_equation_eq hs (.of_forall fun _ => rfl)
  have h2 := congrFun (equation_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hz) p
  refine (congrArg₂ (· + ·) (h1.trans h2) (congrFun (D.family_term l _) p)).trans ?_
  rw [Equiv.symm_apply_apply]
  refine (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _ _ _ _ _).symm.trans
    (congrArg₂ (fun c z => toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero c z p)
      (add_zero 0) (funext fun t => ?_))
  have h3 : (fun y i => deriv (fun t => (z t).1 y i) t, fun y => deriv (fun t => (z t).2 y) t) =
      timeDeriv 1 z t :=
    Prod.ext (funext fun y => funext fun i =>
      (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hzs t y).1 i).deriv)
        (funext fun y => (hasDerivAt_timeDeriv hzs t y).2.deriv)
  rw [Pi.add_apply, h3]
  exact (add_right_comm _ _ _).trans (congrArg (· + _) ((add_assoc _ _ _).trans
    (congrArg (_ + ·) (gradient_eq_add D.isLocalFrameOn D.field D.perturbation (z t)).symm)))

/-- Gauge transformations of a path. -/
theorem gauge_pathEquiv {g : ℝ × D.Slice → ℂ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g)
    (c : ℝ → D.Slice → ℝ) (z : ℝ → MonopoleFloer.Field D.Slice) :
    gauge D.metric.cylinder g (D.pathEquiv (c, z)) = D.pathEquiv
      (fun t y => c t y - ((g (t, y))⁻¹ * deriv (fun t => g (t, y)) t).im,
        fun t => gaugeField D.isLocalFrameOn D.field (fun y => g (t, y)) (z t)) :=
  gauge_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hg

/-- **Temporal gauge.** -/
theorem exists_isGaugeEquivalent_pathEquiv {v : ℝ × D.Slice → PairSpace}
    (hv : D.spinc.pairs.IsSmooth v) : ∃ z, IsSmoothFamily z ∧
      IsGaugeEquivalent D.metric.cylinder v (D.pathEquiv (0, z)) := by
  obtain ⟨⟨c, z⟩, rfl⟩ := D.pathEquiv.surjective v
  have hz := (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).1 hv
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => c p.1 p.2 :=
    contDiff_fst.comp_contMDiff hz
  -- the time component is the derivative of a function
  let ξ (p : ℝ × D.Slice) : ℝ := p.1 * ∫ s in (0 : ℝ)..1, c (p.1 * s) p.2
  have hξs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ ξ :=
    contMDiff_fst.mul (contMDiff_integral_scaled hc)
  have hξ' (t : ℝ) (y : D.Slice) : HasDerivAt (fun t => ξ (t, y)) (c t y) t := by
    have h1 : Continuous fun s => c s y :=
      hc.continuous.comp (continuous_id.prodMk continuous_const)
    refine (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t)
      (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
    simpa [ξ] using intervalIntegral.smul_integral_comp_mul_left (f := fun s => c s y) (a := 0)
      (b := 1) (c := t)
  let g (p : ℝ × D.Slice) : ℂ := Complex.exp (ξ p * Complex.I)
  have hgs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp : ContDiff ℝ ∞ fun t : ℝ =>
      Complex.exp (t * Complex.I)).comp_contMDiff hξs
  have hg1 (p : ℝ × D.Slice) : ‖g p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨_, isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hzs
    (G := fun t y => g (t, y)) hgs fun t y => hg1 _, g, hgs, hg1, ?_⟩
  refine (D.gauge_pathEquiv hgs c z).trans
    (congrArg D.pathEquiv (Prod.ext (funext fun t => funext fun y => ?_) rfl))
  have h2 : HasDerivAt (fun t => g (t, y)) (g (t, y) * (c t y * Complex.I)) t :=
    ((hξ' t y).ofReal_comp.mul_const _).cexp
  have h3 : g (t, y) ≠ 0 := norm_ne_zero_iff.1 ((hg1 _).trans_ne one_ne_zero)
  show c t y - ((g (t, y))⁻¹ * deriv (fun t => g (t, y)) t).im = 0
  rw [h2.deriv, inv_mul_cancel_left₀ h3]
  simp

/-- **Gauge equivalence of paths in temporal gauge.** -/
theorem isGaugeEquivalent_pathEquiv_iff {z z' : ℝ → MonopoleFloer.Field D.Slice} :
    IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, z)) (D.pathEquiv (0, z')) ↔
      ∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (z t) = z' t := by
  constructor
  · rintro ⟨g, hg, hg1, h⟩
    have h1 := Prod.ext_iff.1 (D.pathEquiv.injective ((D.gauge_pathEquiv hg 0 z).symm.trans h))
    have hgy (y : D.Slice) : Differentiable ℝ fun t => g (t, y) :=
      (hg.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
    -- the gauge transformation does not depend on the time
    have h2 (t : ℝ) (y : D.Slice) : g (t, y) = g (0, y) :=
      eq_of_im_inv_mul_deriv_eq_zero (hgy y).differentiableOn (fun _ => hg1 _) isOpen_univ
        isPreconnected_univ (fun t _ => neg_eq_zero.1 ((zero_sub _).symm.trans
          (congrFun (congrFun h1.1 t) y))) (mem_univ t) (mem_univ 0)
    refine ⟨fun y => g (0, y), ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun y => hg1 _⟩,
      fun t => ?_⟩
    have h3 := congrFun h1.2 t
    simpa only [h2 t] using h3
  · rintro ⟨g, hg, h⟩
    refine ⟨fun p => g p.2, hg.1.comp contMDiff_snd, fun p => hg.2 _, ?_⟩
    refine (D.gauge_pathEquiv (hg.1.comp contMDiff_snd) 0 z).trans
      (congrArg D.pathEquiv (Prod.ext (funext fun t => funext fun y => ?_) (funext h)))
    simp

end SliceDatum

end FurtherProofs.MonopoleKnot
