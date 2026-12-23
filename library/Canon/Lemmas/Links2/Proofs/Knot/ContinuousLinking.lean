import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.LinkingInvariance
import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Skein.Homotopy.Dense

/-!
# The linking number of two continuous loops

The linking number `Port.loopLinking` of two disjoint continuous loops of period one is read off
their running means; the official linking number `Knot.lk` is the integral of Gauss of two smooth
closed curves of period `2π`.

## Main results

* `Published2.Links.ContinuousLinking.loopLinking_eq_lk`: for continuously differentiable loops the
  two agree.
* `Published2.Links.ContinuousLinking.loopLinking_eq_lk_of_deforms`,
  `Published2.Links.ContinuousLinking.exists_deforms`: any two disjoint continuous loops can be
  deformed, staying disjoint, to smooth ones, and their linking number is the official linking
  number of each such pair.
-/

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace Published2.Links.ContinuousLinking

variable {γ δ α β : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- For disjoint loops that are continuously differentiable, the linking number is the official one
of the same curves, run in the time `2π`. -/
theorem loopLinking_eq_lk (h : Port.AreDisjointLoops γ δ) :
    Port.loopLinking γ δ =
      Knot.lk (fun t => γ ((2 * Real.pi)⁻¹ * t)) fun t => δ ((2 * Real.pi)⁻¹ * t) := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hper : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Periodic f 1 →
      Periodic (fun t => f ((2 * Real.pi)⁻¹ * t)) (2 * Real.pi) := fun hf t => by
    simp only [mul_add, inv_mul_cancel₀ hp]
    exact hf _
  have hs : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3),
      (fun t => f ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))) = f := fun f => by
    simp only [inv_mul_cancel_left₀ hp]
  rw [Port.loopLinking_eq_linkingNumber h, Knot.lk, Knot.integral_det_eq_linkingIntegral,
    LowDimensionalTopology.linkingIntegral_eq_mul_gaussLinkingIntegral
      (γ := fun t => γ ((2 * Real.pi)⁻¹ * t)) (δ := fun t => δ ((2 * Real.pi)⁻¹ * t))
      (h.contDiff_left.comp (contDiff_const.mul contDiff_id))
      (h.contDiff_right.comp (contDiff_const.mul contDiff_id))
      (hper h.periodic_left) (hper h.periodic_right) fun _ _ => h.apply_ne _ _,
    mul_div_cancel_left₀ _ (by positivity), hs, hs]
  rfl

/-- The pair of loops `γ`, `δ` can be deformed to the pair `α`, `β` through pairs of disjoint
loops of period one. -/
def Deforms (γ δ α β : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ Γ Δ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), Continuous (uncurry Γ) ∧ Continuous (uncurry Δ) ∧
    (∀ u, Periodic (Γ u) 1) ∧ (∀ u, Periodic (Δ u) 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, Γ u s ≠ Δ u t) ∧ Γ 0 = γ ∧ Δ 0 = δ ∧ Γ 1 = α ∧ Δ 1 = β

/-- If two loops can be deformed to continuously differentiable ones, staying disjoint, then their
linking number is the official linking number of the latter. -/
theorem loopLinking_eq_lk_of_deforms (h : Deforms γ δ α β) (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) :
    Port.loopLinking γ δ =
      Knot.lk (fun t => α ((2 * Real.pi)⁻¹ * t)) fun t => β ((2 * Real.pi)⁻¹ * t) := by
  obtain ⟨Γ, Δ, hΓ, hΔ, pΓ, pΔ, hne, rfl, rfl, rfl, rfl⟩ := h
  rw [Port.loopLinking_eq_of_homotopy hΓ hΔ pΓ pΔ hne]
  exact loopLinking_eq_lk ⟨hα, hβ, pΓ 1, pΔ 1, hne 1 (right_mem_Icc.2 zero_le_one)⟩

/-- Near every continuous loop there is a smooth one. -/
theorem exists_contDiff_near (hγ : Continuous γ) (pγ : Periodic γ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ α ∧ Periodic α 1 ∧
      ∀ t, α t ∈ Metric.ball (γ t) ε := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hper : Periodic (fun t => γ ((2 * Real.pi)⁻¹ * t)) (2 * Real.pi) := fun t => by
    simp only [mul_add, inv_mul_cancel₀ hp]
    exact pγ _
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)),
      ∀ t, ℓ (Circle.exp t) = γ ((2 * Real.pi)⁻¹ * t) :=
    ⟨_, Knot.curveLoop_exp _ (hγ.comp (continuous_const.mul continuous_id)) hper⟩
  obtain ⟨k, κ, hk, hκ, hκN, -⟩ := Skein.Homotopy.exists_knot_mem_of_isOpen (I := 𝓡 3)
    (by simp) ℓ (fun z => BoundarylessManifold.isInteriorPoint) Metric.isOpen_ball
    (Metric.mem_ball_self (x := ℓ) hε) (n := 0) (fun j => j.elim0) fun j => j.elim0
  refine ⟨k, (hk.1 0).contDiff, fun t => ?_, fun t => ?_⟩
  · rw [← hκ, ← hκ, mul_add, mul_one, Circle.periodic_exp]
  · have h := (ContinuousMap.dist_apply_le_dist (Circle.exp (2 * Real.pi * t))).trans_lt hκN
    rwa [hκ, hℓ, inv_mul_cancel_left₀ hp] at h

/-- Any two disjoint continuous loops can be deformed, staying disjoint, to smooth ones. -/
theorem exists_deforms (hγ : Continuous γ) (hδ : Continuous δ) (pγ : Periodic γ 1)
    (pδ : Periodic δ 1) (h : ∀ s t, γ s ≠ δ t) :
    ∃ α β, ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧ Deforms γ δ α β := by
  have hc : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, Continuous f → Periodic f 1 →
      IsCompact (range f) := fun {f} hf pf => by
    rw [← pf.image_Icc one_pos 0]
    exact isCompact_Icc.image hf
  have hdisj : Disjoint (range γ) (range δ) :=
    disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ => h s t (hs.trans ht.symm)
  obtain ⟨ε, hε, hd⟩ := hdisj.exists_thickenings (hc hγ pγ) (hc hδ pδ).isClosed
  obtain ⟨α, hα, pα, nα⟩ := exists_contDiff_near hγ pγ hε
  obtain ⟨β, hβ, pβ, nβ⟩ := exists_contDiff_near hδ pδ hε
  have near : ∀ {f g : ℝ → EuclideanSpace ℝ (Fin 3)}, (∀ t, g t ∈ Metric.ball (f t) ε) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, AffineMap.lineMap (f t) (g t) u ∈ Metric.thickening ε (range f) :=
    fun {f g} hg u hu t => Metric.ball_subset_thickening (mem_range_self t) ε
      ((convex_ball _ _).lineMap_mem (Metric.mem_ball_self hε) (hg t) hu)
  refine ⟨α, β, hα, hβ, fun u t => AffineMap.lineMap (γ t) (α t) u,
    fun u t => AffineMap.lineMap (δ t) (β t) u, ?_, ?_, fun u t => by simp only [pγ t, pα t],
    fun u t => by simp only [pδ t, pβ t], fun u hu s t e => ?_, by simp, by simp, by simp, by simp⟩
  · have := hα.continuous
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · have := hβ.continuous
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · refine disjoint_left.1 hd (near nα u hu s) ?_
    beta_reduce at e
    exact e ▸ near nβ u hu t

end Published2.Links.ContinuousLinking
