/-
A chart of the plane in which the slice of a star-like ball is the unit circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Field
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CircleMotion
import Canon.Lemmas.Surface.PlaneIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel

/-!
# Charts of the slice

The slice of a star-like ball at its level is one regular circle, the image of the unit circle
under a diffeomorphism of the plane which is the end of a path from the identity. Maps of the
plane act on space keeping the heights.

## Main definitions and results

* `HandleCalculus.Gamma4.planeMap`: a map of the plane, acting on space.
* `HandleCalculus.Gamma4.exists_sliceChart`: the chart of the slice.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- A map of the plane, acting on space and keeping the heights. -/
def planeMap (χ : ℂ ≃ₘ[ℝ] ℂ) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv := χ.toEquiv.prodCongr (Equiv.refl ℝ)
  contMDiff_toFun := ((χ.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((χ.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff

/-- A point moved by a map of the plane. -/
@[simp] theorem planeMap_apply (χ : ℂ ≃ₘ[ℝ] ℂ) (p : ℂ × ℝ) :
    planeMap χ p = (χ p.1, p.2) := rfl

/-- A point moved back by a map of the plane. -/
@[simp] theorem planeMap_symm_apply (χ : ℂ ≃ₘ[ℝ] ℂ) (p : ℂ × ℝ) :
    (planeMap χ).symm p = (χ.symm p.1, p.2) := rfl

/-- A path of maps of the plane gives a path of diffeomorphisms of space. -/
theorem isDiffeoPath_planeMap {χ : ℝ → ℂ ≃ₘ[ℝ] ℂ}
    (h : ContDiff ℝ ∞ fun q : ℝ × ℂ => χ q.1 q.2)
    (hi : ContDiff ℝ ∞ fun q : ℝ × ℂ => (χ q.1).symm q.2) :
    IsDiffeoPath fun t => planeMap (χ t) :=
  ⟨(h.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd),
    (hi.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)⟩

variable {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- The image of the circle under a diffeomorphism of the plane is its image under one which
preserves the orientation. -/
theorem exists_positive_circle_image (ψ : ℂ ≃ₘ[ℝ] ℂ) :
    ∃ χ : ℂ ≃ₘ[ℝ] ℂ, (∀ x, 0 < LinearMap.det ((fderiv ℝ χ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) ∧
      χ '' Metric.sphere 0 1 = ψ '' Metric.sphere 0 1 := by
  set D : ℂ → ℝ := fun x => LinearMap.det ((fderiv ℝ ψ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have hD : Continuous D :=
    ContinuousLinearMap.continuous_det.comp (ψ.contDiff.continuous_fderiv (by simp))
  have hne : ∀ x, D x ≠ 0 := fun x h => by
    have h1 : HasFDerivAt (ψ.symm ∘ ψ) ((fderiv ℝ ψ.symm (ψ x)).comp (fderiv ℝ ψ x)) x :=
      (ψ.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp x
        (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply] at h1
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))
      ((hasFDerivAt_id x).unique h1)
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
    rw [show LinearMap.det ((fderiv ℝ ψ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 0 from h, mul_zero] at h2
    exact one_ne_zero h2
  have hsign : ∀ a b, 0 < D a → 0 < D b := fun a b ha => lt_of_not_ge fun hb => by
    obtain ⟨c, -, hc⟩ :=
      isPreconnected_univ.intermediate_value (mem_univ b) (mem_univ a) hD.continuousOn
        ⟨hb, ha.le⟩
    exact hne c hc
  by_cases h : ∃ a, 0 < D a
  · obtain ⟨a, ha⟩ := h
    exact ⟨ψ, fun x => hsign a x ha, rfl⟩
  · push Not at h
    refine ⟨Complex.conjCLE.toDiffeomorph.trans ψ, fun x => ?_, ?_⟩
    · rw [Diffeomorph.coe_trans, fderiv_comp x (ψ.contDiff.differentiable (by simp) _)
        (Complex.conjCLE.toDiffeomorph.contDiff.differentiable (by simp) _),
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        show fderiv ℝ (Complex.conjCLE.toDiffeomorph : ℂ → ℂ) x = Complex.conjCLE from
          Complex.conjCLE.fderiv,
        show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from
          Complex.det_conjAe]
      have := (h (Complex.conjCLE.toDiffeomorph x)).lt_of_ne (hne _)
      linarith
    · rw [Diffeomorph.coe_trans, image_comp]
      congr 1
      refine Subset.antisymm (fun y => ?_) fun y hy => ⟨Complex.conjCLE y, ?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · simpa using hy
      · exact Complex.conj_conj y

/-- A connected set which is the union of disjoint circles is one circle. -/
theorem exists_eq_circle {K : Set ℂ} (hK : IsConnected K) {n : ℕ} {ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ}
    (hdisj : Pairwise (Disjoint on fun i => ψ i '' Metric.sphere 0 1))
    (hU : ⋃ i, ψ i '' Metric.sphere 0 1 = K) : ∃ i, ψ i '' Metric.sphere 0 1 = K := by
  obtain ⟨x, hx⟩ := hK.nonempty
  rw [← hU, mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, Subset.antisymm (hU ▸ subset_iUnion (fun j => ψ j '' Metric.sphere 0 1) i) ?_⟩
  have hcl : ∀ j, IsClosed (ψ j '' Metric.sphere 0 1) := fun j =>
    ((isCompact_sphere 0 1).image (ψ j).continuous).isClosed
  intro y hy
  by_contra hyi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.symm ▸ hy : y ∈ ⋃ j, ψ j '' Metric.sphere 0 1)
  set R := ⋃ k : {k // k ≠ i}, ψ k.1 '' Metric.sphere 0 1
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hK.isPreconnected
    (ψ i '' Metric.sphere 0 1) R (hcl i) (isClosed_iUnion_of_finite fun k => hcl k.1)
    (fun z hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.symm ▸ hz : z ∈ ⋃ j, ψ j '' Metric.sphere 0 1)
      rcases eq_or_ne k i with rfl | hki
      · exact Or.inl hk
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩))
    ⟨x, hU ▸ mem_iUnion.2 ⟨i, hi⟩, hi⟩
    ⟨y, hy, mem_iUnion.2 ⟨⟨j, fun e => hyi (e ▸ hj)⟩, hj⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz2
  exact disjoint_left.1 (hdisj k.2) hk hz1

/-- **Charts of the slice.** The slice of a ball star-like from height `0` is the image of the unit
circle under the end of a path of diffeomorphisms of the plane from the identity. -/
theorem exists_sliceChart (hstar : IsStarAt (φ '' unitBall) 0) :
    ∃ χ : ℝ → ℂ ≃ₘ[ℝ] ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => χ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => (χ q.1).symm q.2) ∧ (∀ x, χ 0 x = x) ∧
      ∀ x, ballFun φ (χ 1 x, 0) = 0 ↔ ‖x‖ = 1 := by
  obtain ⟨hconn, htan⟩ := isStarAt_image_iff.1 hstar
  set h : ℂ → ℝ := fun x => ballFun φ (x, 0)
  have hh : ContDiff ℝ ∞ h := (contDiff_ballFun φ).comp (contDiff_id.prodMk contDiff_const)
  set K : Set ℂ := {x | h x = 0}
  have himg : K = Prod.fst '' (frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {0}) := by
    rw [frontier_image_unitBall]
    ext x
    exact ⟨fun hx => ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩,
      fun ⟨⟨y, z⟩, ⟨hy, hz⟩, he⟩ => by subst he; subst hz; exact hy⟩
  have hK : IsCompact K := by
    refine ((isCompact_unitBall.image φ.continuous).image continuous_fst).of_isClosed_subset
      (isClosed_eq hh.continuous continuous_const) fun x hx => ⟨(x, 0), ?_, rfl⟩
    exact (image_unitBall_eq φ).symm.subset (le_of_eq hx)
  have hreg : ∀ x ∈ K, fderiv ℝ h x ≠ 0 := fun x hx h0 => by
    refine (lt_irrefl (0 : ℝ)) ?_
    have hd : HasFDerivAt h ((fderiv ℝ (ballFun φ) (x, 0)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod 0)) x :=
      ((contDiff_ballFun φ).differentiable (by simp) (x, (0 : ℝ))).hasFDerivAt.comp x
        (f := fun y : ℂ => (y, (0 : ℝ)))
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x))
    simpa using htan (x, 0) hx fun a => by
      simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L a) (hd.fderiv.symm.trans h0)
  obtain ⟨n, ψ, hdisj, hU⟩ := Canon.Alexander.exists_circles isOpen_univ hK (subset_univ _)
    hh.contDiffOn (fun x _ => Iff.rfl) hreg
  obtain ⟨i, hi⟩ := exists_eq_circle (himg ▸ hconn.image _ continuous_fst.continuousOn) hdisj hU
  obtain ⟨g, hgpos, hgc⟩ := exists_positive_circle_image (ψ i)
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.Plane.exists_smooth_isotopy_refl g.toHomeomorph
    g.contDiff g.symm.contDiff hgpos
  obtain ⟨χ, hχ, hχi, hχe⟩ := exists_plane_path (f := fun t => ⇑(F (1 - t)))
    (ContDiff.comp (g := fun p : ℝ × ℂ => F p.1 p.2) (f := fun q : ℝ × ℂ => (1 - q.1, q.2)) hFs
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
    (fun t => (F (1 - t)).bijective) fun t z => ((LinearMap.equivOfDetNeZero
      ((fderiv ℝ (F (1 - t)) z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ((hF (1 - t)).2.2 z).ne').injective)
  refine ⟨χ, hχ, hχi, fun x => by simp [hχe, hF1], fun x => ?_⟩
  rw [show χ 1 x = g x by simp [hχe, hF0]]
  have hi' : Injective ⇑g := g.injective
  calc h (g x) = 0 ↔ g x ∈ g '' Metric.sphere 0 1 := by rw [hgc, hi]; exact Iff.rfl
    _ ↔ ‖x‖ = 1 := hi'.mem_set_image.trans mem_sphere_zero_iff_norm

end HandleCalculus.Gamma4

end
