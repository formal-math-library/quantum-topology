/-
The neck about a surface in a cylinder, with the bundles of instanton homology.
-/
import Canon.Lemmas.Supplements.InstantonKnot.CollarNeck
import Canon.Lemmas.Manifold.LocalDiffeomorphSymm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ProductEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder

/-!
# The neck about a surface

A surface in a closed three-manifold has a tube in the cylinder.  The slice of the neck about the
tube is the product of the surface with the circle.  If the curves of both manifolds are lines next
to the surface, there is an isomorphism of the bundles over the neck.

## Main results

* `FurtherProofs.InstantonKnot.isPositive_tubeNeck`: the orientation.
* `FurtherProofs.InstantonKnot.exists_isCovered_tubeNeck`: the bundles.
-/

open scoped Manifold ContDiff ComplexConjugate Quaternion
open Set Manifold Function Topology Filter
open Supplements (isOpenEmbedding_collarTube isLocalDiffeomorphAt_collarNeck)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S Y : Type} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace Y] {u : S × ℝ → Y}
  {P : Y → Matrix (Fin 2) (Fin 2) ℂ}

/-- The lines over a thin collar are not orthogonal to those over its middle. -/
theorem exists_forall_sum_ne_zero (hu : Continuous u) (hP : ∀ a b, Continuous fun y => P y a b)
    (hP' : ∀ y, ∃ s, ProjectsOnto (P y) s) : ∃ ε > 0, ∀ s, ∀ r, |r| ≤ ε →
      ∑ a, ∑ b, P (u (s, 0)) a b * P (u (s, r)) b a ≠ 0 := by
  have hc : Continuous fun p : ℝ × S => ∑ a, ∑ b, P (u (p.2, 0)) a b * P (u (p.2, p.1)) b a := by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact ((hP a b).comp (hu.comp (by fun_prop))).mul ((hP b a).comp (hu.comp (by fun_prop)))
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set S),
      ∑ a, ∑ b, P (u (s, 0)) a b * P (u (s, r)) b a ≠ 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hc.continuousAt.eventually_ne ?_
    obtain ⟨v, hv⟩ := hP' (u (s, 0))
    have h2 : ∑ a, ∑ b, P (u (s, 0)) a b * P (u (s, 0)) b a = 1 := by
      rw [← one_mul (1 : ℂ)]
      nth_rw 1 [← hv.sum_eq]
      rw [← hv.sum_eq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hv.apply_eq, hv.apply_eq]
        ring
    exact h2.trans_ne one_ne_zero
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, half_pos hε, fun s r hr => h2 ?_ s trivial⟩
  rw [Real.dist_0_eq_abs]
  linarith

section Neck

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [Nonempty S] {o : Manifold.Orientation (𝓡 2) S} {N K : FloerSlice}
  {u : S × ℝ → N.Space} {q : S × ℝ → K.Space} (hu : IsOpenEmbedding u)
  (hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
  (huo : (o.prod Manifold3.realLine).Preserves N.marked.orientation u)
  (hq : Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) K.marked.orientation q)
  {e : K.Space ≃ₜ S × Circle} (he : ∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * Real.pi * t))))
include hus huo hq he

/-- **The neck about a surface** keeps the orientation. -/
theorem isPositive_tubeNeck : K.frame.cylinder.IsPositive N.frame.cylinder
    (Join.tubeNeck (isOpenEmbedding_collarTube hu) e) := by
  have h1 := isLocalDiffeomorphAt_collarNeck hu hus huo hq he
  exact K.isOriented.cylinder.isPositive N.isOriented.cylinder
    (fun p _ => (h1 p).1.contMDiffAt.contMDiffWithinAt)
      (contMDiffOn_symm_of_isLocalDiffeomorphAt fun p _ => (h1 p).1) fun p _ => (h1 p).2

/-- **The neck about a surface** is covered by an isomorphism of the bundles. -/
theorem exists_isCovered_tubeNeck {P : N.Space → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsLineOf (𝓡 3) N.marked.curve P) {Q : K.Space → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : IsLineOf (𝓡 3) K.marked.curve Q) (hPQ : ∀ s t, Q (q (s, t)) = P (u (s, 0)))
    (h : ∀ s, ∀ r, |r| ≤ Real.exp (2 * Real.pi) →
      ∑ a, ∑ b, P (u (s, 0)) a b * P (u (s, r)) b a ≠ 0) :
    ∃ W : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      K.bundle.cylinder.IsCovered N.bundle.cylinder.toMetricBundle
        (Join.tubeNeck (isOpenEmbedding_collarTube hu) e) W := by
  set c := Join.tubeNeck (isOpenEmbedding_collarTube hu) e with hc
  have h1 := isPositive_tubeNeck hu hus huo hq he
  have h2 (x : ℝ × K.Space) (hx : x ∈ c.source) :
      ∑ a, ∑ b, Q x.2 a b * P (c x).2 b a ≠ 0 := by
    obtain ⟨τ, y⟩ := x
    obtain ⟨⟨s, t⟩, rfl⟩ := hq.surjective y
    rw [hc, Join.source_tubeNeck] at hx
    have h3 : |((Real.exp (2 * Real.pi * τ) : ℝ) * (e (q (s, t))).2 : ℂ).re| ≤
        Real.exp (2 * Real.pi) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_of_le_one_right Real.two_pi_pos.le hx.1.2.le
    have h4 := h s _ h3
    have h5 : (e (q (s, t))).1 = s := by rw [he]
    rw [← hPQ s t] at h4
    nth_rw 2 [← h5] at h4
    exact h4
  refine (K.isOfLine hQ).cylinder.exists_isCovered_of_mul_mul_ne_zero (N.isOfLine hP).cylinder
    h1.contMDiffOn (A := 1) fun x hx h3 => h2 x hx (Finset.sum_eq_zero fun a _ => ?_)
  simpa [Matrix.mul_apply] using congrFun₂ h3 a a

end Neck

end FurtherProofs.InstantonKnot
