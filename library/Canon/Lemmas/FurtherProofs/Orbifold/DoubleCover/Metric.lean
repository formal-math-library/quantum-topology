/-
Metrics of the double cover of the 3-sphere.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Frames

/-!
# Riemannian metrics of branched double covers

An orbifold metric of the 3-sphere with cone angle `π` along a link is a smooth Riemannian metric on
the double cover which is branched along the link.

## Main definitions

* `FurtherProofs.Orbifold.ConeMetric ζ`: the orbifold metrics.
* `FurtherProofs.Orbifold.ConeMetric.metric`: the metric of the double cover.

## Main results

* `SingularInstanton.IsOrbifoldMetric.exists_coneMetric`: the metrics of the auxiliary data of
  singular instanton homology are orbifold metrics.
* `FurtherProofs.Orbifold.ConeMetric.frame_leftInvariant`: the orthonormal frame upstairs is the
  left-invariant frame of the 3-sphere, turned and stretched.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Module SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

/-- A smooth function which is homogeneous of degree two is a quadratic form. -/
theorem exists_bilinear_of_homogeneous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ 2 f) (h : ∀ (r : ℝ) (v : V), f (r • v) = r ^ 2 * f v) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ v w, B v w = (f (v + w) - f v - f w) / 2 := by
  set D : V →L[ℝ] V →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) 0
  have h1 (v : V) : D v v = 2 * f v := by
    have h2 (r : ℝ) : fderiv ℝ f (r • v) v = 2 * r * f v := by
      have h3 := (hf.differentiable (by simp) (r • v)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).smul_const v)
      have h4 : HasDerivAt (fun s : ℝ => s ^ 2 * f v) (2 * r * f v) r := by
        simpa using (hasDerivAt_pow 2 r).mul_const (f v)
      simpa using h3.unique (h4.congr_of_eventuallyEq (.of_forall fun s => h s v))
    have h5 : HasDerivAt (fun r : ℝ => fderiv ℝ f (r • v) v) (D v v) 0 := by
      have h6 : HasFDerivAt (fderiv ℝ f) D ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) 0).hasFDerivAt
      have h7 := h6.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simpa using h7.clm_apply (hasDerivAt_const 0 v)
    refine h5.unique ?_
    simp only [h2]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (f v)
  refine ⟨(4 : ℝ)⁻¹ • (D.toLinearMap₁₂ + D.toLinearMap₁₂.flip), fun v w => ?_⟩
  have h2 := h1 (v + w)
  simp only [map_add, _root_.add_apply, h1] at h2
  simp
  linarith

/-- A Riemannian metric on the 3-sphere whose pull-back to the double cover extends smoothly over
the branch set: the Gram matrices in the left-invariant frame, and the quadratic forms upstairs. -/
structure ConeMetric (ζ : SimpleFunction) where
  /-- The Gram matrices. -/
  gram : Gram
  /-- The quadratic forms on the vectors of `ℍ × ℂ`. -/
  form : (ℍ[ℝ] × ℂ) × (ℍ[ℝ] × ℂ) → ℝ
  contDiff_form : ContDiff ℝ ∞ form
  form_smul (p ξ : ℍ[ℝ] × ℂ) (r : ℝ) : form (p, r • ξ) = r ^ 2 * form (p, ξ)
  isSymm_gram {y : DoubleCover ζ} : y.root ≠ 0 → (gram y.point).IsSymm
  sum_gram {y : DoubleCover ζ} (c : Fin 3 → ℝ) (z : ℂ) : y.root ≠ 0 → y.IsTangent c z →
    ∑ a, ∑ b, gram y.point a b * c a * c b = form (y.pair, (∑ a, c a • (y.point * imUnit a), z))
  form_pos {y : DoubleCover ζ} (c : Fin 3 → ℝ) (z : ℂ) : y.IsTangent c z → c ≠ 0 ∨ z ≠ 0 →
    0 < form (y.pair, (∑ a, c a • (y.point * imUnit a), z))

/-- **An orbifold metric is smooth on the double cover.** -/
theorem _root_.SingularInstanton.IsOrbifoldMetric.exists_coneMetric {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
    (h : IsOrbifoldMetric Γ G) : ∃ (ζ : ℍ[ℝ] → ℂ) (hζ : IsDefiningFunction Γ ζ)
      (g : ConeMetric hζ.simpleFunction), g.gram = G := by
  obtain ⟨ζ, hζ, hG, Q, hQ, hQ2, hQG, hpos⟩ := h
  have h0 {y : DoubleCover hζ.simpleFunction} (hy : y.root ≠ 0) : ζ y.point ≠ 0 := fun h =>
    hy (sq_eq_zero_iff.1 (y.root_sq.trans h))
  refine ⟨ζ, hζ, ⟨G, Q, hQ, hQ2, fun hy => hG _ (DoubleCover.norm_point _) (h0 hy),
    fun {y} c z hy hc => ?_, fun {y} c z hc => hpos _ _ y.norm_point y.root_sq c z hc⟩, rfl⟩
  rw [hQG y.point y.root y.norm_point y.root_sq hy c]
  have h1 : (∑ a, c a • frameDeriv a ζ y.point) / (2 * y.root) = z := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hy), mul_comm]
    exact hc.symm
  rw [h1]
  rfl

namespace ConeMetric

open DoubleCover

variable {ζ : SimpleFunction} (g : ConeMetric ζ) {y : DoubleCover ζ}

/-- The scalar product of tangent vectors of the double cover. -/
def scalar (y : DoubleCover ζ) : TangentSpace (𝓡 3) y →ₗ[ℝ] TangentSpace (𝓡 3) y →ₗ[ℝ] ℝ :=
  (exists_bilinear_of_homogeneous ((g.contDiff_form.comp
    (contDiff_const.prodMk contDiff_id)).of_le (by norm_cast)) fun r v =>
      g.form_smul y.pair v r).choose.compl₁₂ (ambient y).toLinearMap (ambient y).toLinearMap

theorem scalar_apply (X Y : TangentSpace (𝓡 3) y) :
    g.scalar y X Y = (g.form (y.pair, ambient y X + ambient y Y) - g.form (y.pair, ambient y X) -
      g.form (y.pair, ambient y Y)) / 2 :=
  (exists_bilinear_of_homogeneous ((g.contDiff_form.comp
    (contDiff_const.prodMk contDiff_id)).of_le (by norm_cast)) fun r v =>
      g.form_smul y.pair v r).choose_spec (ambient y X) (ambient y Y)

theorem scalar_self (X : TangentSpace (𝓡 3) y) :
    g.scalar y X X = g.form (y.pair, ambient y X) := by
  rw [scalar_apply, ← two_smul ℝ, g.form_smul]
  ring

theorem scalar_comm (X Y : TangentSpace (𝓡 3) y) : g.scalar y X Y = g.scalar y Y X := by
  rw [scalar_apply, scalar_apply, add_comm]
  ring

theorem scalar_self_pos {X : TangentSpace (𝓡 3) y} (h : X ≠ 0) : 0 < g.scalar y X X := by
  obtain ⟨c, z, hc, rfl⟩ := exists_eq_tangent X
  rw [scalar_self, ambient_tangent hc]
  refine g.form_pos c z hc ?_
  by_contra h1
  push Not at h1
  exact h ((tangent_eq_zero_iff hc).2 h1)

/-- **The Riemannian metric of the double cover.** -/
def metric : (frames ζ).Metric :=
  InstantonKnot.PositiveCover.ofScalar (C := frames ζ) g.scalar (fun _ => g.scalar_comm)
    (fun _ _ => g.scalar_self_pos) fun k i j => by
      have h1 (i : Fin 3) : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞
          (fun y => ambient y ((frames ζ).frame k i y)) (chart ζ k) := fun y hy =>
        (contMDiffAt_components (contMDiffAt_framePart hy i)
          (contMDiffAt_rootPart hy i)).contMDiffWithinAt.congr
            (fun u hu => ambient_tangent (isTangent_parts hu i))
            (ambient_tangent (isTangent_parts hy i))
      have h2 {ξ : DoubleCover ζ → ℍ[ℝ] × ℂ}
          (h : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞ ξ (chart ζ k)) :
          ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun y => g.form (y.pair, ξ y)) (chart ζ k) :=
        g.contDiff_form.contMDiff.comp_contMDiffOn (contMDiff_pair.contMDiffOn.prodMk_space h)
      refine ContMDiffOn.congr ?_ fun y _ => g.scalar_apply _ _
      exact (((h2 ((h1 i).add (h1 j))).sub (h2 (h1 i))).sub (h2 (h1 j))).div_const 2

/-- The matrix which makes the left-invariant frame of the 3-sphere orthonormal. -/
def frameMatrix (x : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ := CFC.sqrt (g.gram x)⁻¹

theorem scalars_leftInvariant (hy : y.root ≠ 0) :
    (frames ζ).scalars g.scalar (leftInvariant ζ) y = g.gram y.point := by
  set F := fun a => (frames ζ).frame (leftInvariant ζ) a y
  have h1 (c : Fin 3 → ℝ) : g.scalar y (∑ a, c a • F a) (∑ a, c a • F a) =
      ∑ a, ∑ b, g.gram y.point a b * c a * c b := by
    have h2 := IsTangent.sum c (isTangent_parts (k := true) hy)
    have h3 : ∑ a, c a • framePart y true a = c := funext fun a => by
      simp [framePart, Pi.single_apply]
    rw [h3] at h2
    rw [g.sum_gram c _ hy h2, scalar_self]
    refine congrArg (fun v => g.form (y.pair, v)) ?_
    refine (congrArg (ambient y) (sum_smul_tangent c (isTangent_parts (k := true) hy))).trans ?_
    rw [h3, ambient_tangent h2]
  ext i j
  have h2 := h1 (Pi.single i 1 + Pi.single j 1)
  have h3 := h1 (Pi.single i 1)
  have h4 := h1 (Pi.single j 1)
  have h5 := (g.isSymm_gram hy).apply i j
  have h6 := g.scalar_comm (F i) (F j)
  simp only [Pi.add_apply, Pi.single_apply, add_smul, ite_smul, one_smul, zero_smul, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, map_add, LinearMap.add_apply] at h2 h3 h4
  show g.scalar y (F i) (F j) = _
  linarith

theorem root_metric (hy : y.root ≠ 0) :
    g.metric.root (leftInvariant ζ) y = g.frameMatrix y.point := by
  refine (CFC.sqrt_unique ?_
    (g.metric.posDef_root (k := leftInvariant ζ) hy).posSemidef.nonneg).symm
  rw [g.metric.root_mul_root (k := leftInvariant ζ) hy, ← g.scalars_leftInvariant hy]
  rfl

/-- **The orthonormal frame** is the left-invariant frame of the 3-sphere, turned and stretched. -/
theorem frame_leftInvariant (hy : y.root ≠ 0) (i : Fin 3) :
    ((frames ζ).toFrameCover g.metric).frame (leftInvariant ζ) i y =
      ∑ j, g.frameMatrix y.point i j • (frames ζ).frame (leftInvariant ζ) j y := by
  rw [← g.root_metric hy]
  rfl

end ConeMetric

end FurtherProofs.Orbifold
