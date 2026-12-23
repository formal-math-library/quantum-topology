/-
Metrics with cone angle `π` along a surface in `ℝ × S³`, on the double covers given by square roots.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots
import Canon.Lemmas.FurtherProofs.SingularCobordism.Embedding

/-!
# Metrics on double covers of `ℝ × S³`

A metric on `ℝ × S³` with cone angle `π` along a surface is given by quadratic forms on the double
covers which are branched along local equations of the surface.  On a manifold over `ℝ × S³` on
which such an equation has a square root it is a field of inner products.

## Main definitions

* `FurtherProofs.Orbifold.IsCoverMetric`: metrics on the double covers.
* `FurtherProofs.Orbifold.rootPoint`: the map to the double cover which is given by a square root.

## Main results

* `FurtherProofs.Orbifold.IsCoverMetric.apply_pos`: the forms are positive.
* `FurtherProofs.Orbifold.IsCoverMetric.apply_eq`: they are the metric off the surface.
-/

open scoped ContDiff Quaternion
open Manifold SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] fact_finrank_four

/-- The quadratic forms `Q` are the metric with the Gram matrices `G` on the double cover of `U`
which is branched along the zeros of `ζ`. -/
structure IsCoverMetric (G : Gram4) (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ)
    (Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Q
  apply_smul (p ξ : ℝ × ℍ[ℝ] × ℂ) (r : ℝ) : Q (p, r • ξ) = r ^ 2 * Q (p, ξ)
  sum_eq {t : ℝ} {x : ℍ[ℝ]} {w : ℂ} (c : Fin 4 → ℝ) : (t, x, w) ∈ doubleCover U ζ → w ≠ 0 →
    ∑ μ, ∑ ν, G t x μ ν * c μ * c ν =
      Q ((t, x, w), liftVector x c (surfaceDeriv ζ (t, x) c / (2 * w)))
  pos {t : ℝ} {x : ℍ[ℝ]} {w : ℂ} {c : Fin 4 → ℝ} {z : ℂ} : (t, x, w) ∈ doubleCover U ζ →
    2 * w * z = surfaceDeriv ζ (t, x) c → c ≠ 0 ∨ z ≠ 0 → 0 < Q ((t, x, w), liftVector x c z)

/-- **Smooth functions which are homogeneous of degree two** in a vector are quadratic forms. -/
theorem exists_bilinear {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {Q : A × A → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hs : ∀ (p ξ : A) (r : ℝ), Q (p, r • ξ) = r ^ 2 * Q (p, ξ)) :
    ∃ B : A → A →L[ℝ] A →L[ℝ] ℝ, ContDiff ℝ ∞ B ∧ (∀ p ξ η, B p ξ η = B p η ξ) ∧
      ∀ p ξ, B p ξ ξ = Q (p, ξ) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ Q) := hQ.fderiv_right le_rfl
  have h2 : ContDiff ℝ ∞ fun p : A => fderiv ℝ (fderiv ℝ Q) (p, 0) :=
    (h1.fderiv_right le_rfl).comp (contDiff_id.prodMk contDiff_const)
  let L : (A × A →L[ℝ] ℝ) →L[ℝ] A →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ A (A × A) ℝ).flip (.inr ℝ A A)
  have h3 (p ξ : A) (r : ℝ) : HasDerivAt (fun r : ℝ => (p, r • ξ)) (0, ξ) r := by
    have h4 := (hasDerivAt_id r).smul_const ξ
    rw [one_smul] at h4
    exact HasDerivAt.prodMk (hasDerivAt_const r p) h4
  refine ⟨fun p => (1 / 2 : ℝ) • (L ∘L fderiv ℝ (fderiv ℝ Q) (p, 0) ∘L .inr ℝ A A),
    (contDiff_const.clm_comp (h2.clm_comp contDiff_const)).const_smul _, fun p ξ η => ?_,
    fun p ξ => ?_⟩
  · have h4 := (hQ.contDiffAt (x := (p, (0 : A)))).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    simp [L, h4.eq (0, ξ) (0, η)]
  · have h4 (r : ℝ) : fderiv ℝ Q (p, r • ξ) (0, ξ) = 2 * r * Q (p, ξ) := by
      have h5 := (hQ.differentiable (by simp) (p, r • ξ)).hasFDerivAt.comp_hasDerivAt r (h3 p ξ r)
      have h6 : HasDerivAt (fun r : ℝ => r ^ 2 * Q (p, ξ)) (2 * r * Q (p, ξ)) r := by
        simpa using (hasDerivAt_pow 2 r).mul_const (Q (p, ξ))
      exact h5.unique (h6.congr_of_eventuallyEq (.of_forall fun r => hs p ξ r))
    have h5 := (h1.differentiable (by simp) (p, (0 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt 0
      (h3 p ξ 0)
    have h6 := (h5.clm_apply (hasDerivAt_const 0 ((0 : A), ξ))).unique
      (((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.mul_const (Q (p, ξ))).congr_of_eventuallyEq
        (.of_forall h4))
    simp at h6
    simp [L, h6]

/-- The square of the length of a tangent vector. -/
def frameLength (G : Gram4) (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q) : ℝ :=
  ∑ μ, ∑ ν, G q.1 (toQuaternion q.2) μ ν * cylinderComponents q u μ * cylinderComponents q u ν

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {p : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {w : N → ℂ} {y : N}

variable (p w) in
/-- The map to the double cover which is given by a square root. -/
def rootPoint (z : N) : ℝ × ℍ[ℝ] × ℂ := ((p z).1, toQuaternion (p z).2, w z)

theorem contMDiffAt_rootPoint (hp : ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ p y)
    (hw : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w y) :
    ContMDiffAt I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) ∞ (rootPoint p w) y :=
  have h := contMDiff_cylinderPoint.contMDiffAt.comp y hp
  (contDiff_fst.comp_contMDiffAt h).prodMk_space ((contDiff_snd.comp_contMDiffAt h).prodMk_space hw)

/-- The derivative of the map to the double cover. -/
theorem mfderiv_rootPoint (hp : ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ p y)
    (hw : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w y) (u : TangentSpace I y) :
    mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) (rootPoint p w) y u = liftVector (toQuaternion (p y).2)
      (cylinderComponents (p y) (mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y u))
        (mfderiv I 𝓘(ℝ, ℂ) w y u) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ × ℍ[ℝ]) (cylinderPoint ∘ p) y _ :=
    (contMDiff_cylinderPoint.mdifferentiable (by simp) (p y)).hasMFDerivAt.comp y
      (hp.mdifferentiableAt (by simp)).hasMFDerivAt
  let A : ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ × ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).prodMap (.fst ℝ ℍ[ℝ] ℂ)
  let C : ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ).comp (.snd ℝ ℝ (ℍ[ℝ] × ℂ))
  have h2 := (contMDiffAt_rootPoint hp hw).mdifferentiableAt (by simp)
  have h3 := hasMFDerivAt_unique (A.hasMFDerivAt.comp y h2.hasMFDerivAt) h1
  have h4 := hasMFDerivAt_unique (C.hasMFDerivAt.comp y h2.hasMFDerivAt)
    (hw.mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ × ℍ[ℝ] => L u) h3).trans
    (mfderiv_cylinderPoint (mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y u))
  exact Prod.ext (congrArg Prod.fst h5 :) (Prod.ext (congrArg Prod.snd h5 :)
    (congrArg (fun L : TangentSpace I y →L[ℝ] ℂ => L u) h4 :))

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {G : Gram4}
  {Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ} (h : IsCoverMetric G U ζ Q)
  (hζ : IsSurfaceFunctionOn S U ζ) (hy : cylinderPoint (p y) ∈ U)
  (hw : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ) w y) {u : TangentSpace I y}
include h hζ hy hw

omit h in
private theorem mem_and_eq {c : ℂ} (hc : mfderiv I 𝓘(ℝ, ℂ) w y u = c) :
    rootPoint p w y ∈ doubleCover U ζ ∧ 2 * w y * c = surfaceDeriv ζ (cylinderPoint (p y))
      (cylinderComponents (p y) (mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y u)) ∧
        mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) (rootPoint p w) y u = liftVector (toQuaternion (p y).2)
          (cylinderComponents (p y) (mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y u)) c :=
  ⟨⟨norm_toQuaternion_coe _, hy, hw.eventually_sq.self_of_nhds⟩,
    hw.two_mul_eq ((contMDiffAt_onCylinder hζ hy).mdifferentiableAt (by simp)) hc
      (mfderiv_onCylinder hζ hy (mfderiv_cylinderPoint _)), hc ▸ mfderiv_rootPoint
        hw.eventually_contMDiffAt_proj.self_of_nhds hw.eventually_contMDiffAt.self_of_nhds u⟩

/-- **The forms are positive**, also over the surface. -/
theorem IsCoverMetric.apply_pos (hu : u ≠ 0) :
    0 < Q (rootPoint p w y, mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) (rootPoint p w) y u) := by
  obtain ⟨h1, h2, h3⟩ := mem_and_eq hζ hy hw (u := u) rfl
  rw [h3]
  exact h.pos h1 h2 (not_and_or.1 fun h4 =>
    hu (hw.eq_zero u (eq_zero_of_cylinderComponents h4.1) h4.2))

/-- **The forms are the metric** off the surface. -/
theorem IsCoverMetric.apply_eq (h0 : w y ≠ 0) :
    Q (rootPoint p w y, mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) (rootPoint p w) y u) =
      frameLength G (p y) (mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y u) := by
  obtain ⟨h1, h2, h3⟩ := mem_and_eq hζ hy hw (u := u) rfl
  rw [h3, eq_div_of_mul_eq (mul_ne_zero two_ne_zero h0) ((mul_comm _ _).trans h2)]
  exact (h.sum_eq _ h1 h0).symm

end FurtherProofs.Orbifold
