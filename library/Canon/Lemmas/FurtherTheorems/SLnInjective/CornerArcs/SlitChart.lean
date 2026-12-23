/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.StripPush
import Canon.Lemmas.QuantumTrace.BadArc.CornerChartExists
import Canon.Lemmas.Skein.SLnTriangle.ArcPush

/-!
# The half-plane without a boundary ray

The half-plane is diffeomorphic to the half-plane without one of the two boundary rays at a boundary
point.  An arc which misses the ray is the image of an arc of the half-plane.

## Main definitions

* `FurtherTheorems.SLnInjective.slit ε a`: the map to the half-plane without a ray at `(0, a)`.

## Main results

* `FurtherTheorems.SLnInjective.exists_isArcs_slit`: the arcs that miss the ray.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein SLnTriangle RiseArcs WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- An orientation-preserving map of surfaces that sends the boundary to the boundary is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_preserves {B S : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace 2) B] [IsManifold (𝓡∂ 2) ∞ B] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o₀ : Manifold.Orientation (𝓡∂ 2) B} {o : Manifold.Orientation (𝓡∂ 2) S} {p : B → S}
    (hp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ p) (ho : o₀.Preserves o p)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary B, p x ∈ (𝓡∂ 2).boundary S) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ p := fun x => by
  obtain ⟨A, hA, -⟩ := ho x
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hp ?_ (.of_forall hb)
  rw [show ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) p x) = ⇑A from funext fun v => (hA v).symm]
  exact A.bijective

/-- A map of the plane that moves every point along its line `x₀ = const`. -/
def slitPlane (ε a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[y 0, a + ε * (Real.exp (ε * y 1) - y 0 ^ 2 * Real.exp (-(ε * y 1)))]

/-- The half-plane goes to the half-plane without one of the boundary rays at the point `(0, a)`,
the lower one if `ε` is positive and the upper one if it is negative. -/
def slit (ε a : ℝ) (y : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨slitPlane ε a y.1, y.2⟩

variable {ε a : ℝ}

theorem slit_val_zero (y : EuclideanHalfSpace 2) : (slit ε a y).1 0 = y.1 0 := rfl

theorem slit_val_one (y : EuclideanHalfSpace 2) : (slit ε a y).1 1 =
    a + ε * (Real.exp (ε * y.1 1) - y.1 0 ^ 2 * Real.exp (-(ε * y.1 1))) := rfl

theorem contMDiff_slit : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (slit ε a) := by
  refine contMDiff_halfPlane_of_val ?_
  have h : ContDiff ℝ ∞ (slitPlane ε a) := by
    rw [contDiff_euclidean, Fin.forall_fin_two]
    exact ⟨by simp [slitPlane]; fun_prop, by simp [slitPlane]; fun_prop⟩
  exact h.contMDiff.comp (ModelWithCorners.contMDiff (𝓡∂ 2))

/-- On every line the map is increasing. -/
theorem strictMono_slit (hε : ε ≠ 0) (x : ℝ) :
    StrictMono fun t => a + ε * (Real.exp (ε * t) - x ^ 2 * Real.exp (-(ε * t))) := by
  refine strictMono_of_deriv_pos fun t => ?_
  have h1 : HasDerivAt (fun t => ε * t) ε t := by simpa using (hasDerivAt_id t).const_mul ε
  have h2 : HasDerivAt (fun t => a + ε * (Real.exp (ε * t) - x ^ 2 * Real.exp (-(ε * t))))
      (ε * (Real.exp (ε * t) * ε - x ^ 2 * (Real.exp (-(ε * t)) * -ε))) t :=
    ((h1.exp.sub (h1.neg.exp.const_mul _)).const_mul ε).const_add a
  rw [h2.deriv]
  have h3 : 0 < ε ^ 2 * (Real.exp (ε * t) + x ^ 2 * Real.exp (-(ε * t))) := by positivity
  linarith

theorem injective_slit (hε : ε ≠ 0) : Injective (slit ε a) := fun y z h => by
  have h0 : y.1 0 = z.1 0 := congrArg (fun x => x.1 0) h
  have h1 := congrArg (fun x => x.1 1) h
  simp only [slit_val_one, h0] at h1
  exact PuncturedHalfPlane.ext_val h0 ((strictMono_slit hε _).injective h1)

theorem preserves_slit (hε : ε ≠ 0) :
    halfPlaneOrientation.Preserves halfPlaneOrientation (slit ε a) := by
  intro x
  have hp : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x.1 := fun i =>
    ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => slitPlane ε a y 1) _ x.1 :=
    ((((hp 1).const_mul ε).exp.sub (((hp 0).pow 2).mul ((hp 1).const_mul ε).neg.exp)).const_mul
      ε).const_add a
  refine (preservesAt_halfPlane_of_hasFDerivAt (Q := slitPlane ε a) (fun y => rfl) x
    (show HasFDerivAt (fun y => slitPlane ε a y 0) _ x.1 from hp 0) h1 ?_).2
  have h2 : 0 < ε ^ 2 * (Real.exp (ε * x.1 1) + x.1 0 ^ 2 * Real.exp (-(ε * x.1 1))) := by
    positivity
  simp
  linarith

/-- The map is regular. -/
theorem isLocalDiffeomorph_slit (hε : ε ≠ 0) : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (slit ε a) :=
  isLocalDiffeomorph_of_preserves contMDiff_slit (preserves_slit hε) fun y hy =>
    (mem_boundary_halfPlane _).2 ((mem_boundary_halfPlane y).1 hy)

/-- The points that are reached. -/
theorem exists_slit_eq (hε : ε ≠ 0) {x : EuclideanHalfSpace 2}
    (hx : x.1 0 = 0 → 0 < ε * (x.1 1 - a)) : ∃ y, slit ε a y = x := by
  set u := (x.1 1 - a) / ε
  set r := √(u ^ 2 + 4 * x.1 0 ^ 2)
  have hr : r ^ 2 = u ^ 2 + 4 * x.1 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hE : 0 < u + r := by
    by_cases h0 : x.1 0 = 0
    · have hu : 0 < u := by
        have := hx h0
        rw [show u = ε * (x.1 1 - a) / ε ^ 2 by simp only [u]; field_simp]
        positivity
      linarith
    · have h1 : 0 < x.1 0 ^ 2 := by positivity
      have h2 : |u| < r := abs_lt_of_sq_lt_sq (by linarith) hr0
      linarith [neg_abs_le u]
  have hexp : Real.exp (ε * (Real.log ((u + r) / 2) / ε)) = (u + r) / 2 := by
    rw [mul_div_cancel₀ _ hε, Real.exp_log (by linarith)]
  refine ⟨⟨!₂[x.1 0, Real.log ((u + r) / 2) / ε], x.2⟩, PuncturedHalfPlane.ext_val rfl ?_⟩
  rw [slit_val_one]
  show a + ε * (Real.exp (ε * (Real.log ((u + r) / 2) / ε)) - x.1 0 ^ 2 *
    Real.exp (-(ε * (Real.log ((u + r) / 2) / ε)))) = x.1 1
  rw [Real.exp_neg, hexp]
  have h3 : (u + r) / 2 - x.1 0 ^ 2 * ((u + r) / 2)⁻¹ = u := by
    field_simp
    nlinarith
  rw [h3, mul_div_cancel₀ _ hε]
  ring

/-- An arc of points that are reached is the image of an arc. -/
theorem exists_isArcs_slit (hε : ε ≠ 0) {c : ℝ → EuclideanHalfSpace 2}
    (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 0 = 0 → 0 < ε * ((c t).1 1 - a)) :
    ∃ b : ℝ → EuclideanHalfSpace 2, IsArcs (𝓡∂ 2) (fun _ : Fin 1 => b) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, slit ε a (b t) = c t := by
  have hs := isLocalDiffeomorph_slit (a := a) hε
  have ho := hs.isLocalHomeomorph.isOpenEmbedding_of_injective (injective_slit hε)
  choose! b hb using fun t ht => exists_slit_eq hε (h t ht)
  refine ⟨b, isArcs_of_comp hs (fun z => ?_) ?_ hc hb, hb⟩
  · rw [mem_boundary_halfPlane, mem_boundary_halfPlane, slit_val_zero]
  · exact ho.isInducing.continuousOn_iff.2 ((hc.contMDiffOn 0).continuousOn.congr hb)

end FurtherTheorems.SLnInjective
