/-
The suspension field of a smooth mapping torus.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FamilyVelocity
import Canon.Lemmas.Topology.MappingTorus.Presentation

/-!
# The suspension field of a smooth mapping torus

The velocities of a smooth family of maps that starts at the identity form a smooth field, which is
tangent to the boundary.  On a manifold that is smoothly presented as a mapping torus this gives the
field whose orbits are the lines of the presentation.

## Main results

* `FurtherTheorems.FibredClass.exists_field_of_family`: the field of velocities of a family of maps.
* `FurtherTheorems.FibredClass.exists_field_of_isPresentation`: the suspension field.
-/

open Set Filter Function Topology MappingTorusB
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N]

/-- The velocity of a curve at a boundary point is tangent to the boundary. -/
theorem mfderiv_apply_zero_of_isBoundaryPoint {c : ℝ → N} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) (𝓡∂ n) c t) (hb : (𝓡∂ n).IsBoundaryPoint (c t)) :
    @id (EuclideanSpace ℝ (Fin n)) (mfderiv 𝓘(ℝ) (𝓡∂ n) c t (1 : ℝ)) 0 = 0 := by
  have h1 := hc.hasMFDerivAt.2
  simp only [writtenInExtChartAt, mfld_simps] at h1
  rw [chartAt_self_eq] at h1
  replace h1 := hasFDerivWithinAt_univ.1 h1
  have h2 := ((EuclideanSpace.proj (0 : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp t h1).hasDerivAt
  refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun s => ?_) h2
  exact (Manifold.extChartAt_apply_zero_of_isBoundaryPoint hb).le.trans
    (Manifold.zero_le_extChartAt_apply_zero (c t) (c s))

variable [IsManifold (𝓡∂ n) ∞ N]

/-- The velocities of a smooth family of maps that starts at the identity form a smooth field
tangent to the boundary.  A curve that follows the family at every time is an integral curve. -/
theorem exists_field_of_family {G : ℝ → N → N}
    (hG : ∀ y, ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × N => G p.1 p.2) (0, y))
    (hG0 : ∀ y, G 0 y = y) :
    ∃ X : (x : N) → TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ n) N)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (X x) 0 = 0) ∧
      ∀ (c : ℝ → N) (A : Set ℝ), (∀ t ∈ A, ∀ᶠ s in 𝓝 0, c (t + s) = G s (c t)) →
        IsMIntegralCurveOn c X A := by
  have hGd : ∀ y, MDifferentiableAt 𝓘(ℝ) (𝓡∂ n) (fun s => G s y) 0 := fun y =>
    ((hG y).comp (0 : ℝ) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  refine ⟨fun x => (show EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ) (𝓡∂ n) (fun s => G s x) 0 (1 : ℝ)),
    fun y => FurtherProofs.ContactClass.contMDiffAt_velocity (hG y) (Eventually.of_forall hG0),
    fun x hx => mfderiv_apply_zero_of_isBoundaryPoint (hGd x) (by rwa [hG0]), fun c A hc t ht => ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => r - t) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ n) (fun s => G s (c t)) (t - t)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ) (𝓡∂ n) (fun s => G s (c t)) 0 (1 : ℝ))) := by
    rw [sub_self]
    exact (hGd (c t)).hasMFDerivAt.congr_mfderiv
      (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)
  refine ((HasMFDerivAt.comp (f := fun r : ℝ => r - t) t h2 h1).congr_of_eventuallyEq
    ?_).hasMFDerivWithinAt
  have h3 : Tendsto (fun r : ℝ => r - t) (𝓝 t) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
  filter_upwards [h3.eventually (hc t ht)] with r hr
  rw [comp_apply, ← hr, add_sub_cancel]

/-- **The suspension field.**  A manifold that is smoothly presented as a mapping torus has a smooth
field, tangent to the boundary, along the second factor. -/
theorem exists_field_of_isPresentation {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    {φ : S ≃ₜ S} {q : S × ℝ → N} (hq : IsPresentation φ q)
    (hqd : IsLocalDiffeomorph (J.prod 𝓘(ℝ)) (𝓡∂ n) ∞ q) :
    ∃ X : (x : N) → TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ n) N)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (X x) 0 = 0) ∧
      ∀ z t₀, IsMIntegralCurve (fun t => q (z, t₀ + t)) X := by
  choose σ hσ using hq.surjective
  have hG : ∀ s a, q ((σ (q a)).1, (σ (q a)).2 + s) = q (a.1, a.2 + s) := fun s a => by
    obtain ⟨m, hm⟩ := hq.apply_eq_iff.1 (hσ (q a)).symm
    rw [hm, ← hq.apply_shift m (a.1, a.2 + s), shift_apply, shift_apply, add_right_comm]
  let G : ℝ → N → N := fun s x => q ((σ x).1, (σ x).2 + s)
  have hGs : ∀ x, ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × N => G p.1 p.2) (0, x) := by
    intro x
    obtain ⟨a, rfl⟩ := hq.surjective x
    have h := hqd a
    have h1 := h.localInverse_contMDiffAt.comp ((0 : ℝ), q a)
      (contMDiffAt_snd (I := 𝓘(ℝ)) (J := 𝓡∂ n))
    refine ((hqd.contMDiff _).comp ((0 : ℝ), q a) ((contMDiffAt_fst.comp _ h1).prodMk
      ((contMDiffAt_snd.comp _ h1).add contMDiffAt_fst))).congr_of_eventuallyEq ?_
    filter_upwards [h.localInverse_eventuallyEq_right.prod_inr_nhds (0 : ℝ)] with p hp
    exact (congrArg (G p.1) hp.symm).trans (hG _ _)
  obtain ⟨X, hX, htan, hc⟩ := exists_field_of_family hGs fun x => by
    simp only [G, add_zero, Prod.mk.eta, hσ]
  refine ⟨X, hX, htan, fun z t₀ => isMIntegralCurve_iff_isMIntegralCurveOn.2 (hc _ univ fun t _ =>
    Eventually.of_forall fun s => ?_)⟩
  show _ = q _
  rw [hG, add_assoc]

end FurtherTheorems.FibredClass
