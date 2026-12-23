/-
Functions which vanish on the slice of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PieceCover
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceCoordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SectionFrame

/-!
# The place of a slice

The frame of the slices may be another than the one which is standard on the upper sheet.

## Main definition

* `FurtherProofs.PropertyP.IsSlicePlace`: functions which vanish exactly on the slice.

## Main result

* `FurtherProofs.PropertyP.IsSlicePlace.exists_frameDifferential_eq`: their derivative.
-/

open scoped ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {hf' : IsLocalFrameOn J E' ∞ f' univ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {d d' : Fin 3 → G} {up low : ℝ × ℂ → N} {O : Set M}
  {p : M → ℂ}

/-- The derivative of a function at the points of the upper sheet, in the direction with the
components `t` and `v` in the frame of the sheet. -/
theorem IsProductPart.hasDerivAt_up (h : IsProductPart G f' e univ τ R j)
    (hN : IsFramedNeck J f q d d' up low) {g : G} {z : ℂ} (hz : z ∈ widePlane) {ξ : ℍ[ℝ]} {t : ℝ}
    {v : Fin 3 → ℝ} (hu : R (g • up (0, z)) *ᵥ (Quaternion.linearIsometryEquivTuple ξ).ofLp =
      Matrix.vecCons t (v ᵥ* frameMatrix hf' f (g • up (0, z))))
    {F : M → V} (hF : MDifferentiableAt I 𝓘(ℝ, V) F (j (0, g • up (0, z)))) :
    HasDerivAt (fun r : ℝ => F (j (r * t, g • up (r * v 0, z + r • ⟨v 1, v 2⟩))))
      (frameDifferential e F (j (0, g • up (0, z))) ξ) 0 := by
  have h1 : ∀ r : ℝ, ((0 : ℝ), z) + r • ∑ i : Fin 3, v i • sheetBasis i =
      (r * v 0, z + r • ⟨v 1, v 2⟩) := fun r => by
    refine Prod.ext (by simp [Fin.sum_univ_three, sheetBasis]) (Complex.ext ?_ ?_) <;>
      simp [Fin.sum_univ_three, sheetBasis]
  have h2 := (hN.hasVelocityAt_smul_up g (x := (0, z)) hz v).inFrame hf'
  simp only [zero_smul, add_zero] at h2
  simp only [h1] at h2
  have h3 := h.hasDerivAt_frameDifferential (mem_univ (0 : ℝ)) (by simp) hu h2 hF
  simpa only [zero_add, Matrix.cons_val_zero] using h3

/-- The function `p` is zero in the set `O` exactly on the slice of the neck at the time zero.  Near
the upper sheet it is a function of the two times. -/
structure IsSlicePlace (G : Type*) [Group G] [MulAction G N] (up low : ℝ × ℂ → N) (j : ℝ × N → M)
    (O : Set M) (p : M → ℂ) : Prop where
  zeros_eq : {x | x ∈ O ∧ p x = 0} = (fun y => j (0, y)) '' neckSlice G up low
  exists_eq : ∃ (Q : ℝ × ℝ → ℂ) (L : ℝ × ℝ →L[ℝ] ℂ), HasFDerivAt Q L 0 ∧ Function.Injective L ∧
    ∀ (g : G), ∀ z ∈ widePlane, ∀ᶠ v : ℝ × ℝ × ℂ in 𝓝 0,
      p (j (v.1, g • up (v.2.1, z + v.2.2))) = Q (v.1, v.2.1)

/-- The derivative of the place. -/
theorem IsSlicePlace.exists_frameDifferential_eq (hp : IsSlicePlace G up low j O p)
    (h : IsProductPart G f' e univ τ R j) (hN : IsFramedNeck J f q d d' up low)
    (hpd : MDifferentiable I 𝓘(ℝ, ℂ) p) : ∃ L : ℝ × ℝ →L[ℝ] ℂ, Function.Injective L ∧
      ∀ (g : G), ∀ z ∈ widePlane, ∀ ξ t v,
        R (g • up (0, z)) *ᵥ (Quaternion.linearIsometryEquivTuple ξ).ofLp =
          Matrix.vecCons t (v ᵥ* frameMatrix hf' f (g • up (0, z))) →
        frameDifferential e p (j (0, g • up (0, z))) ξ = L (t, v 0) := by
  obtain ⟨Q, L, hQ, hL, h1⟩ := hp.exists_eq
  refine ⟨L, hL, fun g z hz ξ t v hu => ?_⟩
  refine (h.hasDerivAt_up hN hz hu (hpd (j (0, g • up (0, z))))).unique ?_
  have h3 : HasDerivAt (fun r : ℝ => (r * t, r * v 0)) (t, v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).prodMk
      ((hasDerivAt_id (0 : ℝ)).mul_const (v 0))
  refine (hQ.comp_hasDerivAt_of_eq (0 : ℝ) h3
    (by rw [zero_mul, zero_mul]; rfl)).congr_of_eventuallyEq ?_
  have h4 : Tendsto (fun r : ℝ => (r * t, r * v 0, r • (⟨v 1, v 2⟩ : ℂ))) (𝓝 0) (𝓝 0) := by
    refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact h4.eventually (h1 g z hz)

end FurtherProofs.PropertyP
