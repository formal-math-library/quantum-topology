import Canon.Lemmas.Checks.Heegaard.Transverse
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Knot.PlaneCurves

/-!
# Heegaard diagrams drawn on a Riemann surface

Circles of a Riemann surface which meet transversally stay in general position on a Heegaard surface
that has this complex structure.
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- **General position.** A pointed Heegaard diagram with a complex structure on its surface, whose
circles are smooth and meet transversally on the Riemann surface, is in general position. -/
theorem isComplexHeegaardDiagram_of_crosses {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ}
    {H₁ H₂ : Set M} {ι : S → M} (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    {a b : Fin (g + k - 1) → Circle → S} {w : Fin k → M}
    (hp : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) (hab : CurveFamily.Crosses a b) :
    IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w ι := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  have hv : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => c (Circle.exp θ)) ∧ ∀ s, velocity c s ≠ 0 :=
    fun hc => SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp (ι := id)
      .id contMDiff_id (fun x => by simpa using Function.injective_id) (fun _ => rfl) hc
  have hemb : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ c) := fun hc =>
    SmoothEmbedding.isSmoothEmbedding_comp_circle h.contMDiff h.injective_mfderiv (fun _ => rfl)
      (h.isEmbedding.injective.comp hc.isEmbedding.injective) (hv hc).1 (hv hc).2
  refine ⟨hp, h, fun i => hemb (ha i), fun j => hemb (hb j), fun i j s t hst => ?_⟩
  refine (Checks.Heegaard.exists_isHeegaardCrossing_iff h (hemb (ha i)) (hemb (hb j))
    (hp.lower_subset i) (hp.upper_subset j) hst).2 ?_
  have e := h.isEmbedding.injective hst
  have hd : ∀ {c : Circle → S} {s : Circle},
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → HasDerivAt
        (fun θ : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι (c s)) (ι (c (s * Circle.exp θ))))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (c s) (velocity c s)) 0 := fun hc =>
    Checks.Heegaard.hasDerivAt_comp_of_velocity_ne_zero
      ((h.contMDiff _).mdifferentiableAt (by simp)) hc.isEmbedding.continuous.continuousAt
        ((hv hc).2 _)
  have h1 := hd (s := s) (ha i)
  have h2 := hd (s := t) (hb j)
  rw [← e] at h2
  simp only [Function.comp_apply]
  rw [h1.deriv, h2.deriv]
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (a i s)
  have hL : Function.Injective L := h.injective_mfderiv _
  refine LinearIndependent.pair_iff.1 (Knot.PlaneCurve.linearIndependent_pair_of_det_ne_zero
    (by simpa [sub_eq_add_neg] using hab i j s t e)) x y (hL ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hxy

end Published3.Links
