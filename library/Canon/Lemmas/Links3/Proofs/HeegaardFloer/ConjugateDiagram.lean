import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.Links3.RiemannSurface.Conjugate

/-!
# The conjugate of a Heegaard diagram

The proofs construct one conjugate of a Heegaard diagram with analytic data, and they compare two
families of circles on a surface with two families on another one. In both ways one gets the
official conjugates of the diagram.

## Main results

* `isConjugateDiagram_iff_conjugateDiagram`: the conjugates of a diagram are the diagrams that agree
  with the one constructed in the proofs.
* `isConjugateDiagram_iff_isConjugateCurves`: a diagram is conjugate to another one exactly when its
  families of circles are.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace Published3.Links.ConjugateDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (D D' : AnalyticDiagram o)
  (h : D.Surface ≃ₜ D'.Surface)

open Conjugation in
/-- **The conjugate diagram.** A diagram is a conjugate of `D` exactly when it has the genus, the
handlebodies, the circles and the basepoint of the diagram `conjugateDiagram D` of the proofs, for
a holomorphic identification `k` of the two surfaces over the manifold. -/
theorem isConjugateDiagram_iff_conjugateDiagram (k : (conjugateDiagram D).Surface ≃ₜ D'.Surface)
    (hk : k = (conjugateHomeomorph D).symm.trans h) :
    IsConjugateDiagram D D' h ↔
      D'.genus = (conjugateDiagram D).genus ∧ D'.lowerBody = (conjugateDiagram D).lowerBody ∧
        D'.upperBody = (conjugateDiagram D).upperBody ∧
        D'.inclusion ∘ k = (conjugateDiagram D).inclusion ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧
        (range fun i => range (D'.inclusion ∘ D'.lower i)) =
          (range fun i => range ((conjugateDiagram D).inclusion ∘ (conjugateDiagram D).lower i)) ∧
        (range fun i => range (D'.inclusion ∘ D'.upper i)) =
          (range fun i => range ((conjugateDiagram D).inclusion ∘ (conjugateDiagram D).upper i)) ∧
        k (conjugateDiagram D).basepoint = D'.basepoint := by
  subst hk
  have hk : IsAntiholomorphic h ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((conjugateHomeomorph D).symm.trans h) := by
    have h₁ := isAntiBiholomorphic_conjugateHomeomorph D
    exact ⟨fun hh => mdifferentiable_comp (S := (conjugateDiagram D).Surface)
      (S' := D.Surface) hh h₁.symm.apply, fun hh => isAntiholomorphic_comp (S := D.Surface)
      (S' := (conjugateDiagram D).Surface) hh h₁.apply⟩
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => hk

/-- **Conjugate families of circles.** A diagram `D'` on the same surface is a conjugate of `D`
exactly when it has the same basepoint, the two handlebodies change places, and the families of its
circles are conjugate to those of `D` in the sense of the proofs. -/
theorem isConjugateDiagram_iff_isConjugateCurves :
    IsConjugateDiagram D D' h ↔ D'.lowerBody = D.upperBody ∧ D'.upperBody = D.lowerBody ∧
      D'.inclusion ∘ h = D.inclusion ∧ h D.basepoint = D'.basepoint ∧
      ∃ e : D.genus + 1 - 1 = D'.genus + 1 - 1,
        Conjugation.IsConjugateCurves h (range ∘ D.lower) (range ∘ D.upper)
          (range ∘ D'.lower ∘ Fin.cast e) (range ∘ D'.upper ∘ Fin.cast e) := by
  constructor
  · intro hh
    obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
    obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
    obtain ⟨hl, hu, hl', hu'⟩ := IsConjugateDiagram.isClosed_and_disjoint D
    have e : D.genus + 1 - 1 = D'.genus + 1 - 1 := by rw [hh.1]
    exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2, e,
      ⟨hh.isAntiBiholomorphic, ⟨(finCongr e).trans τ, fun k => hh.range_eq_image (hτ _)⟩,
        ⟨(finCongr e).trans σ, fun k => hh.range_eq_image (hσ _)⟩, hl, hu, hl', hu'⟩⟩
  · rintro ⟨h1, h2, h3, h4, e, H⟩
    obtain ⟨σ, hσ⟩ := H.lower
    obtain ⟨τ, hτ⟩ := H.upper
    have key {d d' : ℕ} (e : d = d') (σ : Equiv.Perm (Fin d)) (c : Fin d → Circle → D.Surface)
        (c' : Fin d' → Circle → D'.Surface)
        (hc : ∀ k, range (c' (Fin.cast e k)) = h '' range (c (σ k))) :
        (range fun i => range (D'.inclusion ∘ c' i)) =
          range fun i => range (D.inclusion ∘ c i) := by
      subst e
      have hc' (k) : range (D'.inclusion ∘ c' k) = range (D.inclusion ∘ c (σ k)) := by
        rw [range_comp, ← h3, range_comp (D'.inclusion ∘ h), image_comp]
        exact congrArg _ (hc k)
      simp only [hc']
      exact σ.surjective.range_comp fun k => range (D.inclusion ∘ c k)
    exact ⟨by omega, h1, h2, h3, H.anti.apply, key e σ D.upper D'.lower hσ,
      key e τ D.lower D'.upper hτ, h4⟩

end Published3.Links.ConjugateDiagram
