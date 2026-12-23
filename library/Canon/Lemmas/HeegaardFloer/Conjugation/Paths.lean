/-
Intertwined paths of almost complex structures under composition and reversal of time.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.HeegaardFloer.Conjugation.Vertices

/-!
# Composites of intertwined paths

A biholomorphism of surfaces gives a diffeomorphism of symmetric products, and so does an
antiholomorphic one.  Paths intertwined by two such identifications are intertwined by their
composite, and intertwined paths stay so when both are reversed in time and negated.

## Main results

* `FloerAnalysis.Carries.comp`: what two maps of surfaces carry, their composite carries.
* `FloerAnalysis.exists_diffeomorph_carries_of_mdifferentiable`: symmetric products of a
  biholomorphism.
* `FloerAnalysis.IntertwinesPaths.comp`, `FloerAnalysis.IntertwinesPaths.reverse`: composites and
  reversals.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- What two maps of surfaces carry one after the other, their composite carries. -/
theorem Carries.comp {S S' S'' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace S''] {n n' n'' : ℕ} {h : S → S'} {k : S' → S''}
    {x : SymmetricProductSpace S n} {y : SymmetricProductSpace S' n'}
    {z : SymmetricProductSpace S'' n''} (hx : Carries h x y) (hy : Carries k y z) :
    Carries (k ∘ h) x z := by
  obtain ⟨p, σ, rfl, rfl⟩ := hx
  obtain ⟨q, τ, hq, rfl⟩ := hy
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (h ∘ p ∘ σ) q).1 hq.symm
  subst hπ
  exact ⟨p, τ.trans (π.trans σ), rfl, rfl⟩

section Paths

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  [TopologicalSpace S''] [ChartedSpace ℂ S''] [RiemannSurface S''] [Nonempty S''] {n n' n'' : ℕ}

/-- A biholomorphism of surfaces gives a diffeomorphism of symmetric products that carries each
tuple to its image, also when only the numbers of entries are equal. -/
theorem exists_diffeomorph_carries_of_mdifferentiable {h : S ≃ₜ S'}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) (e : n' = n) :
    ∃ F : SymmetricProductSpace S n ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n' → ℂ)⟯
        SymmetricProductSpace S' n',
      ∀ x, Carries h x (F x) := by
  subst e
  let σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  refine ⟨ModuliTransport.realDiffeomorph (Transport.symMap (d := n') σ), fun x => ?_⟩
  exact (Conjugation.carries_iff_eq h x _).2 rfl

variable {J : ℝ → ∀ x : SymmetricProductSpace S n,
    TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' n',
    TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x}
  {J'' : ℝ → ∀ x : SymmetricProductSpace S'' n'',
    TangentSpace 𝓘(ℝ, Fin n'' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n'' → ℂ) x}
  {h : S → S'} {k : S' → S''}

/-- Paths intertwined by two maps of surfaces, each with a diffeomorphism of symmetric products
over it, are intertwined by the composite. -/
theorem IntertwinesPaths.comp (hJ : IntertwinesPaths h J J') (hJ' : IntertwinesPaths k J' J'')
    (hh : ∃ F : SymmetricProductSpace S n ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n' → ℂ)⟯
      SymmetricProductSpace S' n', ∀ x, Carries h x (F x))
    (hk : ∃ G : SymmetricProductSpace S' n' ≃ₘ^∞⟮𝓘(ℝ, Fin n' → ℂ), 𝓘(ℝ, Fin n'' → ℂ)⟯
      SymmetricProductSpace S'' n'', ∀ x, Carries k x (G x)) :
    IntertwinesPaths (k ∘ h) J J'' := by
  obtain ⟨F, hF, hFJ⟩ := hJ
  obtain ⟨G, hG, hGJ⟩ := hJ'
  obtain ⟨F', hF'⟩ := hh
  obtain ⟨G', hG'⟩ := hk
  obtain rfl : F = F' := eq_of_forall_carries hF hF'
  obtain rfl : G = G' := eq_of_forall_carries hG hG'
  refine ⟨G' ∘ F', fun x => (hF x).comp (hG _), fun r hr x v => ?_⟩
  rw [mfderiv_comp x (G'.mdifferentiable (by simp) (F' x)) (F'.mdifferentiable (by simp) x)]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [hFJ r hr x v, hGJ r hr]

/-- Intertwined paths stay intertwined when both are reversed in time and negated. -/
theorem IntertwinesPaths.reverse (hJ : IntertwinesPaths h J J') :
    IntertwinesPaths h (fun r x => -J (1 - r) x) (fun r x => -J' (1 - r) x) := by
  obtain ⟨F, hF, hFJ⟩ := hJ
  refine ⟨F, hF, fun r hr x v => ?_⟩
  rw [_root_.neg_apply, map_neg,
    hFJ (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩, _root_.neg_apply]

end Paths

end FloerAnalysis
