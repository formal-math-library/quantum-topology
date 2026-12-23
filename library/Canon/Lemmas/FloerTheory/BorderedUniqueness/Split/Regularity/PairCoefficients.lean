/-
The coefficients of the equation in a product of chart families.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ProductChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# Coefficients in products of chart families

In a product of chart families the derivative is that of gluing applied to those of the factors.
So structures that are the product of structures on the factors have as coefficients the pairs of
the coefficients of the factors.

## Main results

* `FloerTheory.BorderedUniqueness.fibreDeriv_pairChart`: the derivative along the fibre.
* `FloerTheory.BorderedUniqueness.pairChart_coefficients`: the coefficients.
-/

open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {d m : ℕ}

/-- The first coordinates, as a linear map. -/
def leftCLM (d m : ℕ) : (Fin (d + m) → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.castAdd m k)

/-- The last coordinates, as a linear map. -/
def rightCLM (d m : ℕ) : (Fin (d + m) → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.natAdd d k)

/-- Its values. -/
theorem leftCLM_apply (w : Fin (d + m) → ℂ) : leftCLM d m w = leftVec w := rfl

/-- Its values. -/
theorem rightCLM_apply (w : Fin (d + m) → ℂ) : rightCLM d m w = rightVec w := rfl

/-- A vector is determined by its parts. -/
theorem eq_of_parts {w w' : Fin (d + m) → ℂ} (h₁ : leftVec w = leftVec w')
    (h₂ : rightVec w = rightVec w') : w = w' :=
  funext fun k => Fin.addCases (congrFun h₁) (congrFun h₂) k

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {e : OpenPartialHomeomorph S S'} {U : Set S'}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hU : IsOpen U) (hd : Disjoint e.target U)
  {ΦR : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {ΦL : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S' m} {q : ℝ × ℝ} {v : Fin (d + m) → ℂ}
  (hR : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ ΦR (q, leftVec v))
  (hL : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin m → ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞ ΦL (q, rightVec v))
  (hblock : (ΦR (q, leftVec v), ΦL (q, rightVec v)) ∈ blockPairs e U)

/-- The derivative of gluing at the values of the two families. -/
def pairDeriv (e : OpenPartialHomeomorph S S')
    (ΦR : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (ΦL : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S' m) (q : ℝ × ℝ) (v : Fin (d + m) → ℂ) :
    ((Fin d → ℂ) × (Fin m → ℂ)) →L[ℝ] (Fin (d + m) → ℂ) :=
  mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ) (gluePair e)
    (ΦR (q, leftVec v), ΦL (q, rightVec v))

include he hes hU hd hR hL hblock in
/-- The derivative of the glued family. -/
theorem flatDeriv_pairChart (w : ℝ × ℝ) (u : Fin (d + m) → ℂ) :
    GLUB.flatDeriv (pairChart e ΦR ΦL) (q, v) (w, u) =
      pairDeriv e ΦR ΦL q v (GLUB.flatDeriv ΦR (q, leftVec v) (w, leftVec u),
        GLUB.flatDeriv ΦL (q, rightVec v) (w, rightVec u)) := by
  set Λ₁ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (d + m) → ℂ)).prod
    ((leftCLM d m).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (d + m) → ℂ)))
  set Λ₂ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (d + m) → ℂ)).prod
    ((rightCLM d m).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (d + m) → ℂ)))
  have h1 := HasMFDerivAt.comp (f := Λ₁) (q, v)
    (hR.mdifferentiableAt (by simp)).hasMFDerivAt Λ₁.hasFDerivAt.hasMFDerivAt
  have h2 := HasMFDerivAt.comp (f := Λ₂) (q, v)
    (hL.mdifferentiableAt (by simp)).hasMFDerivAt Λ₂.hasFDerivAt.hasMFDerivAt
  have hg : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ)
      (gluePair e) (ΦR (q, leftVec v), ΦL (q, rightVec v)) (pairDeriv e ΦR ΦL q v) :=
    ((contMDiffAt_gluePair he hes hU hd hblock).mdifferentiableAt (by simp)).hasMFDerivAt
  exact ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp (q, v) hg (h1.prodMk h2)).mfderiv (w, u)

include he hes hU hd hR hL hblock in
/-- The derivative along the fibre, and it is invertible with those of the factors. -/
theorem fibreDeriv_pairChart :
    (∀ u, GLUB.fibreDeriv (pairChart e ΦR ΦL) (q, v) u =
      pairDeriv e ΦR ΦL q v (GLUB.fibreDeriv ΦR (q, leftVec v) (leftVec u),
        GLUB.fibreDeriv ΦL (q, rightVec v) (rightVec u))) ∧
    Function.Bijective (pairDeriv e ΦR ΦL q v) :=
  ⟨fun u => flatDeriv_pairChart he hes hU hd hR hL hblock 0 u,
    (hasMFDerivAt_gluePair he hes hU hd hblock.1 hblock.2).2⟩

include he hes hU hd hR hL hblock in
/-- **The coefficients in a product of chart families** are pairs of those of the factors. -/
theorem pairChart_coefficients (hRi : (GLUB.fibreDeriv ΦR (q, leftVec v)).IsInvertible)
    (hLi : (GLUB.fibreDeriv ΦL (q, rightVec v)).IsInvertible)
    (hDi : (GLUB.fibreDeriv (pairChart e ΦR ΦL) (q, v)).IsInvertible)
    {J : ℝ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
    {KR : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {KL : ℝ → ∀ x : SymmetricProductSpace S' m,
      TangentSpace 𝓘(ℝ, Fin m → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℂ) x}
    (hJ : ∀ (z : Fin d → ℂ) (τ : Fin m → ℂ),
      GLUB.flatPath J q.1 (pairChart e ΦR ΦL (q, v)) (pairDeriv e ΦR ΦL q v (z, τ)) =
        pairDeriv e ΦR ΦL q v (GLUB.flatPath KR q.1 (ΦR (q, leftVec v)) z,
          GLUB.flatPath KL q.1 (ΦL (q, rightVec v)) τ)) :
    (∀ w, leftVec (GLUB.chartA (pairChart e ΦR ΦL) J (q, v) w) =
        GLUB.chartA ΦR KR (q, leftVec v) (leftVec w) ∧
      rightVec (GLUB.chartA (pairChart e ΦR ΦL) J (q, v) w) =
        GLUB.chartA ΦL KL (q, rightVec v) (rightVec w)) ∧
    leftVec (GLUB.chartB (pairChart e ΦR ΦL) J (q, v)) = GLUB.chartB ΦR KR (q, leftVec v) ∧
      rightVec (GLUB.chartB (pairChart e ΦR ΦL) J (q, v)) = GLUB.chartB ΦL KL (q, rightVec v) := by
  obtain ⟨hfib, hbij⟩ := fibreDeriv_pairChart he hes hU hd hR hL hblock
  have key : ∀ {u : Fin (d + m) → ℂ} {z : Fin d → ℂ} {τ : Fin m → ℂ},
      GLUB.fibreDeriv (pairChart e ΦR ΦL) (q, v) u = pairDeriv e ΦR ΦL q v (z, τ) →
      leftVec u = (GLUB.fibreDeriv ΦR (q, leftVec v)).inverse z ∧
        rightVec u = (GLUB.fibreDeriv ΦL (q, rightVec v)).inverse τ := fun {u z τ} h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hbij.1 ((hfib u).symm.trans h))
    exact ⟨hRi.bijective.1 (h1.trans (hRi.self_apply_inverse _).symm),
      hLi.bijective.1 (h2.trans (hLi.self_apply_inverse _).symm)⟩
  refine ⟨fun w => key ?_, key ?_⟩
  · show GLUB.fibreDeriv _ (q, v) ((GLUB.fibreDeriv _ (q, v)).inverse (GLUB.flatPath J q.1
      (pairChart e ΦR ΦL (q, v)) (GLUB.fibreDeriv (pairChart e ΦR ΦL) (q, v) w))) = _
    rw [hDi.self_apply_inverse, hfib, hJ]
    rfl
  · show GLUB.fibreDeriv _ (q, v) ((GLUB.fibreDeriv _ (q, v)).inverse
      (GLUB.flatDeriv (pairChart e ΦR ΦL) (q, v) ((1, 0), 0) + GLUB.flatPath J q.1
        (pairChart e ΦR ΦL (q, v))
        (GLUB.flatDeriv (pairChart e ΦR ΦL) (q, v) ((0, 1), 0)))) = _
    rw [hDi.self_apply_inverse, flatDeriv_pairChart he hes hU hd hR hL hblock,
      flatDeriv_pairChart he hes hU hd hR hL hblock, hJ, ← map_add]
    rfl

end FloerTheory.BorderedUniqueness

end
