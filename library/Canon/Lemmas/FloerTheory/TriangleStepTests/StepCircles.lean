/-
The circles and the target path that the two ends of a triangle step must have.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths

/-!
# What the two ends of a step share

In a change of the upper circles the two diagrams have the same lower circles in the manifold, and
in a change of the lower circles the same upper ones.  The output path of a step is carried to the
path of the second diagram by a diffeomorphism of symmetric products, so in positive genus that
path is not zero.  Multiplicities of both signs, the admissibility that does not look at the
structure, give the weak admissibility of a step for all evaluations.

## Main results

* `FloerTheory.TriangleStepTests.upperStep_lower_circles`, `lowerStep_upper_circles`.
* `FloerTheory.TriangleStepTests.isEmpty_upperStep_zero_target`, `isEmpty_lowerStep_zero_target`.
* `FloerTheory.TriangleStepTests.isAdmissibleForPairings_of_both_signs`.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set
open Manifold3 (circleSet IsPeriodicDomain)

noncomputable section

namespace FloerTheory.TriangleStepTests

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- Families with the same circles on identified surfaces have the same circles in the manifold. -/
theorem range_inclusion_circles {e : D.Surface ≃ₜ D'.Surface}
    (he : D'.inclusion ∘ e = D.inclusion) {ι κ : Type*} {γ : ι → Circle → D.Surface}
    {δ : κ → Circle → D'.Surface} (h : (range fun i => range (e ∘ γ i)) = range (range ∘ δ)) :
    (range fun j => range (D'.inclusion ∘ δ j)) = range fun i => range (D.inclusion ∘ γ i) := by
  have h1 : (range fun j => range (D'.inclusion ∘ δ j)) =
      (D'.inclusion '' ·) '' range (range ∘ δ) := by
    rw [← range_comp]
    exact congrArg range (funext fun j => range_comp _ _)
  rw [h1, ← h, ← range_comp]
  refine congrArg range (funext fun i => ?_)
  rw [Function.comp_apply, ← range_comp, ← Function.comp_assoc, he]

/-- A change of the upper circles leaves the lower circles where they are. -/
theorem upperStep_lower_circles (σ : UpperTriangleStep f s D J D' J') :
    (range fun i => range (D'.inclusion ∘ D'.lower i)) =
      range fun i => range (D.inclusion ∘ D.lower i) :=
  range_inclusion_circles σ.inclusion_eq.1 σ.lower_eq

/-- A change of the lower circles leaves the upper circles where they are. -/
theorem lowerStep_upper_circles (σ : LowerTriangleStep f s D J D' J') :
    (range fun i => range (D'.inclusion ∘ D'.upper i)) =
      range fun i => range (D.inclusion ∘ D.upper i) :=
  range_inclusion_circles σ.inclusion_eq.1 σ.upper_eq

/-- An almost complex path is intertwined with no zero path along a biholomorphism. -/
theorem not_intertwinesPaths_zero {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n n' : ℕ} (hd : 0 < n) (hn : n' = n) {e : S ≃ₜ S'}
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
    {I : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) I) :
    ¬ IntertwinesPaths e I (fun (_ : ℝ) (q : SymmetricProductSpace S' n') =>
      (0 : TangentSpace 𝓘(ℝ, Fin n' → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) q)) := by
  rintro ⟨G, hG, hGI⟩
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable he.1 he.2 hn
  obtain rfl : G = F := eq_of_forall_carries hG hF
  obtain ⟨p⟩ := ‹Nonempty S›
  let x : SymmetricProductSpace S n := SymmetricProductSpace.mk fun _ => p
  let v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x := (1 : Fin n → ℂ)
  have h0 : mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n' → ℂ) F x (I 0 x v) = 0 :=
    hGI 0 (left_mem_Icc.2 zero_le_one) x v
  have hz : I 0 x v = 0 :=
    (F.mfderivToContinuousLinearEquiv (by simp) x).map_eq_zero_iff.1 h0
  have h2 := hI.1 0 (left_mem_Icc.2 zero_le_one) x v
  rw [hz, map_zero] at h2
  exact absurd (show (0 : ℂ) = -1 from congrFun h2 ⟨0, hd⟩) (by norm_num)

/-- No change of the upper circles ends at the zero path. -/
theorem isEmpty_upperStep_zero_target (hg : 0 < D.genus) (hg' : D'.genus = D.genus) :
    IsEmpty (UpperTriangleStep f s D J D' fun _ _ => 0) :=
  ⟨fun σ => not_intertwinesPaths_zero (by omega) (by omega) σ.holomorphic
    σ.isNearlySymmetric.2.1 σ.intertwines⟩

/-- No change of the lower circles ends at the zero path. -/
theorem isEmpty_lowerStep_zero_target (hg : 0 < D.genus) (hg' : D'.genus = D.genus) :
    IsEmpty (LowerTriangleStep f s D J D' fun _ _ => 0) :=
  ⟨fun σ => not_intertwinesPaths_zero (by omega) (by omega) σ.holomorphic
    σ.isNearlySymmetric.2.1 σ.intertwines⟩

/-- Weak admissibility that does not depend on the structure, multiplicities of both signs of
every non-zero sum of periodic domains, gives that of every evaluation. -/
theorem isAdmissibleForPairings_of_both_signs {M : Type*} [TopologicalSpace M] {g : ℕ} {S : Set M}
    {A B C : Fin g → Circle → M} {z : M} {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop}
    (hf : (-1 : ℤ) ∉ f.levels)
    (h : ∀ P₁ P₂ P₃ : M → ℤ, IsPeriodicDomain S (circleSet A) (circleSet B) {z} P₁ →
      IsPeriodicDomain S (circleSet B) (circleSet C) {z} P₂ →
      IsPeriodicDomain S (circleSet A) (circleSet C) {z} P₃ →
      (∃ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C), P₁ p + P₂ p + P₃ p ≠ 0) →
      (∃ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C), 0 < P₁ p + P₂ p + P₃ p) ∧
        ∃ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C), P₁ p + P₂ p + P₃ p < 0) :
    IsAdmissibleForPairings S A B C z c₁ c₂ c₃ f :=
  fun P₁ P₂ P₃ h₁ h₂ h₃ hne _ _ _ _ _ _ =>
    ⟨fun hm => absurd hm hf, fun _ _ => h P₁ P₂ P₃ h₁ h₂ h₃ hne⟩

end FloerTheory.TriangleStepTests

end
