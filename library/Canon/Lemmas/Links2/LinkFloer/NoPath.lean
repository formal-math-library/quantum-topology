/-
Families of endomorphisms that are no paths of almost complex structures count no discs.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# No path, no discs

The moduli spaces of discs are empty for a family that is not a smooth path of almost complex
structures, so the differential of the minus complex vanishes.

## Main result

* `Published2.LinkFloer.minusDifferential_eq_zero_of_not_isAlmostComplexPath`
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.LinkFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {q : (Fin d → S) → X} {a b : Fin d → Set S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- No disc is counted. -/
theorem diskCount_eq_zero_of_not_isAlmostComplexPath
    (h : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (x y : X)
    (P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop) :
    diskCount q a b J x y P = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  have h0 : unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hu, _⟩ => h hu.1
  rw [h0, Set.ncard_empty, Nat.cast_zero, ite_self]

/-- The differential of the minus complex vanishes. -/
theorem minusDifferential_eq_zero_of_not_isAlmostComplexPath
    (h : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (w : Fin l → S) :
    minusDifferential.model q a b w J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, minusDifferential.model]
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  simp only [diskCount_eq_zero_of_not_isAlmostComplexPath h, map_zero, finsum_zero,
    Finsupp.single_zero, smul_zero]
  rfl

/-- The zero family is no path of almost complex structures when the symmetric product has points
and positive dimension. -/
theorem not_isAlmostComplexPath_zero [Nonempty X] (hd : 0 < d) :
    ¬ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun (_ : ℝ) (x : X) =>
      (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : (0 : Fin d → ℂ) = -(fun _ => 1) := h.1 0 ⟨le_rfl, zero_le_one⟩ x (fun _ : Fin d => (1 : ℂ))
  have h2 := congrFun h1 ⟨0, hd⟩
  simp at h2

end Published2.LinkFloer
