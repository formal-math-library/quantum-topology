/-
The Kähler forms of the resolved conifold as a complex manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.AmbientExtension
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldManifold
import Canon.Published3.Complex.KahlerForm

/-!
# The Kähler forms of the resolved conifold

The resolved conifold is a closed submanifold of the vector space of its coordinates.  Every Kähler
form that it has as a complex manifold is the restriction of a form of that space.

## Main results

* `ConifoldTransition.isKahlerForm_iff_exists_pullback_eq`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ConifoldTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {ι : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}

/-- **The Kähler forms of the resolved conifold**, as a complex manifold, are the restrictions of
the forms of the ambient space with the property `ConifoldTransition.IsKahlerForm`. -/
theorem isKahlerForm_iff_exists_pullback_eq [FiniteDimensional ℝ E]
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ ι)
    (hr : range ι = resolvedConifold)
    (hc : ∀ x (v : E), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ι x (Complex.I • v) =
      complexStructure (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ι x v))
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ} :
    Published3.IsKahlerForm θ ↔ ∃ η, IsKahlerForm η ∧
      Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ι η = θ := by
  have : IsManifold 𝓘(ℝ, E) ∞ X := inferInstance
  let L (x : X) : E →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, _) ι x
  have hL (x : X) : resolvedConifoldTangent (ι x) = range (L x) :=
    (SkeinCount.range_mfderiv_eq hι hr x).symm
  have hLc (x : X) (v : E) : complexStructure (ι x) (L x v) = L x (Complex.I • v) := (hc x v).symm
  have key {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → _ [⋀^Fin 2]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) :
      IsKahlerForm η ↔ Published3.IsKahlerForm (Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, _) ι η) := by
    have hs := (Manifold.isSmoothForm_self_iff η).2 hη
    have h₂ (x : X) (v w : E) : Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, _) ι η x ![v, w] =
        η (ι x) ![L x v, L x w] := congrArg (η (ι x)) (funext fun i => by fin_cases i <;> rfl)
    have h₃ : Manifold.extDeriv 𝓘(ℝ, E) (Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, _) ι η) = 0 ↔
        ∀ x u v w, extDeriv η (ι x) ![L x u, L x v, L x w] = 0 := by
      rw [Manifold.extDeriv_pullback hs hι.contMDiff, Manifold.extDeriv_self]
      refine ⟨fun h x u v w => ?_, fun h => funext fun x => ?_⟩
      · exact (congrArg (extDeriv η (ι x)) (funext fun i => by fin_cases i <;> rfl)).trans
          (DFunLike.congr_fun (congrFun h x) ![u, v, w])
      · exact ContinuousAlternatingMap.ext fun v =>
          (congrArg (extDeriv η (ι x)) (funext fun i => by fin_cases i <;> rfl)).trans
            (h x (v 0) (v 1) (v 2))
    have h₀ (x : X) (v : E) : L x v ≠ 0 ↔ v ≠ 0 :=
      (map_ne_zero_iff (L x) (hι.isImmersion.injective_mfderiv (by simp) x))
    simp only [IsKahlerForm, ← hr, forall_mem_range, hL, hLc, and_iff_right hη, forall_and, h₀,
      ← h₂, ← h₃]
    exact ⟨fun h => ⟨hs.pullback hι.contMDiff, h.1, h.2.1, h.2.2⟩,
      fun h => ⟨h.closed, h.invariant, h.positive⟩⟩
  have hX : IsClosed resolvedConifold :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq
      (Continuous.matrix_mul (by unfold lineProjection; fun_prop) continuous_snd) continuous_snd)
  constructor
  · intro hθ
    obtain ⟨η, hη, rfl⟩ := hι.exists_contDiff_pullback_eq (hr ▸ hX) hθ.isSmoothForm
    exact ⟨η, (key hη).2 hθ, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact (key hη.1).1 hη

end ConifoldTransition
