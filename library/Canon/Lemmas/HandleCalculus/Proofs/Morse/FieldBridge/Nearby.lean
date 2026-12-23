/-
Fields of nearby Morse members of a family joined by steps.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldChain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedNode

/-!
# Fields of Morse functions and steps between them

A Morse function on a closed four-manifold has a generic field.  Nearby Morse members of a family
share an adapted one after a flow, so one push joins a field of the one to a field of the other.
Hence if any two fields of one function are joined, so are those of nearby members.

## Main definitions

* `HandleCalculus.Cerf.IsFieldOf f X`: a generic field which is a pseudo-gradient of `f`.

## Main results

* `HandleCalculus.Cerf.exists_isFieldOf`: every Morse function has one;
* `HandleCalculus.Cerf.eventually_areFieldsJoined`: nearby members are joined.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The field is a pseudo-gradient of the function and cuts out a node. -/
def IsFieldOf (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsPseudoGradient f X ∧ IsGenericField X

/-- A generic field of a pullback by a flow map is one push from one of the function. -/
theorem IsFieldOf.exists_isFieldStep {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
    (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (hψ : IsFlowMap ψ) (hf : IsMorseFunction (𝓡 4) f)
    (h : IsFieldOf (f ∘ ψ) X) : ∃ Y, IsFieldOf f Y ∧ IsFieldStep X Y :=
  let ⟨_, _, _, hN⟩ := h.2
  have hY := isPseudoGradient_fieldImage ψ hf.1 h.1
  have hg : IsGenericField (fieldImage ψ X) := ⟨⟨f, hf, hY⟩, _, _, hN.map ψ⟩
  ⟨_, ⟨hY, hg⟩, h.2, hg, .inl ⟨ψ, hψ, rfl⟩⟩

variable [T2Space M] [CompactSpace M]

/-- Every Morse function has a generic field. -/
theorem exists_isFieldOf {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) : ∃ X, IsFieldOf f X :=
  let ⟨X, φ, N, hX, _, hN⟩ := exists_adapted_fieldNode hf
  ⟨X, hX, ⟨f, hf, hX⟩, φ, N, hN⟩

variable (hfix : ∀ g : M → ℝ, IsMorseFunction (𝓡 4) g → AreChainJoined IsFieldOf IsFieldStep g g)
include hfix

/-- If any two fields of one function are joined, those of nearby Morse members of a family
are joined. -/
theorem eventually_areFieldsJoined {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {t₀ : ℝ}
    (hf : IsMorseFunction (𝓡 4) (F t₀)) :
    ∀ᶠ t in 𝓝 t₀, AreChainJoined IsFieldOf IsFieldStep (F t₀) (F t) := by
  obtain ⟨Ψ, -, hΨf, -, -, -, hshare⟩ := exists_flowMap_shared hF hf
  obtain ⟨X, φ, N, hX, hXad, hN⟩ := exists_adapted_fieldNode hf
  have hXg : IsGenericField X := ⟨⟨_, hf, hX⟩, φ, N, hN⟩
  filter_upwards [hshare X hX hXad, eventually_isMorseFunction hF hf] with t hXt hft
  obtain ⟨Y, hY, hstep⟩ := IsFieldOf.exists_isFieldStep (Ψ t) (hΨf t) hft ⟨hXt, hXg⟩
  intro X₀ X₁ hX₀ hX₁
  exact .trans _ _ _ (hfix _ hf X₀ X hX₀ ⟨hX, hXg⟩)
    (.trans _ _ _ (.rel _ _ hstep) (hfix _ hft Y X₁ hY hX₁))

end HandleCalculus.Cerf

end
