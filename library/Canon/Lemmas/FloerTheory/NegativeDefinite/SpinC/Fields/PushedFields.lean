/-
The field of a generator equal to the gradient-like field on caps and on a part of the level.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedClass

/-!
# Pushing the field of a generator off caps and lines

The field of a generator may be taken equal to the compatible field on the caps of bands of both
families of circles and on any compact part of the surface that holds neither the base point nor
a point of the tuple, without changing its class.

## Main results

* `FloerTheory.NegativeDefinite.exists_eqOn_caps`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function FloerAnalysis FloerAnalysis.SpinClass
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w v : ∀ q : M, TangentSpace (𝓡 3) q} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- **The field equal to the gradient-like one on caps and lines.** -/
theorem exists_eqOn_caps (hw : IsCompatibleField H₁ H₂ α β w) {F : LowerFlow w g}
    {G : LowerFlow (fun q => -w q) g} (hF : ∀ i, F.circle i = range (α i))
    (hG : ∀ j, G.circle j = range (β j)) (hFl : F.level = H₁ ∩ H₂) (hlev : G.level = F.level)
    {L L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L) (B' : G.Bands L')
    (hα : ∀ i, IsCompact (F.circle i)) (hβ : ∀ j, IsCompact (G.circle j)) {z : M}
    (hz : z ∈ H₁ ∩ H₂) (hzB : ∀ i, z ∉ B.band i) (hzB' : ∀ j, z ∉ B'.band j) {x : Fin g → M}
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k)))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hball : SpinBalls.IsBallChange w z x v) {Q : Set M} (hQ : IsCompact Q)
    (hQl : Q ⊆ F.level) (hzQ : z ∉ Q) (hxQ : ∀ k, x k ∉ Q) :
    ∃ (u : ∀ q : M, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv ∧
        ∀ q ∈ (⋃ i, B.caps i) ∪ (⋃ j, B'.caps j) ∪ Q, u q = w q := by
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hF i ▸ range_nonempty _
  have hne' : ∀ j, (G.circle j).Nonempty := fun j => hG j ▸ range_nonempty _
  have hzl : z ∈ F.level := hFl ▸ hz
  choose θ hθ using fun i => (B.mem_circle_iff_param hα hne (q := x (σ.symm i))).1
    (by simpa [hF] using hxα (σ.symm i))
  choose θ' hθ' using fun j => (B'.mem_circle_iff_param hβ hne' (q := x (τ.symm j))).1
    (by simpa [hG] using hxβ (τ.symm j))
  refine SpinBalls.exists_eqOn_compact hw σ τ hxα hxβ hz hv hball
    (((isCompact_iUnion fun i => (B.caps_spec i (hα i) (hne i)).1).union
      (isCompact_iUnion fun j => (B'.caps_spec j (hβ j) (hne' j)).1)).union hQ)
    fun γ hγ h₀ => ?_
  have hB := B.disjoint_trajectory_liftSet hα hne (mem_univ z) hzl hzB one_pos (θ := θ) hγ
    (h₀.imp id fun ⟨k, hk⟩ => ⟨σ k, by rw [hθ, Equiv.symm_apply_apply, hk]⟩)
  have hB' := B'.disjoint_trajectory_liftSet hβ hne' (mem_univ z) (hlev.ge hzl) hzB' one_pos
    (θ := θ') (isMIntegralCurve_comp_neg hγ)
    (by
      simp only [neg_zero]
      exact h₀.imp id fun ⟨k, hk⟩ => ⟨τ k, by rw [hθ', Equiv.symm_apply_apply, hk]⟩)
  rw [← (neg_surjective (G := ℝ)).range_comp γ] at *
  refine ((hB.mono_left subset_union_left).union_left
    (hB'.mono_left subset_union_left)).union_left ?_
  rw [(neg_surjective (G := ℝ)).range_comp γ]
  refine F.disjoint_trajectory hγ (h₀.elim (fun h => h ▸ hzl) fun ⟨k, hk⟩ => ?_)
    fun q hq => ⟨F.ne_zero_of_level (hQl hq), fun _ e => ?_⟩
  · rw [hk]
    exact ((hF (σ k)).ge (hxα k)).1
  · rw [F.exit_level (hQl hq)] at e
    rcases h₀ with h | ⟨k, hk⟩
    · exact hzQ (h ▸ e ▸ hq)
    · exact hxQ k (hk ▸ e ▸ hq)

end FloerTheory.NegativeDefinite

end
