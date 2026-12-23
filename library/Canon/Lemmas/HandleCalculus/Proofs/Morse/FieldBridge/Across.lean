/-
A family passes a transverse connection by steps between generic fields.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Paths
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Slide

/-!
# Across a transverse connection

A one-parameter ordered family with a single connection at one time, which is transverse there,
has the fields just before and just after it joined by steps between generic fields: after the
normalisation each side is joined to one of the two ends of the slide in a twisted family.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.eqvGen_isFieldStep_across`: the two sides.
-/

noncomputable section

open Set Filter Function Relation Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {c : Fin m → ℂ × ℂ → M}

/-- **Across a transverse connection** the fields of an ordered family are joined by steps. -/
theorem IsOrderedFamily.eqvGen_isFieldStep_across {W : ℝ → M → EuclideanSpace ℝ (Fin 4)}
    {ψ : ℝ → ℝ → M → M} (F : IsOrderedFamily g a b W ψ c) {u₀ θ₀ : ℝ} {l k : Fin m}
    (h : IsConnection (ψ u₀) (c l) (c k) (Circle.exp θ₀ : ℂ))
    (honly : ∀ l' k' e, IsConnection (ψ u₀) (c l') (c k') e →
      l' = l ∧ k' = k ∧ e = (Circle.exp θ₀ : ℂ))
    (htr : IsTransverseConnection ψ (c l) (c k) (u₀, θ₀)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), EqvGen IsFieldStep (W (u₀ - x)) (W (u₀ + x)) := by
  obtain ⟨W', ψ', c', v, v', G, C, hstep⟩ := F.exists_isCrossing h honly htr
  obtain ⟨D, T, hD⟩ := C.exists_corners
  have hslide := EqvGen.rel _ _ T.isFieldStep_slide
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), IsFieldStep (W (u₀ + x)) (W' (u₀ + x)) :=
    hstep.filter_mono (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
  have hneg : ∀ᶠ x in 𝓝[>] (0 : ℝ), IsFieldStep (W (u₀ - x)) (W' (u₀ - x)) := by
    simpa only [sub_eq_add_neg] using
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left
        nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun x hx => neg_ne_zero.2 (ne_of_gt hx)⟩ :
        Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[≠] 0)).eventually hstep
  filter_upwards [hD, hpos, hneg] with x hx hp hn
  refine .trans _ _ _ (.rel _ _ hn) (.trans _ _ _ ?_ (.symm _ _ (.rel _ _ hp)))
  rcases hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact .trans _ _ _ e2 (.trans _ _ _ (.symm _ _ hslide) (.symm _ _ e1))
  · exact .trans _ _ _ e1 (.trans _ _ _ hslide (.symm _ _ e2))

end HandleCalculus.Cerf

end
