/-
Isomorphisms of the Banach spaces given at almost every point.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedConjugation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness

/-!
# Isomorphisms given at almost every point

A linear map of sections that is continuous in the stored jet at almost every point is continuous,
by the closed graph theorem, and multiplication by a continuous invertible field that is bounded
with its inverse is an isomorphism of the right-hand sides.

## Main results

* `FloerTheory.RectangleSigns.continuous_of_ae_apply`: the continuity.
* `FloerTheory.RectangleSigns.exists_mulEquiv`: the multiplication.
-/

open Set Filter MeasureTheory HeegaardFloer FloerAnalysis
open scoped Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A linear map of sections given at almost every point is continuous.** -/
theorem continuous_of_ae_apply (hp : 2 < p) (hp' : p ≠ ⊤)
    (G : Punctured.PuncturedSections d hC p →ₗ[ℝ] Punctured.PuncturedSections d hC p)
    {L : ℝ × ℝ → TR.Jet d → TR.Jet d} (hL : ∀ x, Continuous (L x))
    (hG : ∀ δ, ∀ᵐ x ∂puncturedMeasure C,
      (G δ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
        L x ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x)) :
    Continuous G := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  refine G.continuous_of_seq_closed_graph fun u δ ε hu hGu => ?_
  have hu' := ((continuous_subtype_val.tendsto δ).comp hu)
  have hG' := ((continuous_subtype_val.tendsto ε).comp hGu)
  obtain ⟨n, hn, h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hu').exists_seq_tendsto_ae
  obtain ⟨m, hm, h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hG'.comp hn.tendsto_atTop)).exists_seq_tendsto_ae
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h₁, h₂, hG δ, ae_all_iff.2 fun i => hG (u (n (m i)))] with x h₁ h₂ h₃ h₄
  rw [h₃]
  refine tendsto_nhds_unique h₂ ((((hL x).tendsto _).comp (h₁.comp hm.tendsto_atTop)).congr ?_)
  exact fun i => (h₄ i).symm

/-- **Multiplication by an invertible field** that is bounded with its inverse. -/
theorem exists_mulEquiv {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : ContinuousOn F (interior strip)) (hinv : ∀ x ∈ interior strip, (F x).IsInvertible)
    (hb : ∃ B, ∀ x ∈ interior strip, ‖F x‖ ≤ B ∧ ‖(F x).inverse‖ ≤ B) :
    ∃ M : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C),
      ∀ f, ⇑(M f) =ᵐ[puncturedMeasure C] fun x => F x (f x) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨M, hM⟩ := Punctured.exists_mulMap (C := C) (p := p) hF ⟨B, fun x hx => (hB x hx).1⟩
  obtain ⟨M', hM'⟩ := Punctured.exists_mulMap (C := C) (p := p) (L := fun x => (F x).inverse)
    (fun x hx => ((hinv x hx).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      (hF x hx)) ⟨B, fun x hx => (hB x hx).2⟩
  refine ⟨ContinuousLinearEquiv.equivOfInverse M M' (fun f => Lp.ext ?_) fun f => Lp.ext ?_, hM⟩
  · filter_upwards [hM' (M f), hM f, Punctured.ae_mem_interior C] with x h₁ h₂ hx
    rw [h₁, h₂, (hinv x hx).inverse_apply_self]
  · filter_upwards [hM (M' f), hM' f, Punctured.ae_mem_interior C] with x h₁ h₂ hx
    rw [h₁, h₂, (hinv x hx).self_apply_inverse]

end FloerTheory.RectangleSigns

end
