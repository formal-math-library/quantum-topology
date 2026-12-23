/-
The strips of an open book with their half turns as bands about circles of the double of the page.
-/
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookBands

/-!
# Bands about the circles of a diagram of an open book

On a surface embedded onto the double of the page the strips with their half turns, after a change
of the height, are bands, and the graphs of a function in them are disjoint circles.

## Main results

* `FurtherProofs.ContactClass.exists_bookCircles`
-/

open Set Function Filter FarFloer.Contact FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {d : ℕ}
  {F : Fin d → ℝ × ℝ → M} {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **The bands and their circles.** -/
theorem exists_bookCircles {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {ι : S → M} (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hr : range ι = {q | q ∈ (⋃ i, range (L i)) ∨ θ q = 1 ∨ θ q = -1})
    (h : IsStripSystem θ T δ F) (hK : IsHalfTurn θ T K) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ u, deriv k u ≠ 0) (hki : Injective k) (hk1 : ∀ u, |k u| < 1) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfp : Periodic f (2 * π)) (hf1 : ∀ t, |f t| < 1) :
    ∃ (Γ : Fin d → ℝ × ℝ → S) (a : Fin d → Circle → S), (∀ i, IsBand (Γ i)) ∧
      (∀ i p, ι (Γ i p) = turnBand (F i) K (p.1, k p.2)) ∧ CurveFamily.IsCurveFamily a ∧
      ∀ i t, a i (Circle.exp t) = Γ i (t, f t) := by
  obtain ⟨G, hG, -, hGF⟩ := exists_isBand h hK hι.contMDiff hι.isEmbedding.injective hr
    fun g hg => MOV.contMDiff_of_smoothEmbedding_comp hι hg
  have hΓ := fun i => isBand_heightChange (hG i) hk hk' hki hk1
  have ha := fun i => isSmoothEmbedding_graph (hΓ i) hf hfp hf1
  refine ⟨_, _, hΓ, fun i p => hGF i _, Diag.isCurveFamily_of_isSmoothEmbedding (fun i => (ha i).1)
    fun i j hij => disjoint_left.2 ?_, fun i t => (ha i).2 t⟩
  rintro _ ⟨s, rfl⟩ ⟨t, e⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective s
  obtain ⟨t, rfl⟩ := Circle.exp_surjective t
  rw [(ha i).2, (ha j).2] at e
  have e' := congrArg ι e
  rw [hGF, hGF] at e'
  exact hij (turnBand_injective h hK e').1.symm

end FurtherProofs.ContactClass
