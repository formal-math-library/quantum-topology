/-
Disjoint curves in a closed surface are the cores of disjoint annuli.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.ThinAnnulus
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Curve

/-!
# Annuli round disjoint curves

## Main results

* `FurtherTheory.CutPieces.exists_annuli`: finitely many disjoint simple closed curves in a closed
  surface are the cores of disjoint open annuli.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheory.CutPieces

open Surface

/-- **Annuli round disjoint curves.**  Finitely many disjoint simple closed curves in a closed
surface are the cores of disjoint open annuli. -/
theorem exists_annuli {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type*} [Finite ι] {c : ι → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) :
    ∃ b : ι → Circle × ℝ → S, (∀ i, IsOpenEmbedding (b i)) ∧
      (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
      ∀ i, range (fun z => b i (z, 0)) = c i := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hS (isOfType_of_homeomorph_standard (.refl _))
  have : T2Space S := e.symm.t2Space
  choose γ hγ hγc using hc
  have hcc : ∀ i, IsCompact (c i) := fun i => hγc i ▸ isCompact_range (hγ i).continuous
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (c i))
    fun i j hij => separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (hcc i)
      (hcc j) (hd hij))
  choose U hUo hcU hUW using fun i => mem_nhdsSet_iff_exists.1 (hW i)
  have hann : ∀ i, ∃ b : Circle × ℝ → S, IsOpenEmbedding b ∧ range b ⊆ U i ∧
      ∀ z, b (z, 0) = γ i z := fun i => by
    obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar (standardOrientation g)
      (γ₀ := ⟨fun z => e (γ i z), e.continuous.comp (hγ i).continuous⟩)
      (e.isEmbedding.comp (hγ i))
    have h0 : ∀ z, (e.symm ∘ b) (z, 0) = γ i z := fun z => by
      rw [comp_apply, hb0]
      exact e.symm_apply_apply _
    obtain ⟨b', hb', hr, hb0'⟩ := exists_thin_annulus (e.symm.isOpenEmbedding.comp hb) (hUo i)
      fun z => by
        rw [h0]
        exact hcU i (hγc i ▸ mem_range_self z)
    exact ⟨b', hb', hr, fun z => (hb0' z).trans (h0 z)⟩
  choose b hb hbU hb0 using hann
  exact ⟨b, hb, fun i j hij => (hWd hij).mono ((hbU i).trans (hUW i)) ((hbU j).trans (hUW j)),
    fun i => (congrArg range (funext (hb0 i))).trans (hγc i)⟩

end FurtherTheory.CutPieces

end
