/-
The special circles of a turned two-handle triple with other parameters.
-/
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Numbering

/-!
# The special circles of a triple

In a turned two-handle triple one framing circle and one circle of the knot's diagram cross in one
point.  They are the framing of the knot and its dual circle.  The parameters of these two circles
are free.

## Main results

* `DualCore.IsCoreSystem.range_eq_of_crossing`: circles that cross once are special.
* `DualCore.IsCoreSystem.update`: other parameters of the special circles.
-/

open scoped Manifold ContDiff
open Set Metric Topology Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

/-- **Circles that cross once are the special ones.** -/
theorem IsCoreSystem.range_eq_of_crossing (hs : IsCoreSystem σ b g) {k i : Fin (D₀.genus + 1 - 1)}
    {s₀ t₀ : Circle} (hst : D₀.upper i t₀ = σ.third k s₀)
    (hone : ∀ s, σ.third k s ∈ range (D₀.upper i) → s = s₀) :
    range (b 0) = range (σ.third k) ∧ range (g 0) = range (D₀.upper i) := by
  obtain ⟨r, hr⟩ := hs.range_fst
  obtain ⟨r', hr'⟩ := hs.range_snd
  have hι : Injective (surfaceMap σ) :=
    D.isDiagram.complexStructure.isEmbedding.injective.comp σ.surfaceEquiv.1.injective
  obtain ⟨j, hj : range (D.upper j) = range (σ.surfaceEquiv.1 ∘ σ.third k)⟩ :=
    σ.surfaceEquiv.2.1.2.1.subset ⟨k, rfl⟩
  have hb : range (b (r.symm j)) = range (σ.third k) := by
    refine hι.image_injective ?_
    rw [← range_comp, hr, r.apply_symm_apply, range_comp, hj, ← range_comp, ← range_comp,
      surfaceMap, comp_assoc]
  have hg : range (g (r'.symm i)) = range (D₀.upper i) := by rw [hr', r'.apply_symm_apply]
  obtain ⟨l, hl⟩ : ∃ l, l = r.symm j := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l', l' = r'.symm i := ⟨_, rfl⟩
  rw [← hl] at hb
  rw [← hl'] at hg
  obtain rfl : l = l' := by
    by_contra hne
    refine disjoint_left.1 (hs.disjoint _ _ hne).2.2 (hb.ge (mem_range_self s₀)) (hg.ge ?_)
    exact hst ▸ mem_range_self t₀
  obtain rfl : l = 0 := by
    by_contra hne
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 hne
    obtain ⟨F, hF, hFA, hFb⟩ := hs.exists_disc_off m
    obtain ⟨F', hF', hFb'⟩ := MOV.exists_disc_of_range_eq (f := surfaceMap σ ∘ b m.succ)
      (g := surfaceMap σ ∘ σ.third k) (A := D.upperBody \ range (K 0))
      ((D.isDiagram.complexStructure.isEmbedding.comp σ.surfaceEquiv.1.isEmbedding).comp
        (hs.smooth _).1.isEmbedding)
      ((D.isDiagram.complexStructure.isEmbedding.comp σ.surfaceEquiv.1.isEmbedding).continuous.comp
        (σ.third_isSmoothEmbedding k).isEmbedding.continuous)
      (by rw [range_comp, range_comp, hb]) ⟨⟨F, hF⟩, hFA, hFb⟩
    exact not_disjoint_of_crossing σ hst hone F'.continuous (hF'.trans sdiff_subset) hFb'
      (disjoint_of_subset_left hF' disjoint_sdiff_left)
  exact ⟨hb, hg⟩

/-- **The parameters of the special circles are free.** -/
theorem IsCoreSystem.update (hs : IsCoreSystem σ b g) {β κ : C(Circle, D₀.Surface)}
    (hβ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ β)
    (hκ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ κ) (hb : range β = range (b 0))
    (hg : range κ = range (g 0)) (hβκ : ∀ s t, β s = κ t ↔ s = 1 ∧ t = 1)
    (hc : crossingSign β κ 1 1 ≠ 0) :
    IsCoreSystem σ (Function.update b 0 β) (Function.update g 0 κ) := by
  have hb' : ∀ i, range (Function.update b 0 β i) = range (b i) := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Function.update_self, hb]
    · rw [Function.update_of_ne hi]
  have hg' : ∀ i, range (Function.update g 0 κ i) = range (g i) := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Function.update_self, hg]
    · rw [Function.update_of_ne hi]
  exact {
    range_fst := hs.range_fst.imp fun r hr i => by rw [range_comp, hb', ← range_comp, hr]
    range_snd := hs.range_snd.imp fun r hr i => (hg' i).trans (hr i)
    smooth := fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [Function.update_self, Function.update_self]
        exact ⟨hβ, hκ⟩
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact hs.smooth i
    disjoint := fun i k hik => by
      rw [hb', hb', hg', hg']
      exact hs.disjoint i k hik
    connected := by
      simp only [hb', hg']
      exact hs.connected
    apply_eq_iff := fun s t => by
      rw [Function.update_self, Function.update_self]
      exact hβκ s t
    crossing := by rwa [Function.update_self, Function.update_self]
    exists_disc := by
      obtain ⟨F, hF, hFU, hFK, hFb⟩ := hs.exists_disc
      have hι := D.isDiagram.complexStructure.isEmbedding.comp σ.surfaceEquiv.1.isEmbedding
      obtain ⟨F', h1, h2, h3, h4⟩ := Manifold3.exists_disc_of_range_eq (e := surfaceMap σ ∘ b 0)
        (e' := surfaceMap σ ∘ β) (hι.comp (hs.smooth 0).1.isEmbedding) (hι.comp hβ.isEmbedding)
        (by rw [range_comp, range_comp, hb]) hF hFb
      refine ⟨F', h1, h2.subset.trans hFU, fun z => ?_, fun z u hz => ?_⟩
      · obtain ⟨z', hz', hn⟩ := h3 z
        rw [hz', hFK, ← norm_eq_zero, hn, norm_eq_zero]
      · rw [Function.update_self]
        exact h4 z u hz
    exists_disc_off := fun i => by
      rw [Function.update_of_ne (Fin.succ_ne_zero i)]
      exact hs.exists_disc_off i }

end FurtherProofs.ContactClass.DualCore

end
