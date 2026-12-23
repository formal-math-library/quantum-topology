/-
The surface of a short neck with other circles on the torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadSurface

/-!
# Marked surfaces of short necks with carried circles

The stabilised surface of a short neck over a marked multi-diagram is a marked surface of one model,
also when a diffeomorphism of the torus is applied after the disc is stretched and sewn.  The short
necks for each two of the families are short necks read on this surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_turnedSurface`: the surface.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {δ : Fin 3 → Circle → AngleTorus}
  (hδ : IsTorusSystem δ) {Z : MarkedSurface D.Surface}
  {ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  (hψ : IsOrientationPreservingOn ψ univ) (hfix : ∀ x ∈ circleUnion D ∪ range D.w, ψ x = x)
  {N' N₁ : MultiPlace (markedMulti D Z)}
  (hN : IsMatched N.coord N'.coord (markedThrough ⟨D.Surface, ψ, hψ⟩ Z).map)
  {c' : BoundaryCoordinates Z.Carrier 1} {r l : ℝ} (hr : IsShrunkCoordinate N₁.coord N'.coord r)
  (hc₁ : IsShrunkCoordinate c' N₁.coord l) (hl : l ≤ 1 / 2)
  {ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hρ : ∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y)

include hfix hN hr hl hρ in
/-- **The surface of a short neck** over the marked multi-diagram, where `ψ` changes the marking off
the circles and the basepoints and `ρ` carries the circles of the torus. -/
theorem exists_turnedSurface :
    ∃ (Φ : (N.model hc hδ).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c')
      (hΦ : IsOrientationPreservingOn Φ univ),
      (∀ x ∈ circleUnion D ∪ range D.w, Φ (oldMap c x) = oldMap c' (Z.map x)) ∧
      (∀ i t, Φ (newMap c (δ i t)) = newMap c' (ρ (δ i t))) ∧
      ∀ {i j : Fin 3} (hij : i ≠ j) {Δ : MultiAnalyticData D}
        {σ σ₁ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
        (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
        (hσ₁ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₁ y = y)
        {A : AnalyticData ((markedMulti D Z).pair i j hij)} {P : MarkedPath (M := D) Z}
        {U : Set AngleTorus} {K : ℝ≥0} {S : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {b : ℝ}
        {A' : AnalyticData ((N₁.pair hij).model hc₁)}
        {Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c') (D.d + 1))},
        IsShortNeck (N₁.pair hij) hc₁ A P U K b S
          (torusMarking (D := (markedMulti D Z).pair i j hij) hc₁.target hσ₁) A' Q →
        (∀ y, σ₁ y = ρ (σ y)) → l ≤ b →
        A.nearDiagonal = (markedData (markedThrough ⟨D.Surface, ψ, hψ⟩ Z)
          (Δ.pairData i j hij)).nearDiagonal →
        A.metric = (markedData (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) (Δ.pairData i j hij)).metric →
        IsMultiNeck N hc hδ hij Δ (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) P U K r S b hσ
          ⟨ModelSurface c', Φ, hΦ⟩ Q := by
  have hrl : 0 < r * l := mul_pos hr.pos hc₁.pos
  have hrl' : r * l ≤ l := mul_le_of_le_one_left hc₁.pos.le hr.le_one
  obtain ⟨t, ht, e⟩ : ∃ t, 0 ≤ t ∧ Real.exp (-t) / 2 = r * l :=
    ⟨-Real.log (2 * (r * l)), neg_nonneg.2 (Real.log_nonpos (by positivity) (by linarith)), by
      rw [neg_neg, Real.exp_log (by positivity)]
      ring⟩
  have hc' : IsShrunkCoordinate c' N'.coord (Real.exp (-t) / 2) :=
    e ▸ isShrunkCoordinate_trans hr hc₁
  have h := IsMatched.stretched (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) hN hc ht hc'
  let X : MarkedSurface (N.model hc hδ).Surface := markedThrough (sewnMarking (stretchedSurface
    N.coord N.target (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) t) h)
      (torusMarking (D := (markedMulti D Z).pair 0 1 (by decide)) hc₁.target hρ)
  refine ⟨X.map, X.isOrientationPreservingOn, fun x hx => ?_, fun i t => ?_, ?_⟩
  · have hs : x ∈ (oldMap c).source := oldMap_source c ▸ notMem_small_disc c
      (disjoint_right.1 (disjoint_source_of_shrunk hc N.disjoint) hx)
    have hY : (stretchedSurface N.coord N.target (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) t).map x =
        Z.map x := (congrArg (fun x => Z.map (ψ x)) ((exists_stretchFlow N.coord N.target (a := 2)
      (b := 3) two_pos (by norm_num) (by norm_num)).choose_spec.choose_spec.2.2.1 t x
        (.inl (disjoint_right.1 N.disjoint hx)))).trans (congrArg Z.map (hfix x hx))
    exact (congrArg (extendTorusDiffeomorph hρ hc₁.target) (sewnDiffeomorph_oldMap h hs)).trans
      ((extendTorusDiffeomorph_oldMap hρ hc₁.target (h.mem_oldMap_source hs)).trans
        (congrArg (oldMap c') hY))
  · have hs := notMem_small_disc torusCoordinates (hδ.notMem i t)
    exact (congrArg (extendTorusDiffeomorph hρ hc₁.target) (sewnDiffeomorph_newMap h
      (newMap_source c hc.target ▸ hs))).trans (extendTorusDiffeomorph_newMap hρ hc₁.target
        (newMap_source c' hc₁.target ▸ hs))
  · intro i j hij Δ σ σ₁ hσ hσ₁ A P U K S b A' Q hQ hρσ hb hV hg
    exact hQ.isMultiNeck N hc hδ hij hψ hfix hN ht hc' hr hc₁ hσ hρ hσ₁ hρσ
      (e.le.trans (hrl'.trans hb)) hV hg

end FurtherProofs.FloerNaturality

end
