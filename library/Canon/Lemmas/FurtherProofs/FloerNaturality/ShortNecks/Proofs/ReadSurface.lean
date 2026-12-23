/-
The surface of a short neck over a marked multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.SewnMulti
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.ShrunkCoordinates

/-!
# Marked surfaces of short necks

The stabilised multi-diagram of a short neck over a marked multi-diagram is that of a marked surface
of one model: the disc of the neck is stretched before it is sewn.  The short necks for each two of
the families are short necks read on this surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_readSurface`: the surface.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The identity of the torus is continued by the identity. -/
theorem extendTorusDiffeomorph_eq_self {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {c : BoundaryCoordinates S 1}
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (h : ∀ y, σ y = y)
    (hc : (c.coord 0).target = ball 0 4) (q : ModelSurface c) :
    extendTorusDiffeomorph (fun y _ => h y) hc q = q := by
  rcases mem_oldMap_target_or c q with hq | hq
  · rw [← (oldMap c).right_inv hq, extendTorusDiffeomorph_oldMap _ hc ((oldMap c).map_target hq)]
  · rw [← (newMap c).right_inv hq, extendTorusDiffeomorph_newMap _ hc ((newMap c).map_target hq), h]

variable {D : MultiDiagram 3} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {δ : Fin 3 → Circle → AngleTorus}
  (hδ : IsTorusSystem δ) {Z : MarkedSurface D.Surface}
  {ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  (hψ : IsOrientationPreservingOn ψ univ) (hfix : ∀ x ∈ circleUnion D ∪ range D.w, ψ x = x)
  {N' N₁ : MultiPlace (markedMulti D Z)}
  (hN : IsMatched N.coord N'.coord (markedThrough ⟨D.Surface, ψ, hψ⟩ Z).map)
  {c' : BoundaryCoordinates Z.Carrier 1} {r l : ℝ} (hr : IsShrunkCoordinate N₁.coord N'.coord r)
  (hc₁ : IsShrunkCoordinate c' N₁.coord l) (hl : l ≤ 1 / 2)

include hfix hN hr hl in
/-- **The surface of a short neck** over the marked multi-diagram, where `ψ` changes the marking off
the circles and the basepoints. -/
theorem exists_readSurface : ∃ X : MarkedSurface (N.model hc hδ).Surface,
    markedMulti (N.model hc hδ) X = N₁.model hc₁ hδ ∧
    (∀ i j x p hp, HEq (overGenerator hc₁.target (disjoint_source_of_shrunk hc₁ N₁.disjoint) hδ
        (i := i) (j := j) (markedPoint D Z i j x) (p := p) hp).1
      (markedPoint (N.model hc hδ) X i j (overGenerator hc.target
        (disjoint_source_of_shrunk hc N.disjoint) hδ x hp)).1) ∧
    ∀ {i j : Fin 3} (hij : i ≠ j) {Δ : MultiAnalyticData D}
      {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
      (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
      {A : AnalyticData ((markedMulti D Z).pair i j hij)} {P : MarkedPath (M := D) Z}
      {U : Set AngleTorus} {K : ℝ≥0} {S : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {b : ℝ}
      {A' : AnalyticData ((N₁.pair hij).model hc₁)}
      {Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface c') (D.d + 1))},
      IsShortNeck (N₁.pair hij) hc₁ A P U K b S
        (torusMarking (D := (markedMulti D Z).pair i j hij) hc₁.target hσ) A' Q → l ≤ b →
      A.nearDiagonal = (markedData (markedThrough ⟨D.Surface, ψ, hψ⟩ Z)
        (Δ.pairData i j hij)).nearDiagonal →
      A.metric = (markedData (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) (Δ.pairData i j hij)).metric →
      ∀ Q' : MarkedPath (M := N.model hc hδ) X, HEq Q' Q →
        IsMultiNeck N hc hδ hij Δ (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) P U K r S b hσ X
          Q' := by
  have hrl : 0 < r * l := mul_pos hr.pos hc₁.pos
  have hrl' : r * l ≤ l := mul_le_of_le_one_left hc₁.pos.le hr.le_one
  obtain ⟨t, ht, e⟩ : ∃ t, 0 ≤ t ∧ Real.exp (-t) / 2 = r * l :=
    ⟨-Real.log (2 * (r * l)), neg_nonneg.2 (Real.log_nonpos (by positivity) (by linarith)), by
      rw [neg_neg, Real.exp_log (by positivity)]
      ring⟩
  have hc' : IsShrunkCoordinate c' N'.coord (Real.exp (-t) / 2) :=
    e ▸ isShrunkCoordinate_trans hr hc₁
  have hs := (exists_stretchFlow N.coord N.target (a := 2) (b := 3) two_pos (by norm_num)
    (by norm_num)).choose_spec.choose_spec
  let Y : MarkedSurface D.Surface := stretchedSurface N.coord N.target ⟨D.Surface, ψ, hψ⟩ t
  have hfix' : ∀ x ∈ circleUnion D ∪ range D.w, Y.map x = x := fun x hx =>
    (congrArg ψ (hs.2.2.1 t x (.inl fun h => disjoint_left.1 N.disjoint h hx))).trans (hfix x hx)
  have h := IsMatched.stretched (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) hN hc ht hc'
  refine ⟨sewnMarking (stretchedSurface N.coord N.target (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) t) h,
    markedMulti_sewnMarking hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ
      Y.isOrientationPreservingOn hfix' h (disjoint_source_of_shrunk hc₁ N₁.disjoint),
    fun i j x p hp => heq_of_eq (markedPoint_overGenerator hc.target
      (disjoint_source_of_shrunk hc N.disjoint) hδ Y.isOrientationPreservingOn hfix' h
        (disjoint_source_of_shrunk hc₁ N₁.disjoint) x hp).symm, ?_⟩
  intro i j hij Δ σ hσ A P U K S b A' Q hQ hb hV hg Q' hQ'
  obtain rfl := eq_of_heq hQ'
  have key := hQ.isMultiNeck N hc hδ hij hψ hfix hN ht hc' hr hc₁ hσ (ρ := .refl _ _ _)
    (fun _ _ => rfl) hσ (fun _ => rfl) (e.le.trans (hrl'.trans hb)) hV hg
  exact key.of_eq (markedSurface_ext _ _ fun q =>
    extendTorusDiffeomorph_eq_self (σ := .refl _ _ _) (fun _ => rfl) hc₁.target _) HEq.rfl

end FurtherProofs.FloerNaturality

end
