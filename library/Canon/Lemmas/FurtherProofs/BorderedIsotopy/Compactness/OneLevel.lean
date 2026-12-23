/-
Limits of twisted curves with one level.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LevelChords

/-!
# One level

With one level, that of the moving part of the twist, the maps themselves converge to the
tautological map of its curve, which runs from `x` to `y` in the class; if it has no defect it is a
tautological map of an embedded twisted curve of the class with its chords.

## Main results

* `BorderedFloer.Isotopy.IsLevelSystem.tendsto_of_eq_one`: the convergence.
* `BorderedFloer.Isotopy.LimitLevels.mem_tautMaps_of_one_level`: the limit.
-/

open scoped Manifold Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {x y : H.Generator} {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **Uniform convergence with one level.** -/
theorem IsLevelSystem.tendsto_of_eq_one {M m : ℕ} {i₀ : Fin m}
    {Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus}
    {W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin m → Set ℂ}
    {c : ℕ → Fin m → ℝ} (h : IsLevelSystem H J M e x y w i₀ Q W B c) (hm : m = 1)
    (he : Continuous e) (he' : Function.Injective e)
    {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hW : ∀ p ∈ closedStrip, stripForm wW p = W i₀ p) : Tendsto w atTop (𝓝 wW) := by
  subst hm
  obtain rfl := Subsingleton.elim i₀ 0
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  have key := FloerAnalysis.IsChainLimit.tendsto_translate
    (he.isClosedEmbedding he').isEmbedding.isInducing (p := e ∘ Q) (v := fun _ => wW) (u := w)
    (c := c)
    ⟨h.chain.gap, fun i R ε hε => (h.chain.tendsto i R ε hε).mono fun n hn z hz => by
        rw [Subsingleton.elim i 0] at *
        rw [hW z ⟨hz.1, mem_univ _⟩]
        exact hn z hz,
      fun i ε hε => (h.chain.end_bot i ε hε).imp fun R hR z hz => by
        rw [Subsingleton.elim i 0] at *
        rw [hW z ⟨hz.1, mem_univ _⟩]
        exact hR z hz,
      fun i ε hε => (h.chain.end_top i ε hε).imp fun R hR z hz => by
        rw [Subsingleton.elim i 0] at *
        rw [hW z ⟨hz.1, mem_univ _⟩]
        exact hR z hz,
      h.chain.neck⟩
  refine key.congr fun n => ?_
  rw [h.fixed, translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]

namespace LimitLevels

variable {V : H.Surface → ℂ} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **One level.**  Without defect its map is a tautological map of the class with the chords of
the level; its weight is the index of the class with these chords. -/
theorem mem_tautMaps_of_one_level (D : LimitLevels H J V x y n ρs e w) (hm : D.m = 1)
    (hδ : D.δ D.i₀ = 0) :
    D.wl D.i₀ ∈ tautMaps H J x y n (D.ρl D.i₀) ∧
      H.embeddedIndex x y n (D.ρl D.i₀) =
        levelWeight H.1 V (D.z D.i₀.castSucc) (D.z D.i₀.succ) (D.nl D.i₀) (D.ρl D.i₀)
          (D.Pml D.i₀) (D.Ppl D.i₀) (D.vl D.i₀) := by
  have hone : ∀ i i' : Fin D.m, i = i' := fun i i' => Fin.ext (by omega)
  have hz : D.z D.i₀.castSucc = x :=
    (congrArg D.z (Fin.ext (by simp; omega) : D.i₀.castSucc = 0)).trans D.z_zero
  have hz' : D.z D.i₀.succ = y :=
    (congrArg D.z (Fin.ext (by simp; omega) : D.i₀.succ = Fin.last D.m)).trans D.z_last
  have hsum : EqOn n (D.nl D.i₀) (H.alphaSet ∪ H.betaSet)ᶜ := fun a ha => by
    rw [D.eqOn_sum ha, Finset.sum_apply, Finset.sum_eq_single_of_mem D.i₀ (Finset.mem_univ _)
      fun i' _ hne => absurd (hone i' D.i₀) hne]
  constructor
  · have h := D.mem_tautMaps_level (compare_eq_iff_eq.2 rfl) hδ
    rw [hz, hz'] at h
    exact ⟨fun a ha => by rw [hsum ha]; exact h.1 a ha, h.2⟩
  · rw [embeddedIndex_congr hsum]
    have h := D.index_level D.i₀ hδ
    rwa [hz, hz'] at h ⊢

end LimitLevels

end BorderedFloer.Isotopy

end
