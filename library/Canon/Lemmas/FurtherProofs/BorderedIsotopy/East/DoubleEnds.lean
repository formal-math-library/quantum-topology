/-
The ends of twisted curves at joins and odd shuffles at a generic structure.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.AngularExists
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Genericity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.MovingEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleEndNear
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.RegularModel

/-!
# The ends of twisted curves at joins and odd shuffles

At a structure at which the kernels at the maps of index zero vanish, as at a generic one, every
join end and every odd shuffle end of a space of index one is one end of its maps with their clock:
in the model at its curve the equation is regular and the nearby maps with the chords of the space
are glued curves.

## Main results

* `BorderedFloer.Isotopy.exists_isEndAt_of_weakSplit`: the end at a curve with a weak splitting or
  shuffle in the place of a set of chords.
* `BorderedFloer.Isotopy.TwistedDiagram.IsRegularStructure.exists_isEndAt_of_join_or_shuffle`:
  **the two kinds of ends**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
  {τ : Finset (Fin (4 * k) × Fin (4 * k))}
  {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end at a weak splitting or shuffle.**  A map of index zero with the chords `ρs.set l τ`,
`ρs` of index one, at which the kernels vanish is one end of the maps with the chords `ρs`. -/
theorem exists_isEndAt_of_weakSplit (hH : H.IsBirth) (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    (hVc : closure V ⊆ H.endChart.source) (K : H.structuresSplitOver V) {hl : l < ρs.length}
    (hτ : IsWeakSplitting (ρs[l]'hl) τ ∨ IsWeakShuffle (ρs[l]'hl) τ)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty) (hindex : H.embeddedIndex x y n (ρs.set l τ) = 0)
    (hone : H.embeddedIndex x y n ρs = 1)
    (hchart : ∀ w : tautMaps H (K.1 : H.StructureFamily) x y n ρs,
      ∃ Θ : OpenPartialHomeomorph (tautMaps H (K.1 : H.StructureFamily) x y n ρs) ℝ, w ∈ Θ.source)
    (hv₀ : v₀ ∈ tautMaps H (K.1 : H.StructureFamily) x y n (ρs.set l τ)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hmv : 0 < H.genus → MovesByTranslation (fun K : H.structuresSplitOver V =>
      tautMaps H (K.1 : H.StructureFamily) x y n (ρs.set l τ)) {0} p K v₀) :
    ∃ N L, Orbits.IsEndAt (M := Orbits.timed (tautMaps H (K.1 : H.StructureFamily) x y n ρs))
      (v₀.prodMk Orbits.clock) N L := by
  obtain ⟨hwind, X, _, _, Pm, Pp, E, u, v, hc, hw⟩ := hv₀
  have := hc.source.1
  have := hc.source.2
  have hs := isSimpleCurve_of_isCurve hc
  have hn : H.IsDomain Pm Pp u v n := ⟨v₀, hw, hwind⟩
  obtain ⟨t₁, lab, -, hlab, hch⟩ := hc.chords
  obtain ⟨e, he⟩ := hc.nonempty_chords _ (List.getElem_mem (n := l)
    (show l < (ρs.set l τ).length by rwa [List.length_set]))
  obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨l, by rwa [List.length_set]⟩ : Fin _), e) ∈
    {e : Fin (ρs.set l τ).length × _ | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]} from he)
  have hg : 0 < H.genus := by
    obtain ⟨hfin, hline, -⟩ := hs.fibre_bounds
    rw [← hline (1 + t₁ (lab q).1 * Complex.I) (.inr (by simp)), ncard_pos (hfin _ (by simp)).1]
    exact ⟨q, fun hP => disjoint_left.1 hc.punctures.2.2.2 hP q.2, (hch q).1⟩
  obtain ⟨Va, hVa⟩ := exists_isAngularField hH
  refine (exists_regularModel K (hVo.mem_nhds hpV) hVc (nonempty_flatSystem (H := H.1)).some hVa hg
    hc hn hw (d := 0) (by simpa using hindex) (.inl ⟨rfl, rfl⟩) hp hp' (hmv hg)).elim fun _ h =>
    (h.2 1 one_pos).elim fun ι h => h.elim fun _ h => h.elim fun M h => h.elim fun t h =>
    h.elim fun δ h => h.elim fun ξ h => h.elim fun hK h => ?_
  obtain ⟨-, -, ht, hcen, hsep, hE, hord, h⟩ := h
  obtain ⟨-, -, hδ, hcurve, -, -, h⟩ := h
  obtain ⟨hread, hKeq, -, hzero, hsurj, hrank, h⟩ := h
  obtain ⟨hclose, hfib, hF, -⟩ := h
  obtain ⟨η₀, hη₀, hclose⟩ := hclose
  exact M.exists_isEndAt_double hH hs.isStripMap rfl hVo hpV hVa hτ hρs hchart hc hn hw
    (by rw [hindex, hone, zero_add]) hord ht hcen hE hsep hp hp' hδ (half_lt_self hδ.pos) hread
    hcurve hfib (half_pos hδ.pos) hη₀ hclose hK hKeq hzero
    ⟨LinearMap.ker_eq_bot.1 (Submodule.rank_eq_zero.1 (by simpa using hrank)), hsurj⟩ hF

/-- **Join ends and odd shuffle ends are ends** at a structure regular for twisted curves. -/
theorem TwistedDiagram.IsRegularStructure.exists_isEndAt_of_join_or_shuffle
    {K : H.structuresSplitOver V} (hK : H.IsRegularStructure p K 0 {0}) (hH : H.IsBirth)
    (hVo : IsOpen V) (hpV : H.puncture ∈ V) (hVc : closure V ⊆ H.endChart.source)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty) (hone : H.embeddedIndex x y n ρs = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hend : (l, τ, v₀) ∈ H.joinEnds (K.1 : H.StructureFamily) x y n ρs ∪
      H.oddShuffleEnds (K.1 : H.StructureFamily) x y n ρs) :
    ∃ N L, Orbits.IsEndAt (M := Orbits.timed (tautMaps H (K.1 : H.StructureFamily) x y n ρs))
      (v₀.prodMk Orbits.clock) N L := by
  obtain ⟨hl, hτ, hindex, hv₀⟩ : ∃ hl : l < ρs.length,
      (IsWeakSplitting (ρs[l]'hl) τ ∨ IsWeakShuffle (ρs[l]'hl) τ) ∧
        H.embeddedIndex x y n (ρs.set l τ) = 0 ∧
          v₀ ∈ tautMaps H (K.1 : H.StructureFamily) x y n (ρs.set l τ) := by
    obtain ⟨hl, hτ, h⟩ | ⟨hl, hτ, h⟩ := hend
    exacts [⟨hl, .inl hτ, h⟩, ⟨hl, .inr hτ, h⟩]
  refine exists_isEndAt_of_weakSplit hH hVo hpV hVc K hτ hρs hindex hone (fun w => ?_) hv₀ hp hp'
    fun hg => hK.movesByTranslation hg x y n _ (by simpa using hindex) v₀ hv₀
  obtain ⟨Θ, hΘ⟩ := hK.exists_chart x y n ρs 1 (.inr rfl) (by exact_mod_cast hone) w
  exact ⟨Θ.trans (EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hΘ⟩

end BorderedFloer.Isotopy
