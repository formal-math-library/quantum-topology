/-
The classes of twisted curves, of static ones and of curves of the diagram.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveCorners
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.EndsParity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.EastDomain
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Translate

/-!
# The classes of twisted curves

The class of a twisted curve is a domain with its corners and chords, and it is determined by the
curve up to its values on the curves of the diagram.  The same holds for static curves up to
translation, and for the curves of the diagram itself.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.isChordDomain`: classes are domains with corners and chords.
* `BorderedFloer.Isotopy.isClassFamily_tautMaps`, `BorderedFloer.Isotopy.isClassFamily_lowerOrbits`,
  `BorderedFloer.isClassFamily_moduliSpace`: the three families.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The chords of a curve go up. -/
theorem lt_of_mem_chords {H : AnalyticBorderedDiagram Z} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
        ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2) :
    ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2 := fun ρ hρ c hc => by
  obtain ⟨t, lab, -, hlab, hch⟩ := h
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hρ
  obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨m, hm⟩ : Fin ρs.length), c) ∈ _ from hc)
  have := (hch q).2.1
  rwa [hq] at this

/-- The curves of a diagram are a class family. -/
theorem isClassFamily_moduliSpace {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily}
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    IsClassFamily H (H.imageModuliSpace J) where
  isChordDomain {x y n ρs o} ho := by
    obtain ⟨C, ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, -⟩, -⟩ := ho
    have hp := Boundedness.isPositiveDomain_of_isCurve hc hJ hn
    exact {
      eq_on_regions := hp.eq_on_regions
      lt_of_mem := lt_of_mem_chords hc.chords
      eq_chordCount := fun s hs t ht hoff =>
        EastInfinity.domain_eq_chordCount hc hV (fun s hs a ha w => (hJ.2 s hs).2 a ha w) hn hs ht
          hoff
      corners := hp.corners }
  eqOn h h' := eqOn_of_mem_moduliSpace h h'
  congr {x y n n' ρs o} h e := by
    obtain ⟨C, ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, -⟩, -⟩ := id h
    exact moduliSpace_congr (fun a ha b hb => by
      rw [← e ha, ← e (connectedComponentIn_subset _ _ hb), hn.1 a ha b hb]) e h

namespace Isotopy

variable {H : TwistedDiagram Z} {J : H.StructureFamily} {V : Set H.Surface}

/-- **The class of a twisted curve** is a domain with its corners and chords. -/
theorem IsSimpleCurve.isChordDomain {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hn : H.IsDomain Pm Pp u v n) : IsChordDomain H.toAnalyticBorderedDiagram x y n ρs where
  eq_on_regions _ ha _ hb := Adjunction.domain_eq_of_mem h hn ha hb
  lt_of_mem := lt_of_mem_chords h.chords
  eq_chordCount _ hs _ ht hoff :=
    EastInfinity.domain_eq_chordCount_of_isSimpleCurve h hV hJ hn hs ht hoff
  corners := h.hasCornerJumps hn

/-- Classes with embedded curves are domains with corners and chords. -/
theorem isChordDomain_of_mem_tautMaps (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {x y : H.Generator} {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {w} (hw : w ∈ tautMaps H J x y n ρs) : IsChordDomain H.toAnalyticBorderedDiagram x y n ρs := by
  obtain ⟨hn, X, _, _, Pm, Pp, E, u, v, h, ht⟩ := hw
  exact (isSimpleCurve_of_isCurve h).isChordDomain hV hJ ⟨w, ht, hn⟩

/-- The tautological maps of twisted curves are a class family. -/
theorem isClassFamily_tautMaps (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    IsClassFamily H.toAnalyticBorderedDiagram (tautMaps H J) where
  isChordDomain h := isChordDomain_of_mem_tautMaps hV hJ h
  eqOn h h' a ha := (h.1 a ha).unique (h'.1 a ha)
  congr h e := ⟨fun a ha => e ha ▸ h.1 a ha, h.2⟩

/-- The static curves below up to translation are a class family. -/
theorem isClassFamily_lowerOrbits (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    IsClassFamily H.toAnalyticBorderedDiagram (H.lowerOrbits J) where
  isChordDomain {x y n ρs o} h := by
    obtain ⟨w, hw, -⟩ := h
    exact isChordDomain_of_mem_tautMaps (H := H.bot) hV hJ hw
  eqOn {x y n n' ρs o} h h' a ha := by
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨w', hw', e⟩ := h'
    obtain ⟨τ, rfl⟩ : w' ∈ range fun τ => translate τ w := by
      rw [← show _ = range fun τ => translate τ w from e]
      exact ⟨0, by
        simp only
        rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id]⟩
    obtain ⟨-, X, _, _, Pm, Pp, E, u, v, hc, ht⟩ := id hw
    refine HasWindingAt.unique (hasWindingAt_translate (hw.1 a ha) (fun z hz => ?_) τ) (hw'.1 a ha)
    exact Adjunction.notMem_points_sphere (isSimpleCurve_of_isCurve hc) ht ha hz
  congr {x y n n' ρs o} h e := by
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨w, (isClassFamily_tautMaps (H := H.bot) hV hJ).congr hw e, rfl⟩

end Isotopy

end BorderedFloer
