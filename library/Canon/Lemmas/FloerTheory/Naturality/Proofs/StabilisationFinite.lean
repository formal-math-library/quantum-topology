/-
The discs of one level of a vertex are finite for a strongly admissible structure.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels

/-!
# Discs of one level at a vertex

A generic path is a regular path of the pointed diagram.  For a strongly admissible `Spin^c`
structure two generators of the structure have finitely many discs of index one at each
multiplicity (Ozsváth and Szabó, Lemma 4.14), as is clear in genus zero.

## Main results

* `FloerTheory.NaturalityStabilisation.finite_levelDisc`: the finiteness.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.NaturalityStabilisation

/-- **Finitely many discs at each level** between generators of a strongly admissible structure. -/
theorem finite_levelDisc {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hadm : D.IsAdmissibleFor Flavour.minus s)
    {J : D.StructurePath} (hJ : J ∈ FloerAnalysis.GenericPaths D) (x y : D.spinGenerators s)
    (n : ℤ) : Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n) := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := h0 ▸ Fin.isEmpty'
    have : Subsingleton (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) :=
      SymmetricProductSpace.mk_surjective.subsingleton
    have : Subsingleton C(Metric.closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface (D.genus + 1 - 1)) :=
      ⟨fun u v => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
    have : Subsingleton (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1.1 y.1.1) := ⟨fun φ ψ => by
      obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
      obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep ψ
      obtain rfl : u = v := Subsingleton.elim u v
      rfl⟩
    have : Finite (Set C(Metric.closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface (D.genus + 1 - 1))) := inferInstance
    have : Finite (Degeneration.Disc D.lower D.upper J x.1 y.1) := by
      refine Finite.of_injective (β := WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1 ×
        Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1)))
        (fun t => (t.1.1, t.2.1)) ?_
      rintro ⟨⟨φ, h⟩, O, hO⟩ ⟨⟨ψ, h'⟩, O', hO'⟩ e
      cases e
      rfl
    exact Subtype.finite
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hr := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
    obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
    exact (data D hd).finite_levelDisc (p := 3) (by norm_num) ENNReal.ofNat_ne_top hr.1 hr.2 rfl
      (0 : Fin 1) hw (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hd := hd)
        (hadm.1 (by show (-1 : ℤ) < 0; norm_num))
        (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s)))).hasDomainAntichain
      x.2 y.2 n

end FloerTheory.NaturalityStabilisation

end
