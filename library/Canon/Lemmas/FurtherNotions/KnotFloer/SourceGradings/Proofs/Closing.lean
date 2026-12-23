/-
The hat knot Floer homology of a link is that of the source.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.JoinExists
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.Existence
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LinkHomology
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionSystem

/-!
# The hat knot Floer homology of a link, as in the source

The hat knot Floer homology of a link `L` of the three-sphere is the homology of a marked diagram of
the knot `κ(L)`, graded by absolute degrees and relative `Spin^c` structures.

## Main results

* `FurtherNotions.KnotFloer.isLinkHatHomology_iff_exists_diagram`: the homology of the source.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **The hat knot Floer homology of a link is that of the source**, for every link and every ring.
The bigraded module `H` is the hat knot Floer homology of `L` exactly when there are

* the knot `K = κ(L)` in `Y`, an admissible marked diagram `D` of it with basepoints `w` and `z`,
  and an admissible diagram `D₀` of the zero surgery `Y₀(K)`;
* the set `S q i` of the generators of `D` in torsion `Spin^c` structures with absolute degree `q`
  for which the first Chern class of the relative `Spin^c` structure has the value `2 i` on the
  capped Seifert surface `P`;
* a system of orientations for which the homology of `Y` in torsion structures is free,

such that for a generic path each `H q i` is the homology at `S q i` of the disks that avoid `w`
and `z`. -/
theorem isLinkHatHomology_iff_exists_diagram {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {R : Type}
    [CommRing R] {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {H : ℚ → ℤ → ModuleCat.{0} R} :
    IsLinkHatHomology R L H ↔
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y)
        (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (D : AnalyticDiagram o)
        (z : D.Surface) (or : D.Orientations) (S : ℚ → ℤ → Set D.Generator)
        (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀) (_ : CompactSpace Y₀)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀) (_ : IsManifold (𝓡 3) ∞ Y₀)
        (o₀ : Manifold.Orientation (𝓡 3) Y₀) (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
        (D₀ : AnalyticDiagram o₀) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ),
        IsKnotification o K (Manifold.sphereOrientation 3) L ∧ D.IsAdmissible ∧
        IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
          (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
          (fun _ => D.inclusion z) K ∧
        D₀.IsAdmissible ∧ IsZeroSurgery D z c D₀ e P ∧
        (∀ q i x, x ∈ S q i ↔
          (∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) ∧ deg D x = q ∧
            ∃ s, HasRelativeClass D z c D₀ e x s ∧ HasChernPairing o₀ D₀.lowerBody D₀.upperBody
              (fun i => D₀.inclusion ∘ D₀.lower i) (fun i => D₀.inclusion ∘ D₀.upper i) P s
              (2 * i)) ∧
        D.HoldsForGenericPath fun J =>
          (∀ t, HasTorsionChernClass o t →
            Module.Free ℤ (D.integralHomology or J .hat (D.spinGenerators t))) ∧
          ∀ q i, Nonempty (H q i ≃ₗ[R] Finsupp.supportedHomology
            (LinkKnotFloer.bothDifferential R or J z) (S q i) (S (q + 1) i)) := by
  constructor
  · intro h
    obtain ⟨Y, _, _, _, _, _, o, K, hK⟩ := exists_isKnotification (Manifold.sphereOrientation 3) L
    obtain ⟨D, z, Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hA, hA₀, hD, hZ⟩ := exists_isZeroSurgery hK
    obtain ⟨i, -⟩ := hZ.isZeroSurgeryTriple
    obtain ⟨or, hor⟩ := exists_orientations_free hK (Fin.pos i) hA hD
    refine ⟨Y, _, ‹_›, ‹_›, _, ‹_›, o, K, D, z, or, _, Y₀, _, ‹_›, ‹_›, _, ‹_›, o₀, c, D₀, e, P, hK,
      hA, hD, hA₀, hZ, fun q i x => Iff.rfl, ?_⟩
    exact AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and hor
      (isLinkHatHomology_iff_nonempty_supportedHomology (R := R) hdeg hK hA hA₀ hD hZ or hor
        fun q i x => Iff.rfl)) fun J ⟨h₁, h₂⟩ => ⟨h₁, (h₂ H).1 h⟩
  · rintro ⟨Y, _, _, _, _, _, o, K, D, z, or, S, Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hK, hA, hD,
      hA₀, hZ, hS, h⟩
    obtain ⟨J, h₁, h₂⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and h
        (isLinkHatHomology_iff_nonempty_supportedHomology (R := R) hdeg hK hA hA₀ hD hZ or
          (AnalyticDiagram.holdsForGenericPath_mono h fun J h => h.1) hS))
    exact (h₂ H).2 h₁.2

end FurtherNotions.KnotFloer

end
