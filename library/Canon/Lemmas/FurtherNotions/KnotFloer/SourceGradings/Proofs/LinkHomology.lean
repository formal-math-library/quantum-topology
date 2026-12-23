/-
The hat knot Floer homology of a link is graded by absolute degrees and relative Spin^c structures.
-/
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.EveryDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.SourceDegree
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionGroups

/-!
# The gradings of the hat knot Floer homology of a link

The hat knot Floer homology of a link `L` is read on every admissible marked diagram of the knot
`κ(L)`, with the gradings of the source: the Maslov grading of a generator is its absolute degree,
and its Alexander grading is half the value of the first Chern class of its relative `Spin^c`
structure on the capped Seifert surface.

## Main results

* `FurtherNotions.KnotFloer.isLinkHatHomology_iff_nonempty_supportedHomology`: the homology of the
  source.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Manifold3 FloerTheory.AbsoluteGrading
open FurtherNotions.LinkKnotFloer ComparisonTheorems.HatHomology
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀] [CompactSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀} {deg : DegreeFamily}
  {D : AnalyticDiagram o} {z : D.Surface} {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  {D₀ : AnalyticDiagram o₀} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface} {P : Y₀ → ℤ}
  {R : Type} [CommRing R] (hdeg : IsAbsoluteGrading deg)
  (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
  (hA : D.IsAdmissible) (hA₀ : D₀.IsAdmissible)
  (hD : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
    (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
    (fun _ => D.inclusion z) K) (hZ : IsZeroSurgery D z c D₀ e P) (or : D.Orientations)
  (hor : D.HoldsForGenericPath fun J => ∀ t, HasTorsionChernClass o t →
    Module.Free ℤ (D.integralHomology or J .hat (D.spinGenerators t)))

include hdeg hK hA hA₀ hD hZ hor in
/-- **The hat knot Floer homology of a link, graded by absolute degrees and relative** `Spin^c`
**structures.**  On an admissible marked diagram of `κ(L)` let `S q i` be the set of the generators
in torsion `Spin^c` structures with absolute degree `q` for which the first Chern class of the
relative `Spin^c` structure has the value `2 i` on the capped Seifert surface.  Then `H` is the hat
knot Floer homology of `L` exactly when each `H q i` is the homology at `S q i` of the disks that
avoid both basepoints. -/
theorem isLinkHatHomology_iff_nonempty_supportedHomology {S : ℚ → ℤ → Set D.Generator}
    (hS : ∀ q i x, x ∈ S q i ↔ (∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) ∧
      deg D x = q ∧ ∃ s, HasRelativeClass D z c D₀ e x s ∧ HasChernPairing o₀ D₀.lowerBody
        D₀.upperBody (fun i => D₀.inclusion ∘ D₀.lower i) (fun i => D₀.inclusion ∘ D₀.upper i) P s
        (2 * i)) :
    D.HoldsForGenericPath fun J => ∀ H : ℚ → ℤ → ModuleCat.{0} R, IsLinkHatHomology R L H ↔
      ∀ q i, Nonempty (H q i ≃ₗ[R] Finsupp.supportedHomology (bothDifferential R or J z)
        (S q i) (S (q + 1) i)) := by
  obtain ⟨i₀, -⟩ := hZ.isZeroSurgeryTriple
  have hd := Fin.pos i₀
  have hz := mem_offCurves_of_isKnotDiagram hD
  obtain ⟨δ, hδ, htwo, hone⟩ := exists_isMoveDegree
  obtain ⟨t, ht, -⟩ := exists_isGreatest_hasHat hδ hK
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth (Nat.le_add_left 1 m) L
  obtain ⟨s⟩ := Grid.nonempty_signAssignment n
  choose u hu using G.comp_surjective
  obtain ⟨N, hN, hδN, hgr⟩ := exists_torsionPart hG s ⟨u, hu⟩ hδ hK hd hA hD ((ht t).2 rfl) or
    (AnalyticDiagram.holdsForGenericPath_mono hor fun J h => h t ((ht t).2 rfl))
  have hset : ∀ q i, {x | x ∈ N.gens ∧ (N.maslov x + m / 2 : ℚ) = q ∧ N.alexander x = i} = S q i :=
    fun q i => Set.ext fun x => by
      refine .trans ?_ ((hasSourceGrading_iff hdeg hZ hA₀ hK hd hz hδ htwo hone).symm.trans
        (hS q i x).symm)
      simp only [mem_ofPred_eq, ht, exists_eq_left, ← hN]
      refine and_congr_right fun hx => ?_
      obtain ⟨h₁, h₂⟩ := hδN x hx
      rw [h₁, h₂, ← Int.cast_inj (α := ℚ)]
      exact and_congr_right' ⟨fun h => by linarith, fun h => by linarith⟩
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and hgr
    (holdsForGenericPath_isLinkHatHomology_iff R hG s ⟨u, hu⟩ hd hA hz or N)) fun J ⟨h, h'⟩ H =>
      (h' h H).trans (forall_congr' fun q => forall_congr' fun i => ?_)
  rw [hset, hset]

end FurtherNotions.KnotFloer

end
