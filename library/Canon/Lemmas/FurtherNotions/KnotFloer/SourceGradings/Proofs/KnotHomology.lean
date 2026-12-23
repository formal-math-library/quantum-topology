/-
The hat knot Floer homology of a knot is graded by absolute degrees and relative Spin^c structures.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.OneComponent
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.Existence
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LinkHomology
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionSystem
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.HatHomology

/-!
# The gradings of the hat knot Floer homology of a knot

The hat knot Floer homology of a knot of the three-sphere is read on every marked diagram of the
knot with a zero surgery, with the gradings of the source: the Maslov grading of a generator is its
absolute degree, and its Alexander grading is half the value of the first Chern class of its
relative `Spin^c` structure on the capped Seifert surface.

## Main results

* `FurtherNotions.KnotFloer.isHatHomology_iff_nonempty_supportedHomology`: the homology of the source.
* `FurtherNotions.KnotFloer.isLinkHatHomology_iff_isHatHomology`: the homology of a knot is that of a
  link with one component.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Manifold3 FurtherNotions.LinkKnotFloer

noncomputable section

namespace FurtherNotions.KnotFloer

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀] [CompactSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀} {deg : DegreeFamily}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {D₀ : AnalyticDiagram o₀}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface} {P : Y₀ → ℤ} {R : Type} [CommRing R]
  (hdeg : IsAbsoluteGrading deg) (hA₀ : D₀.IsAdmissible) (hD : IsHatHomology.IsDiagramOf D z K)
  (hZ : IsZeroSurgery D z c D₀ e P) (or : D.Orientations)

include hdeg hA₀ hD hZ in
/-- The gradings of the knot-filtered complex are those of the source. -/
theorem holdsForGenericPath_hasSourceGrading : D.HoldsForGenericPath fun J => ∃ M A δ C F,
    IsKnotFilteredComplex (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J K M A δ C F ∧
      ∀ x, HasSourceGrading deg D z c D₀ e P (M x) (A x) x := by
  obtain ⟨i, -⟩ := hZ.isZeroSurgeryTriple
  have hd := Fin.pos i
  have hA := (ComparisonTheorems.HatHomology.exists_isBigraded hd hD).1
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨T⟩ := Grid.nonempty_signAssignment n
  choose u hu using G.comp_surjective
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (ComparisonTheorems.HatHomology.holdsForGenericPath_isKnotFilteredComplex hd hG T ⟨u, hu⟩ hD or)
    (holdsForGenericPath_isGrading_iff_source hdeg .knot hA hA₀ hD hZ)) ?_
  rintro J ⟨⟨M, A, δ, C, F, hC, hMA, -⟩, h⟩
  exact ⟨M, A, δ, C, F, hC, fun x => by simpa using (h M A).1 hMA x⟩

include hdeg hA₀ hD hZ in
/-- **The hat knot Floer homology of a knot, graded by absolute degrees and relative** `Spin^c`
**structures.**  On a marked diagram of `K` let `S m s` be the set of the generators with absolute
degree `m` for which the first Chern class of the relative `Spin^c` structure has the value `2 s` on
the capped Seifert surface.  Then `H` is the hat knot Floer homology of `K` exactly when each
`H m s` is the homology at `S m s` of the disks that avoid both basepoints. -/
theorem isHatHomology_iff_nonempty_supportedHomology {S : ℤ → ℤ → Set D.Generator}
    (hS : ∀ m s x, x ∈ S m s ↔ deg D x = m ∧ ∃ t, HasRelativeClass D z c D₀ e x t ∧
      HasChernPairing o₀ D₀.lowerBody D₀.upperBody (fun i => D₀.inclusion ∘ D₀.lower i)
        (fun i => D₀.inclusion ∘ D₀.upper i) P t (2 * s)) :
    D.HoldsForGenericPath fun J => ∀ H : ℤ → ℤ → ModuleCat.{0} R, IsHatHomology R K H ↔
      ∀ m s, Nonempty (H m s ≃ₗ[R] Finsupp.supportedHomology (bothDifferential R or J z)
        (S m s) (S (m + 1) s)) := by
  obtain ⟨H₀, h₀⟩ := exists_isHatHomology R K
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (h₀.2 D z hD or) (holdsForGenericPath_hasSourceGrading hdeg hA₀ hD hZ)) ?_
  rintro J ⟨⟨-, hread⟩, M, A, δ, C, F, hC, hx⟩ H
  have hset : ∀ m s, {x | M x = m ∧ A x = s} = S m s := fun m s => Set.ext fun x => by
    obtain ⟨-, hM, t, ht, hc⟩ := hx x
    rw [hS, hM, Int.cast_inj]
    refine and_congr_right fun _ => ⟨fun h => ⟨t, ht, h ▸ hc⟩, fun ⟨t', ht', hc'⟩ => ?_⟩
    obtain rfl := ht'.unique hZ ht
    have := SpinAdmissible.hasChernPairing_unique D₀.isDiagram.isPointed hc hc'
    omega
  have key : ∀ m s, Nonempty (H₀ m s ≃ₗ[R] Finsupp.supportedHomology (bothDifferential R or J z)
      (S m s) (S (m + 1) s)) := fun m s => by
    have := hread M A δ C F hC m s
    rw [← hset, ← hset]
    exact this
  exact ⟨fun h m s => (h.nonempty_linearEquiv h₀ m s).elim fun f => (key m s).map f.trans,
    fun h => ComparisonTheorems.HatHomology.isHatHomology_of_linearEquiv h₀ fun m s =>
      (h m s).elim fun f => (key m s).map fun g => f.trans g.symm⟩

/-- **The homology of a knot is that of a link with one component.** -/
theorem isLinkHatHomology_iff_isHatHomology {H : ℚ → ℤ → ModuleCat.{0} R} :
    IsLinkHatHomology R K H ↔ IsHatHomology R K (fun m s => H m s) ∧
      ∀ (d : ℚ) (s : ℤ), (∀ m : ℤ, d ≠ m) → Subsingleton (H d s) := by
  obtain ⟨deg, hdeg⟩ := FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading
  have hK : IsKnotification (Manifold.sphereOrientation 3) K (Manifold.sphereOrientation 3) K :=
    .knot
  obtain ⟨D, z, Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hA, hA₀, hD, hZ⟩ := exists_isZeroSurgery hK
  obtain ⟨i, -⟩ := hZ.isZeroSurgeryTriple
  obtain ⟨or, hor⟩ := exists_orientations_free hK (Fin.pos i) hA hD
  obtain ⟨-, M, A, -, -, -, -, hx⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (holdsForGenericPath_hasSourceGrading hdeg hA₀ hD hZ)
  let S : ℚ → ℤ → Set D.Generator := fun q i => {x | HasSourceGrading deg D z c D₀ e P q i x}
  obtain ⟨J, h₁, h₂⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and
      (isLinkHatHomology_iff_nonempty_supportedHomology (R := R) hdeg hK hA hA₀ hD hZ or hor
        (S := S) fun q i x => Iff.rfl)
      (isHatHomology_iff_nonempty_supportedHomology (R := R) hdeg hA₀ hD hZ or
        (S := fun m s => S m s) fun m s x => and_iff_right (hx x).1))
  have hS : ∀ (q : ℚ) i, (∀ m : ℤ, q ≠ m) → S q i = ∅ := fun q i hq =>
    eq_empty_of_forall_notMem fun x (h : HasSourceGrading deg D z c D₀ e P q i x) =>
      hq (M x) (h.2.1.symm.trans (hx x).2.1)
  have hsub : ∀ (q : ℚ) i, (∀ m : ℤ, q ≠ m) → Subsingleton (Finsupp.supportedHomology
      (bothDifferential R or J z) (S q i) (S (q + 1) i)) := fun q i hq =>
    ComparisonTheorems.HatHomology.subsingleton_supportedHomology_of_eq_empty _ (hS q i hq) _
  rw [h₁, h₂]
  refine ⟨fun h => ⟨fun m s => ?_, fun d s hd => ?_⟩, fun ⟨h, h'⟩ q i => ?_⟩
  · rw [Int.cast_add, Int.cast_one]
    exact h m s
  · have := hsub d s hd
    exact (h d s).some.toEquiv.subsingleton
  · by_cases hq : ∀ m : ℤ, q ≠ m
    · have := hsub q i hq
      have := h' q i hq
      exact ⟨0⟩
    · push Not at hq
      obtain ⟨m, rfl⟩ := hq
      have := h m i
      rwa [Int.cast_add, Int.cast_one] at this

end FurtherNotions.KnotFloer

end
