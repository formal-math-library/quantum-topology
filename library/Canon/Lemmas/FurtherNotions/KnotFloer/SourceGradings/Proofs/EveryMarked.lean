/-
The hat knot Floer homology of a link on every marked diagram.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Marked
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.Existence
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.FrameMap
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LinkHomology
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.MarkedFrame
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.MovedFrame
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionSystem
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.JoinExists

/-!
# The hat knot Floer homology of a link on every marked diagram

The hat knot Floer homology of a link `L` of the three-sphere is the homology of every admissible
marked diagram of the knot `κ(L)`, graded by absolute degrees and relative `Spin^c` structures.

## Main results

* `FurtherNotions.KnotFloer.exists_isZeroSurgery_of_isMarkedDiagram`: every marked diagram has a zero
  surgery.
* `FurtherNotions.KnotFloer.IsZeroSurgery.hasAlexanderGrading_iff`: every zero surgery gives the
  Alexander grading.
* `FurtherNotions.KnotFloer.existsUnique_hasAlexanderGrading`: every generator has one.
* `FurtherNotions.KnotFloer.isLinkHatHomology_iff_forall`: the homology of the source.
* `FurtherNotions.KnotFloer.IsLinkHatHomology.nonempty_linearEquiv`: it is unique up to isomorphism.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis Manifold3 FloerTheory.AbsoluteGrading
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **Every marked diagram of the knot of a link has an admissible zero surgery.** -/
theorem exists_isZeroSurgery_of_isMarkedDiagram {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) {D : AnalyticDiagram o}
    (hA : D.IsAdmissible) {z : D.Surface} (hD : IsMarkedDiagram D z K) :
    ∃ (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀) (_ : CompactSpace Y₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀) (_ : IsManifold (𝓡 3) ∞ Y₀)
      (o₀ : Manifold.Orientation (𝓡 3) Y₀) (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
      (D₀ : AnalyticDiagram o₀) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ),
      D₀.IsAdmissible ∧ IsZeroSurgery D z c D₀ e P := by
  obtain ⟨i, s, ε, hs, hwz⟩ := hD.exists_mark
  obtain ⟨hS, ha, hb, hab⟩ := FloerTheory.GradingAgreement.isAttachingFamily_diagram D
  have := hS.compactSpace
  obtain ⟨u, hu, hu'⟩ := exists_meridianMap hK hA hD.isKnotDiagram hs hwz
  obtain ⟨F, hl, hr, hw, hz⟩ := exists_windingFrame_of_mark hS ha hb hab hs hwz hu fun j => hu' j _
  exact exists_isZeroSurgery_of_mem_region D F hl hr (fun h => disjoint_left.1
    hD.isKnotDiagram.disjoint_basepoints ⟨0, rfl⟩ ⟨0, congrArg D.inclusion h.symm⟩) hw hz hA

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {D : AnalyticDiagram o} {z : D.Surface} {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀} {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  {D₀ : AnalyticDiagram o₀} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface} {P : Y₀ → ℤ}

/-- A diagram of a knot with a zero surgery is marked. -/
theorem IsZeroSurgery.isMarkedDiagram (hZ : IsZeroSurgery D z c D₀ e P)
    (hD : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
      (fun _ => D.inclusion z) K) : IsMarkedDiagram D z K := by
  obtain ⟨i, j, h⟩ := hZ.isZeroSurgeryTriple
  obtain ⟨s, t, m, -, -, hm, hr⟩ := h.crosses
  have hsub : offTriple D.lower D.upper c ⊆ (circleSet D.lower ∪ circleSet D.upper)ᶜ :=
    compl_subset_compl.2 subset_union_left
  obtain ⟨ε, hε⟩ : IsUnit (crossingSign (D.upper i) (c j) s t) := by
    rw [crossingSign]
    rcases hσ : SignType.sign ((starRingEnd ℂ) (velocity (D.upper i) s) * velocity (c j) t).im
      with _ | _ | _
    · obtain ⟨r, hr, -⟩ := hr.exists
      refine (hsub (connectedComponentIn_subset _ _ hr) (Or.inr (mem_iUnion.2 ⟨i, m, ?_⟩))).elim
      rw [crossingSign, hσ]
      simp [besideCurve]
    · exact isUnit_one.neg
    · exact isUnit_one
  refine ⟨hD, i, m, ε, fun h => hm (Or.inl h), hr.mono fun r hr => ?_⟩
  rw [hε]
  exact ⟨connectedComponentIn_mono _ hsub hr.1, connectedComponentIn_mono _ hsub hr.2⟩

/-- **Every zero surgery gives the Alexander grading** of a generator. -/
theorem IsZeroSurgery.hasAlexanderGrading_iff [CompactSpace Y] [CompactSpace Y₀] {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hZ : IsZeroSurgery D z c D₀ e P) (hA₀ : D₀.IsAdmissible)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {x : D.Generator}
    (hx : ∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) {i : ℤ} :
    HasAlexanderGrading D z i x ↔ ∃ s, HasRelativeClass D z c D₀ e x s ∧
      HasChernPairing o₀ D₀.lowerBody D₀.upperBody (fun i => D₀.inclusion ∘ D₀.lower i)
        (fun i => D₀.inclusion ∘ D₀.upper i) P s (2 * i) := by
  refine ⟨?_, fun ⟨s, hs, hc⟩ => ⟨Y₀, _, ‹_›, ‹_›, _, ‹_›, o₀, c, D₀, e, P, s, hA₀, hZ, hs, hc⟩⟩
  rintro ⟨Y₁, _, _, _, _, _, o₁, c₁, D₁, e₁, P₁, s, hA₁, hZ₁, hs, hc⟩
  obtain ⟨δ, hδ, htwo, -⟩ := exists_isMoveDegree
  obtain ⟨j, -⟩ := hZ.isZeroSurgeryTriple
  have hd := Fin.pos j
  obtain ⟨t, ht, hxt⟩ := hx
  have htor := isTorsionAt_of_mem_spinGenerators ht D hd hxt
  exact (exists_hasRelativeClass_iff hZ hA₀ hK hd hz hδ htwo htor i).2
    ((exists_hasRelativeClass_iff hZ₁ hA₁ hK hd hz hδ htwo htor i).1 ⟨s, hs, hc⟩)

/-- **Every generator in a torsion structure has exactly one Alexander grading** on an admissible
marked diagram of the knot of a link. -/
theorem existsUnique_hasAlexanderGrading [CompactSpace Y] {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hA : D.IsAdmissible)
    (hD : IsMarkedDiagram D z K) {x : D.Generator}
    (hx : ∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) :
    ∃! i, HasAlexanderGrading D z i x := by
  obtain ⟨Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hA₀, hZ⟩ :=
    exists_isZeroSurgery_of_isMarkedDiagram hK hA hD
  obtain ⟨j, -⟩ := hZ.isZeroSurgeryTriple
  have hd := Fin.pos j
  have hz := mem_offCurves_of_isKnotDiagram hD.isKnotDiagram
  obtain ⟨δ, hδ, htwo, -⟩ := exists_isMoveDegree
  obtain ⟨t, ht, hxt⟩ := id hx
  obtain ⟨or, hor⟩ := exists_orientations_free hK hd hA hD.isKnotDiagram
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth (Nat.le_add_left 1 m) L
  obtain ⟨s⟩ := Grid.nonempty_signAssignment n
  choose u hu using G.comp_surjective
  obtain ⟨N, hN, hδN, -⟩ := exists_torsionPart hG s ⟨u, hu⟩ hδ hK hd hA hD.isKnotDiagram ht or
    (AnalyticDiagram.holdsForGenericPath_mono hor fun J h => h t ht)
  obtain ⟨h₁, h₂⟩ := hδN x (hN ▸ hxt)
  have key : ∀ i, HasAlexanderGrading D z i x ↔ i = N.alexander x := fun i => by
    rw [hZ.hasAlexanderGrading_iff hA₀ hK hz hx, exists_hasRelativeClass_iff hZ hA₀ hK hd hz hδ htwo
      (isTorsionAt_of_mem_spinGenerators ht D hd hxt), h₁, h₂, ← Int.cast_inj (α := ℚ)]
    constructor <;> intro h <;> linarith
  exact ⟨_, (key _).2 rfl, fun i hi => (key i).1 hi⟩

/-- **The hat knot Floer homology of a link, on every marked diagram.**  The bigraded module `H` is
the hat knot Floer homology of `L` over `R` exactly when for the knot `K = κ(L)` in the connected
sum `Y` of copies of `S² × S¹`, **every** admissible marked diagram of `K` with basepoints `w` and
`z`, every system of orientations for which the homology of `Y` is free, a generic path and all `q`
and `i` the module `H q i` is the homology, at the generators with Maslov grading `q` (the absolute
degree) and Alexander grading `i` (from the relative `Spin^c` structure), of the disks that avoid
`w` and `z`. -/
theorem isLinkHatHomology_iff_forall {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {R : Type}
    [CommRing R] {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {H : ℚ → ℤ → ModuleCat.{0} R} :
    IsLinkHatHomology R L H ↔
      ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (D : AnalyticDiagram o)
        (z : D.Surface) (or : D.Orientations) (S : ℚ → ℤ → Set D.Generator),
        IsKnotification o K (Manifold.sphereOrientation 3) L → D.IsAdmissible →
        IsMarkedDiagram D z K →
        (D.HoldsForGenericPath fun J => ∀ t, HasTorsionChernClass o t →
          Module.Free ℤ (D.integralHomology or J .hat (D.spinGenerators t))) →
        (∀ q i x, x ∈ S q i ↔ (∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) ∧
          deg D x = q ∧ HasAlexanderGrading D z i x) →
        D.HoldsForGenericPath fun J => ∀ q i, Nonempty (H q i ≃ₗ[R] Finsupp.supportedHomology
          (LinkKnotFloer.bothDifferential R or J z) (S q i) (S (q + 1) i)) := by
  constructor
  · intro h Y _ _ _ _ _ o K D z or S hK hA hD hor hS
    obtain ⟨Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hA₀, hZ⟩ :=
      exists_isZeroSurgery_of_isMarkedDiagram hK hA hD
    refine AnalyticDiagram.holdsForGenericPath_mono
      (isLinkHatHomology_iff_nonempty_supportedHomology (R := R) hdeg hK hA hA₀ hD.isKnotDiagram hZ
        or hor fun q i x => (hS q i x).trans <| and_congr_right fun hx => and_congr_right fun _ =>
          hZ.hasAlexanderGrading_iff hA₀ hK (mem_offCurves_of_isKnotDiagram hD.isKnotDiagram) hx)
      fun J hJ => (hJ H).1 h
  · intro h
    obtain ⟨Y, _, _, _, _, _, o, K, hK⟩ := exists_isKnotification (Manifold.sphereOrientation 3) L
    obtain ⟨D, z, Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hA, hA₀, hD, hZ⟩ := exists_isZeroSurgery hK
    obtain ⟨i, -⟩ := hZ.isZeroSurgeryTriple
    obtain ⟨or, hor⟩ := exists_orientations_free hK (Fin.pos i) hA hD
    have hx := fun (x : D.Generator) hx i => hZ.hasAlexanderGrading_iff (x := x) (i := i) hA₀ hK
      (mem_offCurves_of_isKnotDiagram hD) hx
    obtain ⟨J, h₁, h₂⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and
        (h Y o K D z or _ hK hA (hZ.isMarkedDiagram hD) hor fun q i x => Iff.rfl)
        (isLinkHatHomology_iff_nonempty_supportedHomology (R := R) hdeg hK hA hA₀ hD hZ or hor
          fun q i x => and_congr_right fun hx' => and_congr_right fun _ => hx x hx' i))
    exact (h₂ H).2 h₁

/-- **A link has only one hat knot Floer homology**, up to isomorphism in every bidegree. -/
theorem IsLinkHatHomology.nonempty_linearEquiv {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {R : Type}
    [CommRing R] {H H' : ℚ → ℤ → ModuleCat.{0} R} (h : IsLinkHatHomology R L H)
    (h' : IsLinkHatHomology R L H') (d : ℚ) (i : ℤ) : Nonempty (H d i ≃ₗ[R] H' d i) := by
  obtain ⟨deg, hdeg⟩ := FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading
  obtain ⟨Y, _, _, _, _, _, o, K, hK⟩ := exists_isKnotification (Manifold.sphereOrientation 3) L
  obtain ⟨D, z, Y₀, _, _, _, _, _, o₀, c, D₀, e, P, hA, hA₀, hD, hZ⟩ := exists_isZeroSurgery hK
  obtain ⟨j, -⟩ := hZ.isZeroSurgeryTriple
  obtain ⟨or, hor⟩ := exists_orientations_free hK (Fin.pos j) hA hD
  obtain ⟨J, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (isLinkHatHomology_iff_nonempty_supportedHomology (R := R) hdeg hK hA hA₀ hD hZ or hor
      (S := fun q i => {x | HasSourceGrading deg D z c D₀ e P q i x}) fun q i x => Iff.rfl)
  exact ((hJ H).1 h d i).elim fun f => ((hJ H').1 h' d i).map fun g => f.trans g.symm

end FurtherNotions.KnotFloer

end
