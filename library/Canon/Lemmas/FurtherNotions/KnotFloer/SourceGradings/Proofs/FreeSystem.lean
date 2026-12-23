/-
Lemmas only: a system of orientations for which the groups of all graded parts are free.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.FingerPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.TotalRank

/-!
# The system of orientations with free groups

An admissible diagram of the knot of a link may have generators in several `Spin^c` structures.  It
has a system of orientations for which the groups of every graded part are free.  For generators
that are all joined this is the system for which the hat homology is free.

## Main results

* `FurtherNotions.KnotFloer.exists_orientations_free_group`: the system.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open ComparisonTheorems.HatHomology
open FarFloer.Signs (toBasedData toBasedDiagram)
open FarFloer.Based (NearlySymmetricData Systems hatSigned)
open scoped Manifold ContDiff ENNReal

noncomputable section

/-- On a joined diagram the groups of one graded part that is not empty give those of all. -/
theorem ComparisonTheorems.HatHomology.GradedPart.free_group_of_nonempty {P : PointedDiagram}
    {q : P.Surface} {M A : P.Generator → ℤ} (h : IsBigraded P {q} M A)
    {N N' : GradedPart (toBasedDiagram P) {q}} (hN : N.gens.Nonempty) {𝒟 : AnalyticData P}
    {o : Systems (toBasedData 𝒟)}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    (hf : ∀ e, Module.Free ℤ (N.group (A := toBasedData 𝒟) o J univ e)) (e : ℤ) :
    Module.Free ℤ (N'.group (A := toBasedData 𝒟) o J univ e) := by
  rcases N'.gens.eq_empty_or_nonempty with h0 | hN'
  · have : IsEmpty ↥(N'.levels univ) := ⟨fun x => h0.le x.2.1⟩
    have : Subsingleton (N'.group (A := toBasedData 𝒟) o J univ e) := inferInstance
    infer_instance
  · obtain ⟨hu, c, hc⟩ := N.exists_shift h hN
    obtain ⟨hu', c', hc'⟩ := N'.exists_shift h hN'
    obtain ⟨f⟩ := nonempty_partHomology_equiv_add (hatSigned (A := toBasedData 𝒟) o J)
      (T := N'.levels univ) (T' := N.levels univ) (by
        simp only [GradedPart.levels, hu, hu', mem_univ])
      (M := fun x => N'.maslov x.1) (M' := fun x => N.maslov x.1) (c := c'.1 - c.1)
      (fun x => by rw [(hc x.1).1, (hc' x.1).1]; ring) e
    have := hf (e - (c'.1 - c.1))
    exact .of_equiv f.symm.toIntLinearEquiv

namespace FurtherNotions.KnotFloer

variable {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {D : AnalyticDiagram o} {z : D.Surface}

/-- **The system of orientations** of an admissible diagram of the knot of a link for which, for a
generic path, the groups of every graded part are free. -/
theorem exists_orientations_free_group (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hd : 0 < D.genus + 1 - 1) (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    ∃ or : D.Orientations, D.HoldsForGenericPath fun J =>
      ∀ (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z}) (e : ℤ),
        Module.Free ℤ (N.group (A := toBasedData (AnalyticBridge.data D hd)) or J univ e) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨F, hdF, y, M, A, oF, hF, hFA, h, hfree⟩ := exists_free_bigraded hK
  have hA' := AnalyticBridge.isAdmissible_pointed D hd hA
  have hFA' := AnalyticBridge.isAdmissible_pointed F hdF hFA
  obtain ⟨hFF, e₁, e₂⟩ := isFiltered_and_arePartners_of_isKnotification hK rfl
    (AnalyticBridge.isKnotDiagramOf_pointed F hdF hF) hFA' rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD) hA'
  have hz := mem_offCurves_of_isKnotDiagram hD
  have hy := mem_offCurves_of_isKnotDiagram hF
  let 𝒟 := AnalyticBridge.data D hd
  let ℱ := AnalyticBridge.data F hdF
  obtain ⟨or, hor⟩ := e₂ (toBasedData 𝒟) (toBasedData ℱ) oF
  obtain ⟨o₁, ho₁⟩ := e₁ (toBasedData ℱ) (toBasedData 𝒟) or
  have hregD := NearlySymmetricData.HoldsForGenericPath.and_isPath
    ((toBasedData 𝒟).holdsForGenericPath_isHatRegular (p := 3) hp hp')
  have hregF := NearlySymmetricData.HoldsForGenericPath.and_isPath
    ((toBasedData ℱ).holdsForGenericPath_isHatRegular (p := 3) hp hp')
  refine ⟨or, AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_of_data D hd hregD) ?_⟩
  rintro J ⟨hr, hJ⟩ N e
  let N₀ := gradedPart hdF hy (isRelativeGrading_of_isBigraded hy h)
  obtain ⟨N₁, hN₁⟩ := hor N₀
  obtain ⟨N₂, hN₂⟩ := ho₁ N₁
  obtain ⟨N₃, hN₃⟩ := ho₁ N
  obtain ⟨J₀, ⟨hf, hfin⟩, hN₁, hr₀, hJ₀⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hdF hfree (hN₁.and hregF))
  obtain ⟨J₁, hN₁, ⟨hN₂, hN₃⟩, hr₁, hJ₁⟩ := (toBasedData 𝒟).exists_of_holdsForGenericPath hN₁
    ((hN₂.and hN₃).and hregD)
  obtain ⟨J₂, hN₂, hN₃⟩ := (toBasedData ℱ).exists_of_holdsForGenericPath hN₂ hN₃
  have f := fun e => (hN₁ univ ordConnected_univ e).some.trans (hN₂ univ ordConnected_univ e).some
  obtain ⟨hf₀, hsum⟩ := finrank_group_univ hdF hFA hp hp' oF hJ₀ hr₀ hy
    (isRelativeGrading_of_isBigraded hy h) hf
  have hne : N₂.gens.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [hfin, finsum_eq_zero_of_forall_eq_zero fun e => ?_] at hsum
    · exact pow_ne_zero m two_ne_zero hsum.symm
    · have : IsEmpty ↥(N₂.levels univ) := ⟨fun x => h0.le x.2.1⟩
      exact (f e).finrank_eq.trans Module.finrank_zero_of_subsingleton
  have := GradedPart.free_group_of_nonempty h (N' := N₃) hne (fun e => by
    have := (hf₀ e).1
    exact .of_equiv (f e)) e
  exact .of_equiv (((N.haveSameGroups_of_isHatRegular (fun p hp => Finset.mem_singleton.1 hp ▸ hz)
    hA' hp hp' or hJ hJ₁ hr hr₁) univ ordConnected_univ e).some.trans
      (hN₃ univ ordConnected_univ e).some).symm

end FurtherNotions.KnotFloer

end
