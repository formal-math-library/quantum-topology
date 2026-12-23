/-
Lemmas only: a pair of systems one slide apart, with few generators, has zero differential.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FloerApplications.Signs.Slide.NiceModel
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.HatRankMoves
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.NiceRank

/-!
# Pairs one slide apart

When the two systems of circles of an admissible diagram are isotopic off the basepoints to
systems that differ by a handleslide, the hat homology modulo two has the dimension of that of the
nice model of the slide.  So with at most `2 ^ d` generators the differential vanishes at generic
paths (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Lemma 9.4).

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlidPair`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.holdsForGenericPath_hatMatrix_eq_zero_of_slide`: the pairs.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram}

/-- **A pair of systems one slide apart**: when an admissible diagram has at most `2 ^ d`
generators and its systems are isotopic off the basepoints to systems that differ by a handleslide,
its differential modulo two is zero at generic paths. -/
theorem holdsForGenericPath_hatMatrix_eq_zero_of_slide (hD : D.IsAdmissible)
    (hcard : Nat.card D.Generator ≤ 2 ^ D.d) {a b : Fin D.d → Circle → D.Surface}
    (haf : IsDiagramFamily D a) (ha : IsSmoothCircleIsotopy (range D.w) D.lower a)
    (hb : IsSmoothCircleIsotopy (range D.w) b D.upper)
    (hab : IsSmoothHandleslide (range D.w) a b) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => hatMatrix D J = 0 := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hK : IsClosed (range D.w) := (finite_range D.w).isClosed
  have haw : ∀ i, Disjoint (range (a i)) (range D.w) := fun i => by
    refine disjoint_left.2 fun p hp ⟨m, hm⟩ => haf.w_notMem m ?_
    rw [hm]
    exact mem_iUnion.2 ⟨i, hp⟩
  obtain ⟨B, π', hB, hslid, hupper⟩ :=
    FarFloer.Signs.exists_slideFrame hK haf.isSmoothEmbedding haf.disjoint haw hab
  obtain ⟨ν₀, hν₀, hparam⟩ := FarFloer.Signs.exists_thinZone (B := B) isOpen_univ (subset_univ _)
  obtain ⟨ν, hν⟩ := nonempty_Ioo.2 hν₀
  obtain ⟨η, hP, -⟩ := (hparam ν hν).exists
  obtain ⟨c, hc, hcd, hiso, hxc, hmodel⟩ := FarFloer.Signs.exists_niceModel hP
  -- the cores are `a`, renumbered, and the nice model is isotopic to the upper circles
  have hBr : range (range ∘ B.coreCurve) = range (range ∘ a) := by
    rw [hB, ← comp_assoc, π'.surjective.range_comp]
  have hBiso : IsSmoothCircleIsotopy (range D.w) D.lower B.coreCurve :=
    MOV.isSmoothCircleIsotopy_trans ha
      (HS.isSmoothCircleIsotopy_of_range_eq haf.isSmoothEmbedding haw haf.disjoint hBr)
  have hcore : IsDiagramFamily D B.coreCurve := (isDiagramFamily_lower D).move hK Subset.rfl
    hBiso B.isSmoothEmbedding_coreCurve fun i j hij => by
      rw [hB]; exact haf.disjoint (π'.injective.ne hij)
  have hciso : IsSmoothCircleIsotopy (range D.w) D.upper c :=
    MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hb)
      (MOV.isSmoothCircleIsotopy_trans
        (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily hP hslid hupper) hiso)
  have hnice : IsDiagramFamily D c := (isDiagramFamily_upper D).move hK Subset.rfl hciso
    (fun l => (hc l).1) hcd
  obtain ⟨idx, T, hlow, hup, hquarter⟩ := hmodel (range D.w) Subset.rfl fun p hp =>
    let ⟨m, hm, _⟩ := hcore.component p hp
    ⟨_, mem_range_self m, hm⟩
  let R : NiceRealisation (withCircles hcore hnice hxc)
      {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} := ⟨idx, T, hlow, hup, hquarter⟩
  have hsame : Extend.HasSameHatRank (withCircles hcore hnice hxc) D :=
    Extend.hasSameHatRank_of_isotopic (D := withCircles hcore hnice hxc) R.isAdmissible
      (a := D.lower) (c := D.upper)
      ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, fun k h => D.w_notMem k (Or.inl h),
        D.lower_component⟩
      ⟨D.upper_isSmoothEmbedding, D.upper_disjoint, fun k h => D.w_notMem k (Or.inr h),
        D.upper_component⟩
      D.transverse hD (MOV.isSmoothCircleIsotopy_symm hBiso)
      (MOV.isSmoothCircleIsotopy_symm hciso)
  have hd : Fintype.card {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} + 2 = D.d := by
    have := Fintype.card_congr idx
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at this
    omega
  exact Extend.holdsForGenericPath_hatMatrix_eq_zero_of_nice R (hd.symm ▸ hcard) hsame A

end FloerTheory.BorderedUniqueness.Lower

end FurtherProofs.ImmersedCurves
