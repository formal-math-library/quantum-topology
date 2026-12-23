/-
Lemmas only: the equivalent pair of a triangle step is admissible.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.GuardFaces
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.StepGuard
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.GuardedProduct

/-!
# The equivalent pair of a triangle step

The two equivalent families of an admissible triangle step are an admissible pair.  An admissible
pair has a guard at its torsion generators.

## Main results

* `FurtherProofs.FloerNaturality.hasBlockGuard_of_isAdmissible`: the guard.
* `FurtherProofs.FloerNaturality.isAdmissible_upper`,
  `FurtherProofs.FloerNaturality.isAdmissible_lower`: the pair of a step.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FurtherTheory.FloerNaturality FloerTheory.TriangleEdges
open FloerTheory (mem_offCurves_of_notMem)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

section Pair

variable {N : ℕ} {D : MultiDiagram N} {i j : Fin N}

/-- A property of the values of a periodic domain of a pair holds off the circles of the pair when
it holds off all circles. -/
theorem forall_of_isPeriodicDomain {P : D.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P)
    {R : ℤ → Prop} (h : ∀ p ∉ ⋃ a, familySet D.curve a, R (P p)) {q : D.Surface}
    (hq : q ∉ circleSet (D.curve i) ∪ circleSet (D.curve j)) : R (P q) := by
  obtain ⟨p, hp, e⟩ := ((mem_closure_iff_frequently.1 (D.dense_compl_curves q)).and_eventually
    (DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves (D.isCurveFamily_curve i))
      (DomainBoundary.isClosed_curves (D.isCurveFamily_curve j)) (fun z hz w hw => by
        have := hP.1 z
        rw [← compl_eq_univ_sdiff] at this
        exact this hz w hw) hq)).exists
  exact e ▸ h p hp

/-- A pair of families is admissible when its periodic domains with no negative value vanish off all
circles. -/
theorem isAdmissible_pair (hij : i ≠ j) (h : ∀ P : D.Surface → ℤ,
    IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P →
    (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ P p) → ∀ p ∉ ⋃ a, familySet D.curve a, P p = 0) :
    (D.pair i j hij).IsAdmissible := fun P hP hpos _ hq =>
  forall_of_isPeriodicDomain hP (R := (· = 0)) (h P hP fun p hp => hpos p ⟨mem_univ _, fun h' => hp
    (h'.elim (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)⟩) hq.2

/-- **The guard of an admissible pair**, for its torsion generators. -/
theorem hasBlockGuard_of_isAdmissible (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j)
    (hadm : (D.pair i j hij).IsAdmissible) :
    HasBlockGuard D {i, j} ∅ (torsionGenerators D m i j) := by
  intro x hx φ n g P hP hμ hg _ hle p hp
  have hn : 2 * n = 2 * g (D.w m) := hx φ _ _ hμ ((hg _ (mem_offCurves_of_notMem
    (fun k => D.w_notMem_circle' m i k) fun k => D.w_notMem_circle' m j k) _).2 rfl)
  have hQ := isPeriodicDomain_of_blockDomains (add_mem (sub_const_mem_blockDomains hk m hij
    (T := {i, j}) (by simp) (by simp) hg) hP)
  have h0 := hadm _ hQ (fun y hy => forall_of_isPeriodicDomain hQ (R := (0 ≤ ·)) (fun q hq => by
    have := hle q hq
    simp only [Pi.add_apply]
    omega) hy.2) p ⟨mem_univ _, fun h' => hp
      (h'.elim (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)⟩
  simp only [Pi.add_apply] at h0
  omega

end Pair

variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath} {D' : AnalyticDiagram X.orientation}
  {J' : D'.StructurePath} (hd : 0 < D.genus + 1 - 1)

/-- **The equivalent pair of a change of the upper circles is admissible.** -/
theorem isAdmissible_upper (σ : UpperTriangleStep fl s D J D' J') :
    ((triple σ.toTripleData hd).pair 1 2 (by decide)).IsAdmissible := by
  have hC := D.isDiagram.complexStructure
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).1
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  refine isAdmissible_pair (by decide) fun P hP hpos p hp => ?_
  have h0 : P D.basepoint = 0 := hP.2.1 _ ⟨0, rfl⟩
  exact (eq_of_le_of_isAdmissibleForPairings (k₂ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0))
    SpinAdmissible.isPeriodicDomain_zero (hw ▸ hP.neg) SpinAdmissible.isPeriodicDomain_zero
    (hasChernPairing_zero D s) rfl (hasChernPairing_zero (upperOutput hd σ) s) (f := fun _ => 0)
    (f₀ := P) (by simp [h0]) (fun w _ => by simp [h0]) (fun w hw => hpos w (hset.2 hw))
    (Or.inl h0.symm) (fun _ => h0.symm) p (hset.1 hp)).symm

/-- **The equivalent pair of a change of the lower circles is admissible.** -/
theorem isAdmissible_lower (σ : LowerTriangleStep fl s D J D' J') :
    ((triple σ.toTripleData hd).pair 2 0 (by decide)).IsAdmissible := by
  have hC := D.isDiagram.complexStructure
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).2
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  refine isAdmissible_pair (by decide) fun P hP hpos p hp => ?_
  have h0 : P D.basepoint = 0 := hP.2.1 _ ⟨0, rfl⟩
  exact (eq_of_le_of_isAdmissibleForPairings (k₁ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0))
    (hw ▸ hP.neg) SpinAdmissible.isPeriodicDomain_zero SpinAdmissible.isPeriodicDomain_zero rfl
    (hasChernPairing_zero D s) (hasChernPairing_zero (lowerOutput hd σ) s) (f := fun _ => 0)
    (f₀ := P) (by simp [h0]) (fun w _ => by simp [h0]) (fun w hw => hpos w (hset.2 hw))
    (Or.inl h0.symm) (fun _ => h0.symm) p (hset.1 hp)).symm

end FurtherProofs.FloerNaturality

end
