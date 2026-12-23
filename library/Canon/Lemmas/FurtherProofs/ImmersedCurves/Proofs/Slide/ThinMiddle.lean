/-
Lemmas only: what a thin slide supplies to the map through its pushed middle family.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckCircles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.MiddlePath
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Slide.ThinTop

/-!
# The middle family of a thin slide

The cores with the left circles pushed by a slope that is small against the displacement of a thin
family are a middle family between it and the pushed ones.  The triple with the lower circles is
admissible with the witness of the middle diagram, and the right pair has paths with discs of
positive index over which the top is a cycle.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.ThinMiddle`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.circleSet_inter_pushedThin`: no point on all three families.
* `FloerTheory.BorderedUniqueness.Slide.isAdmissible_pushedThin`: the triple.
* `FloerTheory.BorderedUniqueness.Slide.exists_middle_thin`: the middle paths.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness bandCurve)
open FarFloer.Based (AnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)
open scoped Manifold ContDiff
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Slide

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Slide

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **No point is on all three families**: two left waves meet at the zeros of the sine on their
middle lines, and the right circles are those of a capped piece off the left ones. -/
theorem circleSet_inter_pushedThin {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {a a' : Fin H.genus → Circle → GluedSurface L H}
    (ha : Disjoint (fixedSide L H) (circleSet a)) (ha' : Disjoint (fixedSide L H) (circleSet a'))
    (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅) {v v' : ℝ}
    (hv : |v| < 1) (hv' : |v'| < 1) (hne : v ≠ v') :
    circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H GB v a) ∩
      circleSet (pushedWith L H GB v' a') = ∅ := by
  refine eq_empty_of_forall_notMem fun p ⟨⟨hl, hp⟩, hp'⟩ => ?_
  have hband : ∀ {t : ℝ}, |t| < 1 → ∀ {q}, q ∈ circleSet (bandCurve GB (t, 0)) →
      ∃ l u, GB l (u, t * Real.sin u) = q ∧ q ∈ fixedSide L H := by
    intro t ht q hq
    obtain ⟨l, hq⟩ := mem_iUnion.1 hq
    rw [hGL.bands.range_bandCurve] at hq
    obtain ⟨u, rfl⟩ := hq
    refine ⟨l, u, by simp [FloerAnalysis.Isotopy.wave], ?_⟩
    exact leftCore_subset_fixedSide (interior_subset (not_not.1 (hGL.bands.notMem l _
      ((FloerAnalysis.Isotopy.abs_wave_le (t, 0) u).trans_lt (by simpa using ht)))))
  rcases circleSet_pushedWith.le hp with hp | hp <;>
    rcases circleSet_pushedWith.le hp' with hp' | hp'
  · obtain ⟨l, u, rfl, -⟩ := hband hv hp
    obtain ⟨l', u', he, -⟩ := hband hv' hp'
    have hle : ∀ {t w : ℝ}, |t| < 1 → |t * Real.sin w| < 1 := fun {t w} ht => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one w)).trans_lt ht
    obtain rfl := hGL.bands.eq_of_apply_eq l' l _ _ (hle hv') (hle hv) he
    obtain ⟨h2, k, hk⟩ := (hGL.bands.isBand l').injective (u', v' * Real.sin u')
      (u, v * Real.sin u) (hle hv') (hle hv) he
    have hs : Real.sin u = Real.sin u' := by
      rw [show u = u' + ((u - u') : ℝ) by ring]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u - u' = m * (2 * Real.pi) :=
        ⟨-k, by push_cast; simp at hk; linarith⟩
      rw [hm, Real.sin_add_int_mul_two_pi]
    have h0 : Real.sin u = 0 := by
      simp only [hs] at h2 ⊢
      by_contra h0
      exact hne (mul_right_cancel₀ h0 h2.symm)
    have e : GB l' (u, v * Real.sin u) = GB l' (u, 0) := by rw [h0, mul_zero]
    exact hGL.off l' u h0 (e ▸ hl)
  · obtain ⟨-, -, -, hf⟩ := hband hv hp
    exact disjoint_left.1 ha' hf hp'
  · obtain ⟨-, -, -, hf⟩ := hband hv' hp'
    exact disjoint_left.1 ha hf hp
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hl
    change p ∈ range (lowerCircle L H (lowerIndex L H k)) at hk
    rcases hlk : lowerIndex L H k with (l | j) | i <;> rw [hlk] at hk
    · obtain ⟨s, rfl⟩ := hk
      exact disjoint_left.1 ha (left_mem_fixedSide L H (alpha_notMem L l s)) hp
    · have hj : p ∈ circleSet (cappedBased L H 0).lower := mem_iUnion.2
        ⟨finSumFinEquiv (.inr j), by simp [cappedIndex]; exact hk⟩
      exact (h3 0).le ⟨⟨hj, hp⟩, hp'⟩
    · have hj : p ∈ circleSet (cappedBased L H i).lower := mem_iUnion.2
        ⟨finSumFinEquiv (.inl 0), by simp [cappedIndex]; exact hk⟩
      exact (h3 i).le ⟨⟨hj, hp⟩, hp'⟩

/-- **The glued triple of a thin slide** is admissible with a witness of the middle diagram that
the thinned left bands miss. -/
theorem isAdmissible_pushedThin {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {K Qw : Set (GluedSurface L H)} (hK : fixedSide L H ⊆ K)
    (hQK : Qw ⊆ K) {ρ : ℝ} (hρ : ρ ≤ 1) (hGQ : ∀ l (p : ℝ × ℝ), |p.2| < ρ → GB l p ∉ Qw)
    {B : SlideFrame (GluedSurface L H) H.genus K} {ν η : ℝ} (P : IsThinParam B ν η) {v v' : ℝ}
    (hv : |v| ≤ ρ / 2) (hne : v ≠ v') (hη : |v' - v| ≤ ρ / 2 * η)
    {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v B.coreCurve)}
    {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' (thinFamily B ν η))}
    {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v B.coreCurve)}
    {hx' : CurveFamily.Crosses (gluedBased L H).lower
      (pushedWith L H GB v' (thinFamily B ν η))}
    {hxx : CurveFamily.Crosses (pushedWith L H GB v B.coreCurve)
      (pushedWith L H GB v' (thinFamily B ν η))}
    {h3 : circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H GB v B.coreCurve) ∩
      circleSet (pushedWith L H GB v' (thinFamily B ν η)) = ∅}
    (hwit : IsCircleWitness (range (gluedBased L H).w) Qw (gluedBased L H).lower
      (pushedWith L H GB v B.coreCurve)) :
    (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).IsAdmissible := by
  obtain ⟨B', P', hcore, hthin⟩ := exists_gluedFrame hGL hK hQK hρ hGQ P hv hne hη hd
  revert hwit
  revert h3
  revert hd hd' hx hx' hxx
  rw [← hcore, ← hthin]
  intro hd hd' hx hx' hxx h3 hwit
  exact FarFloer.Based.Isotopy.isAdmissible_thinTriple (D := gluedBased L H) P'
    (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3 subset_union_left
    subset_union_right hwit

/-- **The middle paths of a thin slide**: as near the complex structure as wanted a path of the
right pair that is the complex structure outside the right core, has free discs of positive index,
and over whose split paths the top is a cycle at regular paths. -/
theorem exists_middle_thin {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {K : Set (GluedSurface L H)} (hK : fixedSide L H ⊆ K)
    {B : SlideFrame (GluedSurface L H) H.genus K} {ν η : ℝ} (P : IsThinParam B ν η) {v v' : ℝ}
    (hv : |v| ≤ 1 / 2) (hne : v ≠ v') (hη : |v' - v| ≤ η / 2)
    {Qw : Set (GluedSurface L H)} (h : IsRightNode L H Qw B.coreCurve)
    (h' : IsRightNode L H Qw (thinFamily B ν η))
    {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v B.coreCurve)}
    {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' (thinFamily B ν η))}
    {hxx : CurveFamily.Crosses (pushedWith L H GB v B.coreCurve)
      (pushedWith L H GB v' (thinFamily B ν η))}
    (hadm : (withCircles hd hd' hxx).IsAdmissible)
    {hcxx : CurveFamily.Crosses (S := GluedSurface L H) B.coreCurve (thinFamily B ν η)}
    (hcadm : (withCircles (D := cappedBased L H 0) (capped_of_node h 0).1 (capped_of_node h' 0).1
      hcxx).IsAdmissible)
    (θ : SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d) :
    ∀ A₁₂ : AnalyticData (withCircles (D := cappedBased L H 0) (capped_of_node h 0).1
        (capped_of_node h' 0).1 hcxx),
      ∀ Nm ∈ 𝓝 (complexStructurePath
          (SymmetricProductSpace (GluedSurface L H) H.genus) :
          EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
            (SymmetricProductSpace (GluedSurface L H) H.genus)),
      ∃ Jm : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (GluedSurface L H) H.genus),
        Jm ∈ Nm ∧ A₁₂.IsPath Jm ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
          ∀ w : Fin H.genus → ℂ, Jm s x w = Complex.I • w) ∧
        (∀ (g g' : (withCircles (D := cappedBased L H 0) (capped_of_node h 0).1
            (capped_of_node h' 0).1 hcxx).Generator)
          (φ : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η))
            g.1 g'.1),
          IsWFree (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) (cappedBased L H 0).w φ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) Jm (torus (range ∘ B.coreCurve))
            (torus (range ∘ thinFamily B ν η)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
          ∃ μ, 1 ≤ μ ∧
            IsMaslovIndex (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ μ) ∧
        ∀ χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ,
          ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
          (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) →
          let Pm : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
              (SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d) :=
            blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
              (disjoint_leftPart_rightPart L H) χ Jm
          ∀ (E : AnalyticData (withCircles hd hd' hxx))
            (θg : (withCircles hd hd' hxx).Generator), θg.1 = θ → E.IsPath Pm →
          ∀ ON ∈ 𝓝 Pm, ∃ K ∈ ON, E.IsPath K ∧
            IsRegularBothWays (withCircles hd hd' hxx) K ∧
            (withCircles hd hd' hxx).hatDifferential K (Finsupp.single θg 1) = 0 := by
  intro A Nm hNm
  obtain ⟨Jm, hJm, hpath, hI, hidx⟩ :=
    exists_middlePath h.system.notMem h'.system.notMem hcadm A hNm
  exact ⟨Jm, hJm, hpath, hI, hidx, fun χ _ _ _ E θg _ hE ON hON =>
    exists_cycle_thinTop hGL hK P hv hne hη hadm E θg hE hON⟩

end FloerTheory.BorderedUniqueness.Slide

end FurtherProofs.ImmersedCurves
