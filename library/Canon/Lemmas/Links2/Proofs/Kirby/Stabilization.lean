/-
The first Kirby move of framed links of the 3-sphere in standard position.
-/
import Canon.Lemmas.Links2.Proofs.Kirby.BlowUp

/-!
# The first Kirby move and the unit circle

The unknotted component that the first Kirby move adds or removes bounds a disc that misses the
others.  Up to isotopy it is the unit circle of a plane, and the others lie outside a ball round it.

## Main results

* `Published2.Links.KirbyMoves.exists_isStabilization_iff`: the first Kirby move in this position.
-/

open scoped Manifold

noncomputable section

namespace Published2.Links.KirbyMoves

open SpatialFramedLink (sphereLink)

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The first Kirby move adds or removes an unlinked round circle.**  Up to isotopy, two framed
links of the 3-sphere are related by `Kirby.IsStabilization` exactly when they are framed links of
`ℝ³` of which one is the other with the unit circle of the horizontal plane added, with framing `1`
or `-1`, while the other components lie outside the ball of radius two. -/
theorem exists_isStabilization_iff {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n} :
    (∃ (M : Knot.IntFramedLink (𝓡 3) S3 m) (N : Knot.IntFramedLink (𝓡 3) S3 n),
        L.IsotopicB M ∧ Kirby.IsStabilization M N ∧ N.IsotopicB L') ↔
      ∃ A B : Canon.SpatialFramedLink, (A.IsUnitCircleAdded B ∨ B.IsUnitCircleAdded A) ∧
        L.IsotopicB (sphereLink A) ∧ (sphereLink B).IsotopicB L' := by
  constructor
  · rintro ⟨M, N, hM, h | h, hN⟩
    · obtain ⟨A, B, hA, hAB, hB⟩ :=
        isBlowUp_iff_exists_isUnitCircleAdded.1 (isBlowUp_of_isotopicB_left hM ⟨N, h, hN⟩)
      exact ⟨A, B, .inl hAB, hA, hB⟩
    · obtain ⟨A, B, hA, hAB, hB⟩ := isBlowUp_iff_exists_isUnitCircleAdded.1
        (isBlowUp_of_isotopicB_left hN.symm ⟨M, h, hM.symm⟩)
      exact ⟨B, A, .inr hAB, hB.symm, hA.symm⟩
  · rintro ⟨A, B, h | h, hA, hB⟩
    · obtain ⟨N, hN, hNL⟩ := isBlowUp_iff_exists_isUnitCircleAdded.2 ⟨A, B, hA, h, hB⟩
      exact ⟨L, N, .refl _, .inl hN, hNL⟩
    · obtain ⟨N, hN, hNL⟩ :=
        isBlowUp_iff_exists_isUnitCircleAdded.2 ⟨B, A, hB.symm, h, hA.symm⟩
      exact ⟨N, L', hNL.symm, .inr hN, .refl _⟩

end Published2.Links.KirbyMoves

end
