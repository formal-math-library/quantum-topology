import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Additive
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.DeformedChern
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.EndPieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.OneTwo
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.PositiveFrame

/-!
# Gluing `Spin^c` structures

Structures of the pieces of a gluing along a rational homology sphere with one restriction there
are represented by pairs which glue to a pair of the gluing.  It has the fields of the pieces on
the two ends, and its first Chern class pulls back to theirs, so its square is the sum of theirs.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.hasSpinGluings_of_isGluing`.
-/

open scoped Manifold ContDiff

open Set Function AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
  (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
  (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier)
  (hC : Manifold3.IsRationalHomologySphere (𝓡 3) C.carrier)

include h hA hB hC

/-- Squares of rational first Chern classes of pieces which the restrictions of that of the
gluing are add to its square. -/
theorem isCupSquare_add_of_restrict {d₁ : relativeCohomology ℚ W₁.carrier ℚ (∅ : Set _) 2}
    {d₂ : relativeCohomology ℚ W₂.carrier ℚ (∅ : Set _) 2}
    {d : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2} {q₁ q₂ : ℚ}
    (hd₁ : relativeCohomology.map ℚ ℚ 2 (⟨j₁, h.continuous_left⟩ : C(_, W.carrier))
      (mapsTo_empty _ (∅ : Set W.carrier)) d = d₁)
    (hd₂ : relativeCohomology.map ℚ ℚ 2 (⟨j₂, h.continuous_right⟩ : C(_, W.carrier))
      (mapsTo_empty _ (∅ : Set W.carrier)) d = d₂)
    (hq₁ : IsCupSquare W₁.orientation d₁ q₁) (hq₂ : IsCupSquare W₂.orientation d₂ q₂) :
    IsCupSquare W.orientation d (q₁ + q₂) := by
  obtain ⟨r₁, r₂, hW, hr₁, hr₂⟩ := exists_isCupSquare_pieces h hB hA hC d
  rw [hd₁] at hr₁
  rw [hd₂] at hr₂
  rwa [hq₁.unique (isRelativeRestrictionBijective_bordism W₁ hA hB) hr₁,
    hq₂.unique (isRelativeRestrictionBijective_bordism W₂ hB hC) hr₂]

/-- **Structures of the pieces of a gluing along rational homology spheres glue**, and their
squares and the second Betti numbers add. -/
theorem hasSpinGluings_of_isGluing : HasSpinGluings W₁ W₂ W := by
  refine ⟨finrank_eq_add_of_isGluing h hB hA, ?_⟩
  have : ConnectedSpace A.carrier := hA.2.2.2.2.1
  have : ConnectedSpace B.carrier := hB.2.2.2.2.1
  have : ConnectedSpace C.carrier := hC.2.2.2.2.1
  rintro _ _ t t' t'' q₁ q₂ ha hb₁ hb₂ hc ⟨S₁, c₁, d₁, rfl, hc₁, hd₁, hq₁⟩
    ⟨S₂, c₂, d₂, rfl, hc₂, hd₂, hq₂⟩
  obtain ⟨eA, heA⟩ := exists_isPositiveFrame A
  obtain ⟨eB, heB⟩ := exists_isPositiveFrame B
  obtain ⟨eC, heC⟩ := exists_isPositiveFrame C
  have hz : (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
    Subtype.ext (PiLp.ext fun i => by fin_cases i; simp [Manifold.halfLineMk]; rfl)
  rw [hz] at hb₁ hb₂
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by rw [← hz]; rfl
  have hb₁' := ((isEndFrame_outEnd W₁ _ heB).restrictsTo_iff (isBoundaryPiece_outEnd W₁ h0) S₁
    t').1 hb₁
  have hb₂' := ((isEndFrame_inEnd W₂ _ heB).restrictsTo_iff (isBoundaryPiece_inEnd W₂ h0) S₂
    t').1 hb₂
  obtain ⟨S, hS₁, hS₂, hi₁, hi₂⟩ :=
    exists_gluedPair h heB S₁ S₂ (Quotient.exact (hb₁'.symm.trans hb₂'))
  obtain ⟨c, hc'⟩ := S.existsUnique_isChernClass.exists
  obtain ⟨d, hd⟩ := (existsUnique_isRationalImage c).exists
  have hsub₁ : W₁.outCollar '' {p | p.1.1 0 = 0} ⊆ (𝓡∂ 4).boundary W₁.carrier :=
    W₁.boundary_eq ▸ subset_union_right
  have hsub₂ : W₂.inCollar '' {p | p.1.1 0 = 0} ⊆ (𝓡∂ 4).boundary W₂.carrier :=
    W₂.boundary_eq ▸ subset_union_left
  refine ⟨S.spinC, ?_, ?_, S, c, d, rfl, hc', hd, isCupSquare_add_of_restrict h hA hB hC
    (hS₁.map_isRationalImage_eq h.contMDiff_left h.preserves_left hsub₁ hc₁ hc' hd₁ hd)
    (hS₂.map_isRationalImage_eq h.contMDiff_right h.preserves_right hsub₂ hc₂ hc' hd₂ hd)
    hq₁ hq₂⟩
  · have ha' := ((isEndFrame_inEnd W₁ 0 heA).restrictsTo_iff
      (isBoundaryPiece_inEnd W₁ rfl) S₁ t).1 ha
    refine ((isEndFrame_inEnd W 0 heA).restrictsTo_iff (isBoundaryPiece_inEnd W rfl) S t).2 ?_
    rw [ha']
    congr 1
    exact (endField_inEnd_of_isGluing h heA S.J S₁.J fun y v =>
      hi₁ _ (disjoint_left.1 W₁.disjoint_range ⟨_, rfl⟩) v).symm
  · have hc'' := ((isEndFrame_outEnd W₂ 0 heC).restrictsTo_iff
      (isBoundaryPiece_outEnd W₂ rfl) S₂ t'').1 hc
    refine ((isEndFrame_outEnd W 0 heC).restrictsTo_iff (isBoundaryPiece_outEnd W rfl) S t'').2 ?_
    rw [hc'']
    congr 1
    exact (endField_outEnd_of_isGluing h heC S.J S₂.J fun y v =>
      hi₂ _ (disjoint_right.1 W₂.disjoint_range ⟨_, rfl⟩) v).symm

end FurtherProofs.DInvariant.FloerAnalysis

end
