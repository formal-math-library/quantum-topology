import Canon.Lemmas.FloerTheory.MirrorSigns.Proofs.ReversedOrientations
import Canon.Lemmas.FloerTheory.MirrorSigns.RationalBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.IntegralBottom
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SignedLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorDegree.Proofs.Negation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorSigns.Proofs.ConjugateOrientations

/-!
# The correction term over the integers of the reversed manifold, for the same structure

The mirror diagram `(-Σ, α, β, z)` is the conjugate of the reversed one.  Both steps carry systems
of orientations with signs of the generators that change along the counts, so their product is
kept along them and the signed counts of the mirror diagram are the transposed ones times a sign
of the generators that is constant along the counts.  With the opposite degrees this gives
`d(-Y, t) = -d(Y, t)` over the integers.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.exists_orientations_mirrored`: the transposed
  signed counts;
* `exists_orientations_isBottomIn_mirrored`, in the same namespace: the bottoms of the towers;
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.isCorrectionTerm_neg_of_towers`: **the correction
  term changes its sign**, from the towers, over the integers only up to torsion of odd order.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer HeegaardFloer.Reversal
  FurtherProofs.DInvariant.HeegaardFloer.Reversal FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels

open FarFloer.Signs (isNearlySymmetricPathFor_revPath)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorSigns

open _root_.FloerTheory.MirrorSigns
open _root_.FloerTheory.CorrectionTerm (IsBottomIn)

/-- **The signed counts of the mirror diagram** at the mirrored path are the transposed ones up to
signs of the sources, which stay the same along the counts. -/
theorem exists_orientations_mirrored {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (or : D.Orientations) :
    ∃ (or' : (mirroredDiagram D).Orientations) (s : D.Generator → ℤˣ),
      ∀ J : D.StructurePath,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J →
        ∀ (x y : (mirroredDiagram D).Generator) (G : Set D.Generator)
          (G' : Set (mirroredDiagram D).Generator) (hx : x ∈ G') (hy : y ∈ G')
          (hx' : (mirroredGenerator D).symm x ∈ G) (hy' : (mirroredGenerator D).symm y ∈ G)
          (n : ℤ),
          integralCoefficients or' (mirroredPath D J) G' ⟨x, hx⟩ ⟨y, hy⟩ n =
            (s ((mirroredGenerator D).symm x) : ℤ) *
              integralCoefficients or J G ⟨_, hy'⟩ ⟨_, hx'⟩ n ∧
          (integralCoefficients or J G ⟨_, hy'⟩ ⟨_, hx'⟩ n ≠ 0 →
            s ((mirroredGenerator D).symm y) = s ((mirroredGenerator D).symm x)) := by
  obtain ⟨or₁, s, h₁⟩ := exists_orientations_reversed D or
  obtain ⟨or₂, u, h₂⟩ := exists_orientations_conjugate (reversedDiagram D) or₁
  refine ⟨or₂, fun g => u ((reversedGenerator D).symm g) * s g,
    fun J hJ x y G G' hx hy hx' hy' n => ?_⟩
  set x₁ := (Conjugation.conjugateGenerator (reversedDiagram D)).symm x
  set y₁ := (Conjugation.conjugateGenerator (reversedDiagram D)).symm y
  have e : ∀ z : (mirroredDiagram D).Generator, (reversedGenerator D).symm
      ((mirroredGenerator D).symm z) =
        (Conjugation.conjugateGenerator (reversedDiagram D)).symm z := fun z =>
    (reversedGenerator D).symm_apply_apply _
  obtain ⟨c₁, n₁⟩ := h₁ J hJ x₁ y₁ G (reversedGenerator D ⁻¹' G) hx' hy' hx' hy' n
  obtain ⟨c₂, n₂⟩ := h₂ _ (isNearlySymmetricPathFor_revPath hJ) x y (reversedGenerator D ⁻¹' G)
    G' hx hy hx' hy' n
  simp only [e]
  refine ⟨?_, fun hne => ?_⟩
  · refine c₂.trans ((congrArg (_ * ·) c₁).trans ?_)
    rw [Units.val_mul, mul_assoc]
    rfl
  · have hne₁ : integralCoefficients or₁ (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
        (reversedGenerator D ⁻¹' G) ⟨x₁, hx'⟩ ⟨y₁, hy'⟩ n ≠ 0 := fun h0 =>
      hne ((mul_eq_zero.1 (c₁.symm.trans h0)).resolve_left (Units.ne_zero _))
    rw [show s ((mirroredGenerator D).symm y) = -s ((mirroredGenerator D).symm x) from
      neg_eq_iff_eq_neg.1 (n₁ hne).symm, n₂ hne₁, neg_mul_neg]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace.MetrizableSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The bottoms over the integers of the mirror diagram** are the negative ones for some system of
orientations, given the opposite degrees. -/
theorem exists_orientations_isBottomIn_mirrored
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : {deg : DegreeFamily // IsAbsoluteGrading deg}} {D : AnalyticDiagram o}
    (hg : 0 < D.genus) {or : D.Orientations}
    (hdeg : ∀ x ∈ D.spinGenerators t,
      deg.1 (mirroredDiagram D) (mirroredGenerator D x) = -deg.1 D x)
    (hinf : D.HoldsForGenericPath fun J => IsRationalTowerAt or J t) {d : ℚ}
    (hd : D.HoldsForGenericPath fun J => IsBottomIn deg or J t d) :
    ∃ or' : (mirroredDiagram D).Orientations,
      (mirroredDiagram D).HoldsForGenericPath fun J => IsBottomIn deg or' J t (-d) := by
  obtain ⟨or', s, hor⟩ := exists_orientations_mirrored D or
  have hpath : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        IsBottomIn deg or J t d := by
    obtain ⟨U, hU, hi, W, hW, hd, hP⟩ := hd
    exact ⟨U, hU, hi, W, hW, hd, fun J hJ => ⟨J.2.1, hP J hJ⟩⟩
  refine ⟨or', holdsForGenericPath_and _
    (holdsForGenericPath_isTowerDatum hY (mirroredDiagram D) hg t)
    (holdsForGenericPath_mirrored D (fun J _ hgood => ?_) (holdsForGenericPath_and D hpath
      (holdsForGenericPath_and D hinf
        (CorrectionTerm.holdsForGenericPath_signedLevels hY hg t))))⟩
  obtain ⟨⟨hJ, -, ⟨N, hN⟩, a, hlift, hb⟩, hQ, hsq⟩ := hgood
  have hlift' := isLiftedGrading_mirrored D
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY t) hlift hdeg
  have h0' := RationalGrading.gradingIndeterminacy_eq_zero hY (mirroredDiagram D) hg
    ((mirroredDiagram D).spinGenerators t)
  refine ⟨⟨_, hlift'.1, h0'⟩, -a, hlift', ?_⟩
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite (mirroredDiagram D).Generator := Finite.of_equiv _ (mirroredGenerator D)
  set J' := mirroredPath D J
  set E := (mirroredSpinEquiv D t).symm
  have hcount := fun x y n => hor J hJ x.1 y.1 (D.spinGenerators t)
    ((mirroredDiagram D).spinGenerators t) x.2 y.2 (E x).2 (E y).2 n
  have H := GradedTower.isGradedBy_integralCoefficients or J hN.1 hN.2
  have H' := GradedTower.isGradedBy_integralCoefficients or' J' hlift'.1 h0'
  have hE : ∀ x : (mirroredDiagram D).spinGenerators t,
      (mirroredGenerator D).symm x.1 = (E x).1 := fun _ => rfl
  have Hs : GradedTower.IsGradedBy
      (fun x y n => integralCoefficients or' J' _ (E.symm x) (E.symm y) n) fun x => -N x.1 :=
    { eq_zero_of_neg := fun _ _ _ hn => H'.eq_zero_of_neg _ _ _ hn
      degree_eq := fun x y n hn => by
        have := H'.degree_eq _ _ n hn
        simpa only [hE, Equiv.apply_symm_apply] using this }
  refine (GradedTower.isLevelTowerBottom_equiv_iff E.symm (fun _ _ _ => rfl)
    (fun x => by simp only [hE, Equiv.apply_symm_apply]) Hs H' (-a) (-d)).2 ?_
  refine isLevelTowerBottom_signedTranspose H (hsq or).1 (hQ N hN.1) (fun x => s x.1)
    (fun x y n => ?_) (κ := 1) (fun x y n hn => ?_) hb
  · obtain ⟨x, rfl⟩ := E.surjective x
    obtain ⟨y, rfl⟩ := E.surjective y
    simp only [Equiv.symm_apply_apply]
    exact (hcount x y n).1
  · obtain ⟨x, rfl⟩ := E.surjective x
    obtain ⟨y, rfl⟩ := E.surjective y
    rw [one_mul]
    exact ((hcount y x n).2 hn).symm

/-- **`d(-Y, t) = -d(Y, t)` over the integers**, granted the towers and equal bottoms. -/
theorem isCorrectionTerm_neg_of_towers (hmod : MirrorDegree.HaveInfinityTowers)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hinf : HasRationalTowers o t)
    (hinf' : HasRationalTowers (-o) t) (heq : HaveEqualBottoms (-o) t)
    {d : ℚ} (h : IsCorrectionTerm o t d) : IsCorrectionTerm (-o) t (-d) := by
  obtain ⟨⟨deg, hdeg⟩, h⟩ := (CorrectionTerm.isCorrectionTerm_iff_forall hY).1 h
  obtain ⟨⟨D, hD⟩, h⟩ := h ⟨deg, hdeg⟩
  obtain ⟨or⟩ := D.nonempty_orientations
  obtain ⟨or', hor'⟩ := exists_orientations_isBottomIn_mirrored hY hD.1
    (fun _ hx => MirrorDegree.deg_mirrored_eq_neg hmod hdeg hY D hD.1 hx) (hinf D hD.1 or)
    (h D hD or)
  exact isCorrectionTerm_of_bottom hY ⟨deg, hdeg⟩ hinf' heq
    (fun _ _ h h' D hg => GradingAgreement.agree_of_isAbsoluteGrading (-o) hY t h h' D hg)
    (D := mirroredDiagram D) hD.1 hor'

end FurtherProofs.DInvariant.FloerTheory.MirrorSigns

end
