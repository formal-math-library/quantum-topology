import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EdgeSides
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.StepBundle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TwistedDiagram

/-!
# The step of the induction

With the first `s + 1` circles wound many times, a torsion part is the cone, in the new unit, of
two maps from the generators on the new rising piece to the others.  When the levels and degrees
of torsion parts are bounded, the hat complexes at the two extreme tips are exact and the risen
face has two classes, then so has the part.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.hasTwoClasses_twistedMatrix_of_faces`:
  at one path.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.hasTwistedLines_succ_of_faces`:
  the step. -/

open scoped Manifold ContDiff Topology Real ENNReal

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k s : ℕ}

/-- **The step at one path.** -/
theorem hasTwoClasses_twistedMatrix_of_faces [Fact (1 ≤ (3 : ℝ≥0∞))] (F : WindFrame X d k)
    (hd : 0 < d) (hs : s + 1 ≤ k) {N B : ℕ} {C l : ℤ} (hB : (B : ℤ) + 1 < l)
    (hlN : l ≤ N) (hC : C + 3 * F.tipBound ⟨s, hs⟩ B < l) {h : Fin d → ℝ → ℝ}
      (hw : F.IsWinding (-(N : ℤ)) h)
    (Δ : AnalyticData (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
      (hw.isPreconnected _) F.z (hw.z_notMem _)))
    (hadm : (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
      (hw.isPreconnected _) F.z (hw.z_notMem _)).IsAdmissible)
    {J : ℝ → ∀ y : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y}
    (hJ : Δ.IsPath J)
    (hreg : (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
      (hw.isPreconnected _) F.z (hw.z_notMem _)).IsMinusRegular 3 J)
    {x : (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
      (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator}
    (hx : IsTorsionAt _ x)
    (hlevel : ∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
      ∀ t ∈ outerHeights, ∀ j, v j = F.dual ⟨s, hs⟩ (F.windAngle (-(N : ℤ)) h ⟨s, hs⟩ t, t) →
        |turns (-(N : ℤ)) t| ≤ B)
    (hdeg : ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
      (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
        (hw.isPreconnected _) F.z (hw.z_notMem _)).HasDegreeDifference y z m → |m| ≤ C) :
    let G : Set (Gen F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)) := part _ x
    ∀ [Fintype G] [DecidablePred fun y : G => F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1],
      IsExact (Matrix.of fun b a : G => DiscLevels.count F.lower
        (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h) (F.tipPoint (-(N : ℤ)) l ⟨s, hs⟩) J
          a.1 b.1 0) →
      IsExact (Matrix.of fun b a : G => DiscLevels.count F.lower
        (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h) (F.tipPoint (-(N : ℤ)) (-l) ⟨s, hs⟩) J
          a.1 b.1 0) →
      HasTwoClasses ((twistedMatrix (S := X) F.lower
        (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h) (F.twistPoints (Nat.le_of_succ_le hs)) J
          (turnUnits s) G).submatrix
        (Subtype.val : {y : G // F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1} → G) Subtype.val) →
      HasTwoClasses (twistedMatrix (S := X) F.lower
        (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h) (F.twistPoints hs) J (turnUnits (s + 1))
          G) := by
  intro G _ _ hT hT' hr
  classical
  have hi : (⟨s, hs⟩ : Fin k) ∈ firstIndices k (s + 1) := mem_firstIndices.2 (Nat.lt_succ_self s)
  have hn : (-(N : ℤ)) ≠ 0 := by omega
  have hN : |l| ≤ |(-(N : ℤ))| := by
    rw [abs_neg, abs_of_pos (show (0 : ℤ) < l by omega), Nat.abs_cast]
    exact hlN
  obtain ⟨M, σ, σ', hgrade, hexp, hTT, hBB⟩ := exists_stepBundle hd hw hi Δ hJ hx hlevel hdeg
    (l := l) hB (by omega) hC
  have hin : TwistedInputs (S := X) F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)
      (F.twistPoints hs) J G :=
    twistedInputs_part Δ rfl hadm hJ hreg hx (q := F.twistPoints hs)
      (hw.twistPoints_notMem F hn _ hs)
  have hα : CurveFamily.IsCurveFamily F.lower :=
    (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
      (hw.isPreconnected _) F.z (hw.z_notMem _)).isCurveFamily_lower
  have hβ : CurveFamily.IsCurveFamily (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h) :=
    (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
      (hw.isPreconnected _) F.z (hw.z_notMem _)).isCurveFamily_upper
  have hαβ : CurveFamily.Crosses F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h) :=
    (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
      (hw.isPreconnected _) F.z (hw.z_notMem _)).crosses
  obtain ⟨hev, heh⟩ := isExact_cone_sides (S := X) (L := F.leftPoints hs) (R := F.rightPoints hs)
      hin hα hβ
    hαβ (fun y : G => F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1) hexp (z := F.z)
    (T := F.tipPoint (-(N : ℤ)) l ⟨s, hs⟩) (B := F.tipPoint (-(N : ℤ)) (-l) ⟨s, hs⟩)
    (hw.z_notMem _) (hw.tipPoint_notMem _ _ _ hN (Or.inl hi))
    (hw.tipPoint_notMem _ _ _ (by rwa [abs_neg]) (Or.inl hi)) M σ σ' hgrade hTT hBB hT hT'
  exact hasTwoClasses_twistedMatrix (S := X) (L := F.leftPoints hs) (R := F.rightPoints hs) hin hα
      hβ hαβ
    (fun y : G => F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1) hexp hr hev heh

/-- **The step**, from the bounds of torsion parts, hat vanishing at the two high tips and the two
classes of the risen face. -/
theorem hasTwistedLines_succ_of_faces (F : WindFrame X d k) (hd : 0 < d) (hs : s + 1 ≤ k)
    (hclass : ∃ (B : ℕ) (C : ℤ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1)) (hw.isPreconnected _) F.z
          (hw.z_notMem _)).IsAdmissible ∧
        ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
          (∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
            ∀ t ∈ outerHeights, ∀ j,
              v j = F.dual ⟨s, hs⟩ (F.windAngle (-(N : ℤ)) h ⟨s, hs⟩ t, t) →
                |turns (-(N : ℤ)) t| ≤ B) ∧
          ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
            (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1)) (hw.isPreconnected _) F.z
              (hw.z_notMem _)).HasDegreeDifference y z m → |m| ≤ C)
    (hhat : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∀ Δ : AnalyticData (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)),
        Δ.HoldsForGenericPath fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
            let G : Set (Gen F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)) :=
              part (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
                (hw.isPreconnected _) F.z (hw.z_notMem _)) x
            ∀ [Fintype G], ∀ l : ℤ, l = (N : ℤ) - 1 ∨ l = -((N : ℤ) - 1) →
              IsExact (Matrix.of fun b a : G => DiscLevels.count F.lower
                (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)
                (F.tipPoint (-(N : ℤ)) l ⟨s, hs⟩) J a.1 b.1 0))
    (hrise : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∀ Δ : AnalyticData (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)),
        HoldsNearComplexStructure Δ fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
            let G : Set (Gen F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)) :=
              part (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
                (hw.isPreconnected _) F.z (hw.z_notMem _)) x
            ∀ [Fintype G] [DecidablePred fun y : G => F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1],
              HasTwoClasses ((twistedMatrix (S := X) F.lower
                (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)
                (F.twistPoints (Nat.le_of_succ_le hs)) J (turnUnits s) G).submatrix
                (Subtype.val : {y : G // F.IsRisenAt (-(N : ℤ)) h ⟨s, hs⟩ y.1.1} → G)
                Subtype.val)) :
    F.HasTwistedLines hd hs := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨B, C, N₁, hclass⟩ := hclass
  obtain ⟨N₂, hhat⟩ := hhat
  obtain ⟨N₃, hrise⟩ := hrise
  refine ⟨N₁ + N₂ + N₃ + (B + 3) + (C + 3 * F.tipBound ⟨s, hs⟩ B + 2).toNat, fun N hN => ?_⟩
  obtain ⟨δ₀, hδ₀, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  obtain ⟨δ₁, hδ₁, h₁⟩ := hclass N (by omega)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hhat N (by omega)
  obtain ⟨δ₃, hδ₃, h₃⟩ := hrise N (by omega)
  refine ⟨min (min δ₀ δ₁) (min δ₂ δ₃), lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ hδ₃),
    fun h hf hh hA hz Δ => ?_⟩
  have hw := hwind h (hf.mono ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hadm, hbound⟩ := h₁ h (hf.mono ((min_le_left _ _).trans (min_le_right _ _))) hw
  let D := hw.isSmallTranslate.diagram hd (firstIndices k (s + 1)) (hw.isPreconnected _) F.z
    (hw.z_notMem _)
  intro P hP O hO
  have hgen : ∀ Δ' : AnalyticData D, _ := fun Δ' => holdsForGenericPath_both (hP Δ')
    (holdsForGenericPath_both (h₂ h (hf.mono ((min_le_right _ _).trans (min_le_left _ _))) hw Δ')
      (Q := fun J => D.IsMinusRegular 3 J)
      (let ⟨G, hG, hd, hG'⟩ :=
        Δ'.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
      ⟨G, hG, hd, fun J hJ => (hG' J hJ).2⟩))
  obtain ⟨J, hJO, hJ, ⟨hP', hT, hreg⟩, hr⟩ :=
    h₃ h (hf.mono ((min_le_right _ _).trans (min_le_right _ _))) hw Δ _ hgen O hO
  refine ⟨J, hJO, hJ, hP', fun x hx => ?_⟩
  intro G' _
  classical
  obtain ⟨hl, hdeg⟩ := hbound x hx
  exact hasTwoClasses_twistedMatrix_of_faces F hd hs (N := N) (B := B) (C := C) (l := (N : ℤ) - 1)
      (by omega)
    (by omega) (by omega) hw Δ hadm hJ hreg hx hl hdeg
    (hT x hx _ (.inl rfl)) (hT x hx _ (.inr rfl)) (hr x hx)

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
