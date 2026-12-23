/-
Handleslides make unital triples.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideQuadrupleModels
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Proofs.SlideTopDegree
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PairProperties

/-!
# Unital triples of handleslides

The model of a handleslide gives a unital triple of a family, the old circles and the new ones, up
to isotopy.

## Main results

* `FurtherProofs.FloerNaturality.exists_isUnitalTriple_of_handleslide`: the triple.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Manifold3 FloerTheory.AbsoluteGrading FloerAnalysis.Isotopy
open RefinedNotions.SignedNaturality (IsJoinedPair)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {δ : PointedDegree} (hδ : IsMoveDegree δ)
  (hδ' : HasProductDegree δ)
include hδ hδ'

/-- **The unital triple of a handleslide**: families isotopic to a given one, the old circles and
the new ones. -/
theorem exists_isUnitalTriple_of_handleslide {E : PointedDiagram} (hk : E.k = 1)
    {v c c' : Fin E.d → Circle → E.Surface} (p : IsJoinedPair E v c) (p' : IsJoinedPair E v c')
    (hs : IsSmoothHandleslide (range E.w) c c') : ∃ (b : Fin 4 → Fin E.d → Circle → E.Surface)
      (h : AreFamilies E b), IsBlock h.multi ∧ IsSmoothCircleIsotopy (range E.w) v (b 0) ∧
        IsSmoothCircleIsotopy (range E.w) c (b 1) ∧ IsSmoothCircleIsotopy (range E.w) c' (b 2) ∧
          IsUnitalTriple δ E (b 0) (b 1) (b 2) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hfred : ∀ (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
        HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 (3 : ℝ≥0∞) ∧
        HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
            (complexStructurePath _) 1 (3 : ℝ≥0∞) := fun _ Δ _ _ _ h₁ h₂ h₃ =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' h₁ h₂ h₃ 1
  obtain ⟨B, η, a, hF, hX, h3, hη, h₀, h₁, h₂, hadm, hmodel⟩ := HS.exists_slideQuadrupleModel hp hp'
    hfred (fun F F' y y' hy hF hF' g C C' => areEquivalent_of_isIsotopic
      areEquivalentForGenericPaths_of_offCurves MinusMoves.holdsForGenericPath_hatSquare
      (fun M Δ u => Δ.holdsForGenericPaths_triangleFacts (z := u))
      (hasBandModels_of_fredholm hp hp' hfred) hy hF hF' g C C')
    (D := withCircles p.lower p.upper p.crosses) (D' := withCircles p'.lower p'.upper p'.crosses)
    (z := ∅) (z' := ∅) (Diffeomorph.refl 𝓘(ℂ) E.Surface ∞) (by simp) (image_id _) (by simp) rfl
    (by simpa using hs)
  have i₀ : IsSmoothCircleIsotopy (range E.w) v a := by simpa using h₀
  have i₁ : IsSmoothCircleIsotopy (range E.w) c B.coreCurve := by simpa using h₁
  have i₂ : IsSmoothCircleIsotopy (range E.w) c' B.slidFamily := by simpa using h₂
  have i₃ : IsSmoothCircleIsotopy (range E.w) B.coreCurve (B.translateCurve η) :=
    isSmoothCircleIsotopy_mono (B.isSmoothCircleIsotopy_translateCurve (by
      rw [abs_of_pos hη.1]
      linarith [hη.2])) subset_union_left
  have hA : AreFamilies E (B.families a η) := AreFamilies.of_withCircles (ha := p'.lower)
    (hb := p'.upper) (hx := p'.crosses) ⟨by norm_num, hF, hX,
      fun _ _ _ => circleSet_inter_eq_empty (HS.familiesQuadruple _ _ hF hX h3)⟩
  have hsys := fun {b : Fin E.d → Circle → E.Surface} (h : IsDiagramFamily E b) =>
    (isDiagramFamily_iff_isSystem hk).1 h
  have j₁ := p.joined.tail ⟨hsys p.upper, hsys (hA.isDiagramFamily 1), .inl i₁⟩
  have hjoin : ∀ i, MOV.SystemsJoined (range E.w) v (B.families a η i) := fun i => by
    fin_cases i
    exacts [.single ⟨hsys p.lower, hsys (hA.isDiagramFamily 0), .inl i₀⟩, j₁,
      p'.joined.tail ⟨hsys p'.upper, hsys (hA.isDiagramFamily 2), .inl i₂⟩,
      j₁.tail ⟨hsys (hA.isDiagramFamily 1), hsys (hA.isDiagramFamily 3), .inl i₃⟩]
  have hB : IsBlock hA.multi := ⟨hk, hadm, fun i j => (hjoin i).symm.trans (hjoin j)⟩
  obtain ⟨Δ⟩ := hA.multi.nonempty_multiAnalyticData
  obtain ⟨O, θ, θ', θ'', M, -, top, htop, hθ⟩ := hmodel Δ
  obtain ⟨hθt, hθd⟩ := hB.degree_corner_of_quadrupleModel hδ hδ' M
    (B.isTopOfDegree_of_isTopCorners hη subset_union_left hF hX h3 htop hθ) fun x y hx ht => by
      have key := hδ.slide E p'.lower p'.upper p'.crosses B η a top hA.isDiagramFamily hX hk
        subset_union_left hη htop (h3 0 1 2 (by decide) (by decide) (by decide))
        ⟨c, c', p.upper, p'.upper, i₁, hs, i₂⟩ x y 0 0 hx (hθ ▸ ht)
      exact sub_eq_zero.1 (key.trans (by norm_num))
  obtain ⟨P₁, P₂, P₃, r₁, r₂, r₃, hU⟩ := hB.exists_hasUnit_of_quadrupleModel hδ hδ' M hθt hθd
  exact ⟨_, hA, hB, i₀, i₁, i₂, (hA.isUnitalTriple_iff hδ hδ' hB (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) r₁ r₂ r₃).2 hU⟩

end FurtherProofs.FloerNaturality
