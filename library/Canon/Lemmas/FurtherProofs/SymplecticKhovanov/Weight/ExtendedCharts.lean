/-
Chart families along the discs of a manifold, in an extension of it.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalMatrices

/-!
# Conditions in an extension of a manifold

An extension of a manifold carries the chart families along discs, and the linearised equations in
them are the same.  So a condition on the centre of a disc is cut out transversally in the extension
exactly when it is in the manifold.

## Main results

* `Manifold.IsChartExtension.isDiscChart_comp`, `Manifold.IsChartExtension.linearisation_comp`
* `SeidelSmith.PointCondition.isRegularAt_comp_iff`
-/

open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart linearisation chartLead chartZero)
open scoped Manifold ContDiff ENNReal

noncomputable section

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

namespace Manifold.IsChartExtension

variable {j : M → X} (hj : IsChartExtension (Fin d → ℂ) j)
include hj

/-- The derivative of a map into the manifold, also where the map is not differentiable. -/
theorem flatDeriv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : G → M) (x : G) :
    GLUB.flatDeriv (E := Fin d → ℂ) (j ∘ f) x = GLUB.flatDeriv f x := by
  have : Nonempty M := ⟨f x⟩
  by_cases hf : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) f x
  · exact ((hj.hasMFDerivAt (f x)).comp x hf.hasMFDerivAt).mfderiv
  · have h' : ¬MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) (j ∘ f) x := fun h => hf (by
      have h1 := ((hj.contMDiffOn_symm ∞).contMDiffAt
        (hj.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self (f x)))).mdifferentiableAt
          (I := 𝓘(ℝ, Fin d → ℂ)) (by simp)
      have h2 := MDifferentiableAt.comp x h1 h
      have e : (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm ∘ (j ∘ f) = f :=
        funext fun y => hj.isOpenEmbedding.toOpenPartialHomeomorph_left_inv j
      rwa [e] at h2)
    exact (mfderiv_zero_of_not_mdifferentiableAt h').trans
      (mfderiv_zero_of_not_mdifferentiableAt hf).symm

/-- **The linearised equation** at a section does not change in the extension. -/
theorem linearisation_comp {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → M)
    (A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (ξ : StripSections d p) :
    linearisation (j ∘ Φ) A ξ = linearisation Φ (restrictPath j A) ξ := by
  have hf (q) : GLUB.fibreDeriv (j ∘ Φ) q = GLUB.fibreDeriv Φ q :=
    congrArg (ContinuousLinearMap.comp · _) (hj.flatDeriv_comp Φ q)
  have hb (q) : GLUB.baseDeriv (j ∘ Φ) q = GLUB.baseDeriv Φ q :=
    congrArg (ContinuousLinearMap.comp · _) (hj.flatDeriv_comp Φ q)
  have h1 : (chartLead (j ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => A) =
      chartLead Φ fun _ => restrictPath j A := funext fun q => funext fun z => by
    simp only [chartLead, GLUB.chartA, hf]
    rfl
  have h2 : (chartZero (j ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => A) =
      chartZero Φ fun _ => restrictPath j A := funext fun q => funext fun z => by
    simp only [chartZero, GLUB.chartB, hf, hb]
    rfl
  rw [linearisation, linearisation, h1, h2]

/-- **The chart families along discs** of the manifold are chart families in the extension. -/
theorem isDiscChart_comp {Tα Tβ : Set M} {x y : M} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → M}
    {Ψ : (ℝ × ℝ) × M → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × M)}
    {ρ R : ℝ} (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    ∃ Ψ' W', IsDiscChart (j '' Tα) (j '' Tβ) (j x) (j y) (j ∘ Φ) Ψ' V W' ρ R := by
  have : Nonempty M := ⟨x⟩
  have hi := hj.isOpenEmbedding.injective
  have hl (m : M) : (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm (j m) = m :=
    hj.isOpenEmbedding.toOpenPartialHomeomorph_left_inv j
  refine ⟨fun b => Ψ (b.1, (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm b.2),
    Prod.map id j '' W, ?_⟩
  exact
    { radius_pos := h.radius_pos
      time_nonneg := h.time_nonneg
      isOpen_source := h.isOpen_source
      isOpen_target := (Topology.IsOpenEmbedding.id.prodMap hj.isOpenEmbedding).isOpenMap _
        h.isOpen_target
      subset_source := h.subset_source
      contMDiffOn := (hj.contMDiff ∞).comp_contMDiffOn h.contMDiffOn
      isInvertible := fun q hq => by
        rw [GLUB.fibreDeriv, hj.flatDeriv_comp]
        exact h.isInvertible q hq
      contMDiffOn_inverse := by
        refine h.contMDiffOn_inverse.comp (contMDiffOn_fst.prodMk
          ((hj.contMDiffOn_symm ∞).comp contMDiffOn_snd ?_)) ?_
        · rintro _ ⟨b, -, rfl⟩
          exact mem_range_self b.2
        · rintro _ ⟨b, hb, rfl⟩
          change (b.1, _) ∈ W
          rwa [Prod.map_snd, hl]
      left_inv := fun q hq => ⟨⟨_, (h.left_inv q hq).1, rfl⟩, by
        simpa [hl] using (h.left_inv q hq).2⟩
      right_inv := by
        rintro _ ⟨b, hb, rfl⟩
        simpa [hl] using ⟨(h.right_inv b hb).1, congrArg j (h.right_inv b hb).2⟩
      static_pos := fun q t hq h1 h2 =>
        ⟨(h.static_pos q t hq h1 h2).1, congrArg j (h.static_pos q t hq h1 h2).2⟩
      static_neg := fun q t hq h1 h2 =>
        ⟨(h.static_neg q t hq h1 h2).1, congrArg j (h.static_neg q t hq h1 h2).2⟩
      zero_pos := fun p hp hR => congrArg j (h.zero_pos p hp hR)
      zero_neg := fun p hp hR => congrArg j (h.zero_neg p hp hR)
      edge_zero := fun t v hv => hi.mem_set_image.trans (h.edge_zero t v hv)
      edge_one := fun t v hv => hi.mem_set_image.trans (h.edge_one t v hv) }

end Manifold.IsChartExtension

namespace SeidelSmith.PointCondition

open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)

/-- **A condition on the centre of a disc** is cut out transversally in an extension exactly when
it is in the manifold. -/
theorem isRegularAt_comp_iff [T2Space M] {j : C(M, X)} (hj : IsChartExtension (Fin d → ℂ) j)
    {Tα Tβ : Set M} (hT : IsStraightPair (d := d) Tα Tβ) {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hA : IsTamedPath (j '' Tα) (j '' Tβ) A) (hA' : IsTamedPath Tα Tβ (restrictPath j A))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : M}
    {w : C(closedBall (0 : ℂ) 1, M)} (hw : IsDiscBetween Tα Tβ (restrictPath j A) x y w)
    {h : PointCondition d X} {h' : PointCondition d M}
    (hf : h.form (j (stripForm w centre)) = h'.form (stripForm w centre)) :
    h.IsRegularAt p (j '' Tα) (j '' Tβ) A (j x) (j y) (j.comp w) ↔
      h'.IsRegularAt p Tα Tβ (restrictPath j A) x y w := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ :=
    hT.exists_sectionChart hA' p hw.left_mem hw.right_mem hw.isWhitneyDisk hw.isHolomorphicDisk
  obtain ⟨Ψ', W', hΦ'⟩ := hj.isDiscChart_comp hΦ
  have hc (q) : stripForm (j.comp w) q = j (stripForm w q) :=
    MaslovTransport.diskExtension_comp _ w _
  have hξ' : TR.IsSectionOf (j ∘ Φ) ρ ξ (j.comp w) :=
    ⟨hξ.1, fun q hq => (hc q).trans (congrArg j (hξ.2 q hq))⟩
  have hi := hj.isOpenEmbedding.injective
  have hd : IsDiscBetween (j '' Tα) (j '' Tβ) A (j x) (j y) (j.comp w) :=
    isDiscBetween_of_isWhitneyDisk ((isWhitneyDisk_comp_iff hi).2 (by
      rw [preimage_image_eq _ hi, preimage_image_eq _ hi]
      exact hw.isWhitneyDisk)) ((isHolomorphicDisk_comp_iff hj.isSmoothEmbedding
        hj.intertwinesPaths_restrictPath).2 hw.isHolomorphicDisk)
  have hb : GLUB.fibreDeriv (j ∘ Φ) (centre, CR.rep ξ centre) =
      GLUB.fibreDeriv Φ (centre, CR.rep ξ centre) :=
    congrArg (ContinuousLinearMap.comp · _) (hj.flatDeriv_comp Φ _)
  constructor <;> intro hr
  · refine h'.isRegularAt_of_chart hT hA' hp hp' hw hΦ hξ ?_
    have h1 := hr _ _ _ _ _ _ hΦ' ξ hξ'
    rwa [hj.linearisation_comp, hc, hf, hb] at h1
  · refine h.isRegularAt_of_chart (hj.isStraightPair_image hT) hA hp hp' hd hΦ' hξ' ?_
    rw [hj.linearisation_comp, hc, hf, hb]
    exact hr _ _ _ _ _ _ hΦ ξ hξ

end SeidelSmith.PointCondition
