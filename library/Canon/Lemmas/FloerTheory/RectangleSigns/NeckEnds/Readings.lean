/-
The glued zeros at a neck as readings of rectangles with bijective linearisation at fixed height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.GluedSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndRegular

/-!
# Readings at a neck

A zero of the glued equation of two pieces that reads a rectangle is, with the two punctures
written as those of the strip of that height, a reading of the rectangle in the glued chart family
at band shift zero, whose linearisation in the sections is the linearisation at fixed height.  So
the direction at the glued zeros is the sign of the bijective linearisation, as soon as a
coordinate times that sign grows with the height at every such reading.

## Main definitions

* `FloerTheory.RectangleSigns.IsHeightDirected`: the height has the sign of the bijective slice.
* `FloerTheory.RectangleSigns.HasNeckSign`: the sign of the slices at the glued zeros.

## Main results

* `FloerTheory.RectangleSigns.exists_isRectangleReading_of_glued`: the reading.
* `FloerTheory.RectangleSigns.isDirectedNeck_of_readings`: the direction from the sign.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured

noncomputable section

namespace FloerTheory.RectangleSigns

section Definitions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c e : Fin d → Circle → S) (J : RectangleFields S d)
  (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))

/-- At each reading above the height a fifth with bijective slice the sign of the border without
unknown and equation, times a coordinate of `C`, grows with the height. -/
def IsHeightDirected (C : Set (Set M × (M → ℝ))) (sgn : RectangleSignFunction S d) : Prop :=
  ∀ (q : M) (t : ℝ) (hh : 1 / 5 ≤ t) Φ Ψ (δ : ℝ) (ξ : RectangleW d hh), 1 / 5 < q.1.1 →
    IsRectangleReading a b c e J q.1 hh Φ Ψ δ ξ →
    Function.Bijective (sliceLinearization J hh Φ δ ξ) →
    ∃ f ∈ C, q ∈ f.1 ∧ ∃ V ∈ 𝓝 q, ∀ w ∈ V, ∀ w' ∈ V, w.1.1 < w'.1.1 →
      (sgn t hh Φ δ ξ emptyColumns : ℝ) * f.2 w <
        sgn t hh Φ δ ξ emptyColumns * f.2 w'

/-- The bijective slices at the zeros of the glued equation that are close to the spliced section
and read members of `M` have the sign `σ`. -/
def HasNeckSign (sgn : RectangleSignFunction S d)
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ)
    (K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (r : ℝ)
    (Q : Bool → PuncturedPiece (CR.realSubspace d) isSpaced_zero 4 (Fin 0 → ℝ)) (σ : ℤ) : Prop :=
  ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀,
    ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
      (ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) 4)
      (hh : 1 / 5 ≤ 2 * T) (ξ' : RectangleW d hh) (q : M),
    q.1.1 = 2 * T → (∀ x, ‖rep ξ x‖ ≤ r) → gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 →
    ‖ξ - gluedSection Q hN‖ ≤ δ → rep ξ' = rep ξ →
    IsRectangleReading a b c e J q.1 hh (glueTop T Φ₁ Φ₂) (glueTop T Ψ₁ Ψ₂) 0 ξ' →
    Function.Bijective (sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 ξ') →
    sgn (2 * T) hh (glueTop T Φ₁ Φ₂) 0 ξ' emptyColumns = σ

end Definitions

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {TJ : ℝ}
  {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
  {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  {Q : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)}
  {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ y₂ v}

/-- **The reading at a glued zero.**  The section, on the strip with the punctures of the height,
reads the rectangle in the glued chart family; its slice is bijective with that of the glued
equation. -/
theorem exists_isRectangleReading_of_glued
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P ς)
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z)
    (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
      Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q) :
    ∃ T₁ : ℝ, ∀ T > T₁, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
      (ξ : PuncturedSections D.d (hN.isSpaced fun _ => isSpaced_zero) 4)
      (a : ↥(rectangleModuli J k)), a.1.1 = 2 * T → (∀ q, ‖rep ξ q‖ ≤ ρ / 2) →
      gluedEquation Φ₁ Φ₂ (K T) T ξ = 0 →
      (∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
        glueTop T Φ₁ Φ₂ (q, rep ξ q) = stripForm a.1.2 q) →
      Function.Bijective ((fderiv ℝ (puncturedMap
          (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (PuncturedSections D.d (hN.isSpaced fun _ => isSpaced_zero) 4))) →
      ∃ (hh : 1 / 5 ≤ 2 * T) (ξ' : RectangleW D.d hh), rep ξ' = rep ξ ∧
        IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J a.1 hh
          (glueTop T Φ₁ Φ₂) (glueTop T Ψ₁ Ψ₂) 0 ξ' ∧
        Function.Bijective (sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 ξ') := by
  have hρ : ρ / 2 < ρ := half_lt_self h.joined.fst.radius_pos
  refine ⟨max TJ (max (R + 1) 1), fun T hT hN ξ a hL hξr hξ0 hξu hbij => ?_⟩
  obtain ⟨hTJ, hTR, hT1⟩ : TJ < T ∧ R + 1 < T ∧ 1 < T := by
    simpa only [gt_iff_lt, max_lt_iff] using hT
  have hh : 1 / 5 ≤ 2 * T := by linarith
  have hC' : gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T = {0, 2 * T} := by
    ext c
    simp [gluePunctures]
  -- the same section with the punctures written as a pair
  have key : ∀ (C : Finset ℝ) (hC : IsSpaced C), C = {0, 2 * T} →
      ∀ ξ : PuncturedSections D.d hC 4, (∀ q, ‖rep ξ q‖ ≤ ρ / 2) →
      puncturedMap (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
        (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T) (0, ξ) = 0 →
      (∀ q ∈ puncturedStrip C, glueTop T Φ₁ Φ₂ (q, rep ξ q) = stripForm a.1.2 q) →
      Function.Bijective ((fderiv ℝ (puncturedMap
          (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (PuncturedSections D.d hC 4))) →
      ∃ ξ' : RectangleW D.d hh, rep ξ' = rep ξ ∧
        IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J a.1 hh
          (glueTop T Φ₁ Φ₂) (glueTop T Ψ₁ Ψ₂) 0 ξ' ∧
        Function.Bijective (sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 ξ') := by
    rintro _ hC rfl ξ hξr hξ0 hξu hbij
    rw [← rectangleStrip_eq] at hξu
    have hmap : puncturedMap (hC := hC) (p := (4 : ℝ≥0∞))
        (triangleLead (glueTop T Φ₁ Φ₂) fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (2 * T, z))
        (triangleZero (glueTop T Φ₁ Φ₂) fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (2 * T, z)) =
        puncturedMap (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T) := by
      have hdom : ∀ q ∈ puncturedStrip ({0, 2 * T} : Finset ℝ),
          J (2 * T, trianglePoint q) = K T (trianglePoint q) := fun q hq => by
        rw [← rectangleStrip_eq] at hq
        refine hJT T hTJ _ ⟨by linarith, StripDisc.stripMap_mem_closedBall (by simpa using hq.1.1),
          stripMap_notMem_rectangleCorners hq.1.1 fun hs => ?_⟩
        exact ⟨fun ht => hq.2 (Or.inl (Prod.ext hs ht)), fun ht => hq.2 (Or.inr (Prod.ext hs ht))⟩
      refine Punctured.puncturedMap_congr (fun q hq => funext fun z => ?_)
        fun q hq => funext fun z => ?_
      · simp only [triangleLead, hdom q hq]
      · simp only [triangleZero, hdom q hq]
    obtain ⟨hL0, hu, hf, -⟩ := a.2
    have hchart := h.joined.isRectangleChart_glue (T := T) (by linarith)
    have hrad : 0 < bandRadius (2 * T) := bandRadius_pos (by linarith)
    obtain ⟨R', hab⟩ := hcoef x₁ y₁ y₂ v (2 * T) hh _ _ _ _ _ _ hchart univ _ isOpen_univ
      (hJ.isSmoothRectangleFamilies 0)
    have hmem : (((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), ξ) ∈
        puncturedDomain (hC := hC) (p := (4 : ℝ≥0∞))
          (univ ×ˢ Ioo (-bandRadius (2 * T)) (bandRadius (2 * T))) ρ :=
      ⟨mk_mem_prod (mem_univ _) ⟨neg_lt_zero.2 hrad, hrad⟩, ρ / 2, hρ, hξr⟩
    have hd : DifferentiableAt ℝ (rectangleEquation (hC := hC) (p := (4 : ℝ≥0∞)) (2 * T)
        (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ) :=
      (contDiffAt_rectangleEquation (by norm_num) (by norm_num) hab hmem).differentiableAt
        (by simp)
    have hslice := fderiv_rectangleEquation_section hd
    rw [hmap] at hslice
    have hsl : sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 ξ =
        (fderiv ℝ (puncturedMap
          (triangleLead (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)
          (triangleZero (glueTop T Φ₁ Φ₂) fun _ : EuclideanSpace ℝ (Fin 0) => K T)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (PuncturedSections D.d hC 4)) := by
      rw [← hslice]
      refine ContinuousLinearMap.ext fun η => ?_
      simp [sliceLinearization, heightLinearization]
      rfl
    refine ⟨ξ, rfl, ⟨x₁, y₁, y₂, v, _, _, _, _, ?_, hchart, (by rw [hL, add_zero]),
      by simpa using hrad, isBandSection_zero.2 ⟨⟨ρ / 2, hρ, fun q _ => hξr q⟩,
        fun q hq => (hξu q hq).symm⟩, ?_⟩, hsl ▸ hbij⟩
    · exact ⟨hL0, hu, hf⟩
    · rw [rectangleEquation_zero, hmap]
      exact hξ0
  exact ⟨hh, key _ _ hC' ξ hξr hξ0 hξu hbij⟩

variable {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))}
  {sgn : RectangleSignFunction D.Surface D.d} {σ : ℤ}

/-- **The direction is the sign of the linearisation at the glued zeros.**  If at every reading
with bijective slice the sign of the border without unknown and equation times a coordinate grows
with the height, and at the glued zeros that sign is `σ`, then the neck is directed by `σ`. -/
theorem isDirectedNeck_of_readings
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P ς)
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z)
    (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
      Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
    (hgrow : IsHeightDirected (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
      (rectangleModuli J k) C sgn)
    (hlaw : HasNeckSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J (rectangleModuli J k)
      sgn Φ₁ Φ₂ Ψ₁ Ψ₂ K (ρ / 2) Q σ) :
    IsDirectedNeck C (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) Φ₁ Φ₂ K (ρ / 2)
      Q σ := by
  obtain ⟨T₁, hT₁⟩ := exists_isRectangleReading_of_glued Δ hcoef hJ hJT h (k := k)
  obtain ⟨δ, hδ, T₀, hT₀⟩ := hlaw
  refine ⟨δ, hδ, max T₀ (max T₁ 1), fun T hT hN ξ a hL hξr hξ0 hξd hξu hbij => ?_⟩
  obtain ⟨hT', hT'', hT1⟩ : T₀ < T ∧ T₁ < T ∧ 1 < T := by
    simpa only [gt_iff_lt, max_lt_iff] using hT
  obtain ⟨hh, ξ', hrep, hread, hbij'⟩ := hT₁ T hT'' hN ξ a hL hξr hξ0 hξu hbij
  obtain rfl := hT₀ T hT' hN ξ hh ξ' a hL hξr hξ0 hξd hrep hread hbij'
  exact hgrow a _ hh _ _ 0 ξ' (by linarith [show a.1.1 = 2 * T from hL]) hread hbij'

end FloerTheory.RectangleSigns

end
