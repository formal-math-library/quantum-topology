/-
Surgeries on either side of a pair of handlebodies commute.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.CommonWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LowerSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryRights

/-!
# Surgeries on either side

A surgery changes the first handlebody of a pair and another one the second handlebody.  The
morphisms of the surgeries commute when the windings that die on both sides after the second one die
on both sides after the two, and those that die after the first one come from windings which die
before it or after the two.

## Main results

* `FurtherProofs.FloerNaturality.haveSquares_of_isSurgery`: the triangle maps;
* `FurtherProofs.FloerNaturality.lowerSurgeryHom_comp_upperSurgeryHom`: the morphisms.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- Where common windings come from, read on a Riemann surface. -/
theorem Body.CommonFrom.familySpan_le {V X Y Z : Body F} (h : V.CommonFrom X Y Z) {N : ℕ}
    {D : MultiDiagram N} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {i j l o : Fin N}
    (hV : V.IsReadBy d (D.curve i)) (hX : X.IsReadBy d (D.curve l)) (hY : Y.IsReadBy d (D.curve j))
    (hZ : Z.IsReadBy d (D.curve o)) : familySpan D i ⊓ familySpan D l ≤
      familySpan D i ⊓ familySpan D l ⊓ familySpan D j ⊔
        familySpan D i ⊓ familySpan D l ⊓ familySpan D o := by
  rintro L ⟨hi, hl⟩
  obtain ⟨A, hA, B, hB, e⟩ :=
    Submodule.mem_sup.1 (h ⟨hV.mem_windingSpan_iff.1 hi, hX.mem_windingSpan_iff.1 hl⟩)
  have key (M : H1 F →ₗ[ℤ] ℤ) : ∃ M₀ : H1 D.Surface →ₗ[ℤ] ℤ,
      M₀.comp (pullback (d.toHomeomorph : C(D.Surface, F))) = M :=
    ⟨M.comp (pullback (d.symm.toHomeomorph : C(F, D.Surface))), LinearMap.ext fun u =>
      congrArg M ((pullbackEquiv d.toHomeomorph).symm_apply_apply u)⟩
  obtain ⟨A, rfl⟩ := key A
  obtain ⟨B, rfl⟩ := key B
  obtain rfl : A + B = L :=
    (LinearMap.cancel_right (pullbackEquiv d.toHomeomorph).surjective).1 e
  exact Submodule.add_mem_sup
    ⟨⟨hV.mem_windingSpan_iff.2 hA.1.1, hX.mem_windingSpan_iff.2 hA.1.2⟩,
      hY.mem_windingSpan_iff.2 hA.2⟩
    ⟨⟨hV.mem_windingSpan_iff.2 hB.1.1, hX.mem_windingSpan_iff.2 hB.1.2⟩,
      hZ.mem_windingSpan_iff.2 hB.2⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Multi

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  (hk : D.k = 1) (hd : F.IsReadOn (D.w m) d) (hadm : D.IsAdmissible) {V V' X X' : Body F}
  {i j l o : Fin N} (hV' : V'.IsReadBy d (D.curve i)) (hV : V.IsReadBy d (D.curve j))
  (hX : X.IsReadBy d (D.curve l)) (hX' : X'.IsReadBy d (D.curve o)) {hij : i ≠ j} {hjl : j ≠ l}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {hlo : l ≠ o}
include hk hd hadm hV' hV hX hX'

/-- **Triangle maps of surgeries on either side** commute. -/
theorem haveSquares_of_isSurgery (h₁ : IsSurgery X V V') (h₂ : IsSurgery V' X X')
    (h₃ : IsSurgery V X X') (h₄ : IsSurgery X' V V') (hA : V'.CommonFrom X V X')
    (hB : V.windings ⊓ X'.windings ≤ V'.windings) {f : Flavour} {S : MarkedSurface D.Surface}
    {Δ : MultiAnalyticData D} :
    HaveSquares hij hjl hil hjo hio hlo m f (torsionGenerators D m j l) (torsionGenerators D m i l)
      (torsionGenerators D m j o) (torsionGenerators D m i o) S Δ := by
  have ht := h₁.symm.haveTops hk hadm hd (T := {i}) (T' := {j}) (by rintro _ rfl; exact hV')
    (by rintro _ rfl; exact hV) S Δ
  have hu := h₂.haveTops hk hadm hd (T := {l}) (T' := {o}) (by rintro _ rfl; exact hX)
    (by rintro _ rfl; exact hX') S Δ
  have hV' := hV'.marked S
  have hV := hV.marked S
  have hX := hX.marked S
  have hX' := hX'.marked S
  intro R P' P W
  rw [image_markedPoint_torsionGenerators m hjl S, image_markedPoint_torsionGenerators m hil S,
    image_markedPoint_torsionGenerators m hjo S, image_markedPoint_torsionGenerators m hio S]
  intro φ φ' ψ ψ' hR hP' hP hW hφ hφ' hψ hψ'
  exact comp_comm_of_torsion (D := markedMulti D S) hk (isAdmissible_marked hadm S)
    (hasPairRelations_reverse (h₁.hasPairRelations _ hX hV hV'))
    (h₂.hasPairRelations _ hV' hX hX') (h₃.hasPairRelations _ hV hX hX')
    (hasPairRelations_reverse (h₄.hasPairRelations _ hX' hV hV'))
    (hA.familySpan_le hV' hX hV hX')
    (fun L hL => hV'.mem_windingSpan_iff.2 (hB ⟨hV.mem_windingSpan_iff.1 hL.1,
      hX'.mem_windingSpan_iff.1 hL.2⟩))
    (fun hQ => ht i rfl j rfl hij _ hQ) (fun hQ => hu l rfl o rfl hlo _ hQ) hR hP' hP hW hφ hφ' hψ
    hψ'

end Multi

variable {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {f : Flavour}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **Surgeries on either side** of a pair of handlebodies commute. -/
theorem lowerSurgeryHom_comp_upperSurgeryHom {P Q P' Q' : BodyPair F} (h₁ : P.IsLowerSurgery Q)
    (h₂ : Q.IsUpperSurgery Q') (h₃ : P.IsUpperSurgery P') (h₄ : P'.IsLowerSurgery Q')
    (hA : Q.lower.CommonFrom Q.upper P.lower Q'.upper)
    (hB : P'.lower.windings ⊓ P'.upper.windings ≤ Q'.lower.windings) (v : PairVertex d m f P)
    (w : PairVertex d m f Q) (w' : PairVertex d m f P') (u : PairVertex d m f Q') :
    lowerSurgeryHom hk hd h₁ v w ≫ upperSurgeryHom hk hd h₂ w u =
      upperSurgeryHom hk hd h₃ v w' ≫ lowerSurgeryHom hk hd h₄ w' u := by
  obtain ⟨V, X, Λ, hV, hX, hΛ⟩ := P
  obtain ⟨V', X₁, Λ₁, hV', hX₁, hΛ₁⟩ := Q
  obtain ⟨V₁, X', Λ₂, hV₁, hX', hΛ₂⟩ := P'
  obtain ⟨V₂, X₂, Λ₃, hV₂, hX₂, hΛ₃⟩ := Q'
  obtain rfl : X₁ = X := h₁.upper_eq
  obtain rfl : V₁ = V := h₃.lower_eq
  obtain rfl : V₂ = V' := h₂.lower_eq
  obtain rfl : X₂ = X' := h₄.upper_eq
  have hβ : ∀ i, MOV.IsSystem {E.w m} ((![bodyCircles d m V₂, bodyCircles d m V₁,
      bodyCircles d m X₁, bodyCircles d m X₂] : Fin 4 → CircleFamily E) i) := fun i => by
    fin_cases i
    exacts [(bodyCircles_spec hk hd hV').1, (bodyCircles_spec hk hd hV).1,
      (bodyCircles_spec hk hd hX).1, (bodyCircles_spec hk hd hX').1]
  obtain ⟨a', a, b, b', hg⟩ := exists_isAdmissibleQuadruple hk hβ (i := 0) (j := 1) (l := 2)
    (o := 3) (by decide)
  obtain ⟨hc, hadm, hj⟩ := id hg
  have hr := Body.isReadBy_of_bodyCircles hk hd hV' (hc.isDiagramFamily 0) (hj 0)
  have hr₁ := Body.isReadBy_of_bodyCircles hk hd hV (hc.isDiagramFamily 1) (hj 1)
  have hr₂ := Body.isReadBy_of_bodyCircles hk hd hX (hc.isDiagramFamily 2) (hj 2)
  have hr₃ := Body.isReadBy_of_bodyCircles hk hd hX' (hc.isDiagramFamily 3) (hj 3)
  obtain ⟨Δ⟩ := hc.multi.nonempty_multiAnalyticData
  let Z := MarkedSurface.refl E.Surface
  obtain ⟨T, hT⟩ := exists_regularPath (D := hc.multi) (markedMultiData Z Δ)
    (show (0 : Fin 4) ≠ 1 by decide)
  obtain ⟨W, hW⟩ := exists_regularPath (D := hc.multi) (markedMultiData Z Δ)
    (show (2 : Fin 4) ≠ 3 by decide)
  obtain ⟨θ, hθ⟩ := h₁.isSurgery.symm.haveTops (D := hc.multi) hk hadm hd (T := {0}) (T' := {1})
    (by rintro _ rfl; exact hr) (by rintro _ rfl; exact hr₁) Z Δ 0 rfl 1 rfl (by decide) T hT
  obtain ⟨θ', hθ'⟩ := h₂.isSurgery.haveTops (D := hc.multi) hk hadm hd (T := {2}) (T' := {3})
    (by rintro _ rfl; exact hr₂) (by rintro _ rfl; exact hr₃) Z Δ 2 rfl 3 rfl (by decide) W hW
  have H := haveSquares_of_isSurgery (D := hc.multi) (i := 0) (j := 1) (l := 2) (o := 3)
    (hij := by decide) (hjl := by decide) (hil := by decide) (hjo := by decide) (hio := by decide)
    (hlo := by decide) hk hd hadm hr hr₁ hr₂ hr₃ h₁.isSurgery h₂.isSurgery h₃.isSurgery h₄.isSurgery
    hA hB (f := f) (S := Z) (Δ := Δ)
  rw [← h₁.left.gens_eq hk hd hc (by decide) (hj 1) (hj 2),
    ← h₁.right.gens_eq hk hd hc (by decide) (hj 0) (hj 2),
    ← h₃.right.gens_eq hk hd hc (by decide) (hj 1) (hj 3),
    ← h₄.right.gens_eq hk hd hc (by decide) (hj 0) (hj 3)] at H
  have k₁ := isLowExchangeClass_isLowSurgeryFamily hk hd h₁
  have k₂ := isExchangeClass_isSurgeryFamily (f := f) hk hd h₂
  have k₃ := isExchangeClass_isSurgeryFamily (f := f) hk hd h₃
  have k₄ := isLowExchangeClass_isLowSurgeryFamily hk hd h₄
  exact lowExchangeHom_comp_exchangeHom k₁ k₂ k₃ k₄ hc
    (hg.triple hk (i := 2) (j := 1) (l := 0) (by decide) (by decide) (by decide))
    (hg.triple hk (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide))
    (hg.triple hk (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide))
    (hg.triple hk (i := 3) (j := 1) (l := 0) (by decide) (by decide) (by decide)) H hT hθ hW hθ' v w
    w' u

end FurtherProofs.FloerNaturality
