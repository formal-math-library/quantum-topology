/-
Codes of nice bordered diagrams are circle codes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.Export
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.AnalyticSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Rectangles
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Taming.Exists
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Taming.Splitting

/-!
# Circle codes of nice bordered diagrams

A bordered diagram of a smooth manifold is carried to a tame one, which splits, so an analytic
diagram of the torus has its code.  If the diagram is nice, so is the analytic one, and the
corners of each of its regions off the base point form one face.  So every code of a nice bordered
diagram is a circle code.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.CircleCode`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.isCircleCode_of_isNiceBorderedDiagram`: the circle code.
-/

open Set Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open scoped Manifold ContDiff
open FurtherProofs.ImmersedCurves FloerTheory.BorderedUniqueness
  FloerTheory.BorderedUniqueness.Stabilised FloerTheory.BorderedUniqueness.Stabilised.IsCodeEmbedding

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

namespace Stabilised.IsCodeEmbedding

variable {m m' g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
  {low' : Fin m' → Fin g ⊕ Fin 2} {up' : Fin m' → Fin (g + 1)}
  {P' : Finset (Fin m' × ZMod 4)} {ι : Fin m → Fin m'} {r : Fin m → ZMod 4}
  (h : IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' ι r id id)

include h

/-- Without further circles every corner is a renamed one. -/
theorem cornerMap_surjective : Surjective (cornerMap ι r) := fun d => by
  obtain ⟨p, hp⟩ : d.1 ∈ range ι := by_contra fun hn => by
    obtain ⟨i, hi, -⟩ := h.further_low d.1 hn
    exact hi ⟨i, rfl⟩
  exact ⟨(p, d.2 - r p), by rw [← eq_cornerMap, hp]⟩

/-- The ends on α-curves correspond. -/
theorem isAlphaEnd_cornerMap (d : Fin m × ZMod 4) :
    IsAlphaEnd p₀' (cornerMap ι r d) ↔ IsAlphaEnd p₀ d := by
  simp only [IsAlphaEnd, cornerMap, ← h.extra, h.injective.eq_iff]
  refine or_congr Iff.rfl ?_
  rcases h.turn d.1 with e | e <;> rw [e]
  · rw [add_zero]
  · exact (by decide : ∀ k : ZMod 4, k + 2 = 0 ∨ k + 2 = 2 ↔ k = 0 ∨ k = 2) d.2

/-- A function of the faces that vanishes once read in the first code vanishes. -/
theorem eq_zero_of_comp {f : Fin m' × ZMod 4 → ℤ} (hf : f ∘ cornerMap ι r = 0) : f = 0 :=
  funext fun d => by
    obtain ⟨e, rfl⟩ := h.cornerMap_surjective d
    exact congrFun hf e

end Stabilised.IsCodeEmbedding

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] {φ : ℝ × ℝ → M} {g m : ℕ}
  {C U : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {w : M}

/-- **Every code of a nice bordered diagram is a circle code.** -/
theorem isCircleCode_of_isNiceBorderedDiagram
    (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hd : IsBorderedDiagramOf ((𝓡∂ 3).boundary M) φ g C U a b l)
    (h : IsBorderedCodeAt (C ∩ U) a b l p₀ edge low up P pt c w)
    (hn : IsNiceBorderedDiagram (C ∩ U) a b l) : IsCircleCode p₀ edge low up P := by
  obtain ⟨o, ho⟩ := exists_isBorderedManifold ho hφ
  obtain ⟨C', U', k, a', b', l', ht, ha, hb, hl⟩ := exists_isTameDiagram hφ hd
  obtain ⟨e, Hα, Hβ, hs⟩ := exists_isTopologicalSplitting hφ ht ha hb hl h
  obtain ⟨H, hg, γ, hH, -, hγ, hc, ⟨pt₁, c₁, w₁, -, h₁, -⟩, hn₁⟩ :=
    exists_analytic_of_isBorderedCode ho hd h hs
  subst hg
  replace hn₁ : IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ := hn₁ hn
  have hsmall : HasSmallFaces p₀ edge P := hasSmallFaces_of_isNiceBorderedDiagram hγ hc hn₁
  -- the code whose faces are seen
  obtain ⟨m₂, q, edge₂, low₂, up₂, P₂, pt₂, c₂, w₂, h₂, hs₂, hdisc, hface⟩ :=
    exists_isBorderedCodeAt_of_isNiceBordered H (isNiceBordered_of_isNiceBorderedDiagram hγ hn₁) hγ
  obtain ⟨C₂, U₂, a₂, b₂, l₂, hd₂, hM₂, -⟩ := exists_isBorderedDiagram hφ hH hγ ⟨pt₂, c₂, w₂, h₂⟩
  have hcircle : IsCircleCode q edge₂ low₂ up₂ P₂ :=
    isCircleCode_of_analytic H hγ h₂ hd₂.isBorderedDiagram hM₂ hs₂ hdisc fun y d d' hR hy hy' =>
      (hface y hR d hy d').2 hy'
  obtain ⟨ι, r, hι⟩ := Stabilised.exists_isCodeEmbedding_of_same hγ h₂ h₁
  exact
    { toIsLoopCode := isLoopCode_of_isBorderedCodeAt h hd.isBorderedDiagram hsmall
      up_edge := CodeGluing.up_edge h hd.isBorderedDiagram
      exists_straight := fun d e' hiff hlow hup => by
        refine CodeSquare.exists_straight_of_isBorderedCodeAt h hd.isBorderedDiagram ?_
        unfold CodeSquare.endKey
        by_cases hA : d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2
        · have hA' : e'.1 = p₀ ∨ e'.2 = 0 ∨ e'.2 = 2 := hiff.1 hA
          rw [if_pos hA, if_pos hA', hlow hA]
        · have hA' : ¬(e'.1 = p₀ ∨ e'.2 = 0 ∨ e'.2 = 2) := hA ∘ hiff.2
          rw [if_neg hA, if_neg hA', hup hA]
      alpha_complement := fun f hf hP he => hι.eq_zero_of_comp <| hcircle.alpha_complement _
        (fun d => by rw [comp_apply, comp_apply, ← hι.faceNext_cornerMap, hf])
        (fun d hd => hP _ ((hι.mem_iff d).2 hd)) fun d hd => by
          rw [comp_apply, comp_apply, ← hι.edge_eq]
          exact he _ (mt (hι.isAlphaEnd_cornerMap d).1 hd)
      beta_complement := fun f hf hP he => hι.eq_zero_of_comp <| hcircle.beta_complement _
        (fun d => by rw [comp_apply, comp_apply, ← hι.faceNext_cornerMap, hf])
        (fun d hd => hP _ ((hι.mem_iff d).2 hd)) fun d hd => by
          rw [comp_apply, comp_apply, ← hι.edge_eq]
          exact he _ ((hι.isAlphaEnd_cornerMap d).2 hd) }

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
