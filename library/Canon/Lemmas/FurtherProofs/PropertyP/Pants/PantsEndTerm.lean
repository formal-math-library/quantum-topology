/-
The slice term of the ends of the product of pants and a double torus as a perturbation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LayerSum
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsTerm

/-!
# The slice term of the ends as a perturbation

## Main results

* `FurtherProofs.PropertyP.exists_isEndTerm_pantsTerm`: the perturbation.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The values of the function of the points with given values in coordinates. -/
theorem coordinateWeight_mem {N F G : Type*} [Group G] [MulAction G N] {c : F → N} {D : Set F}
    {W : F → ℝ} {s : Set ℝ} (h0 : 0 ∈ s) (hW : ∀ x, W x ∈ s) (y : N) :
    coordinateWeight G c D W y ∈ s := by
  rw [coordinateWeight]
  split_ifs with h
  exacts [hW _, h0]

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {d d' : Fin 3 → Fin 3 → Fin 2 → ℤˣ}
  {p q : (l : Fin 3) → ℝ × ℂ → (circleProductRoots α l).Cover} {κ : Fin 2 → ℝ → ℝ → ℝ}
  (hN : ∀ l, IsFramedNeck (𝓡 3) ((circleProductRoots α l).liftFrame (circleProductFrame n u))
    pairTwist (d l) (d' l) (p l) (q l))
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((endRoots α).liftFrame (endSlicesFrame n u)) univ) (hκ : IsLoopProfile κ)
  [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]

/-- **The function of the slice term** is not negative, if the profile is not positive. -/
theorem hasGradientBound_pantsTerm {b : ℝ} (hb : ∀ k t r, κ k t r ∈ Icc (-b) 0) :
    (pantsTerm hN hf hκ).HasGradientBound (12 * b) := by
  have h0 : (0 : ℝ) ∈ Icc (-b) 0 := ⟨(hb 0 0 0).1.trans (hb 0 0 0).2, le_rfl⟩
  have h1 : ∀ (z : Fin 3 × Fin 2) x, (pantsLayer hN hf hκ z.1 z.2).weight x ∈ Icc (-b) 0 :=
    fun z => coordinateWeight_mem h0 fun x => hb z.2 x.1 (loopPosition z.2 x.2)
  have h2 : ∀ z : Fin 3 × Fin 2, ((pantsLayer hN hf hκ z.1 z.2).sliceTerm
      (RootData.isTwist _ _)).HasGradientBound (2 * b * 1) := fun z =>
    ((pantsLayer hN hf hκ z.1 z.2).hasGradientBound (RootData.isTwist _ _) (c := 1) (W := b)
      zero_lt_one (fun x => (one_mul _).trans_le (h1 z x).2) fun x => (h1 z x).1.trans_eq
        (one_mul _).symm).congr fun A => (one_smul ℝ _).symm
  have h3 := SliceTerm.HasGradientBound.sum Finset.univ fun z _ => h2 z
  have h4 : (12 : ℝ) * b = (Finset.univ : Finset (Fin 3 × Fin 2)).card * (2 * b * 1) := by
    simp
    ring
  exact h4 ▸ h3

variable [MeasurableSpace (pantsRoots α).Cover] [BorelSpace (pantsRoots α).Cover]
  {Q : (endRoots α).Cover → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) (pantsRoots α).Cover} {ρ : ℝ → ℝ}

/-- **The slice term of the ends** is a perturbation. -/
theorem exists_isEndTerm_pantsTerm (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ)
    (h : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) (fun x => pantsTime (pantsProj x).1) Q j)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : tsupport ρ ⊆ Ioi 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) :
    ∃ P : Perturbation (I := 𝓡 4) ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist,
      P.IsEndTerm (pantsTerm hN hf hκ) (fun x => pantsTime (pantsProj x).1) Q j ρ ∧
        P.support ⊆ {x | 0 < pantsTime (pantsProj x).1} ∧
          ∀ f x, pantsTime (pantsProj x).1 ≤ 0 → P.majorant.toFun f x = 0 :=
  Perturbation.IsEndTerm.exists_sum _ fun z =>
    let ⟨P, hP, hP0, hP1⟩ := h.exists_isEndTerm_sliceTerm (isNeckTimeFunction_pantsTime hn) he hf
      (RootData.isTwist _ _) (RootData.isTwist _ _)
      (((hN z.1).isLoopCoordinates z.2).comp (isFrameEmbedding_endInclusion α z.1))
      ((isLoopWeight (hN z.1).isSheet_up hκ z.2).comp
        (isFrameEmbedding_endInclusion (n := n) (u := u) α z.1)) hρ hρ0 hρ1
    ⟨P, hP, hP0.subset, hP1⟩

end FurtherProofs.PropertyP
