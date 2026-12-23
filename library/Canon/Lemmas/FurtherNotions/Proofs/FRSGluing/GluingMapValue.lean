/-
The gluing maps of a cut world sheet come from gluing cobordisms.
-/
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.Agreement

/-!
# The gluing maps of a cut world sheet come from gluing cobordisms

The gluing map of a cut world sheet comes from its double, cut twice, with balls in the spheres.
Such a map always belongs to pairs of caps and a gluing cobordism, and is its value.

## Main results

* `FurtherNotions.FRSGluing.exists_isFoldedCobordism_glue`: the hemispheres of a cut surface have a
  gluing cobordism.
* `FurtherNotions.FRSGluing.isCircleGluingMap_iff_exists`,
  `FurtherNotions.FRSGluing.isIntervalGluingMap_iff_exists`: the gluing maps are the values of the
  gluing cobordisms of the caps over the cut.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR TensorCat Set
open DefectTQFT DefectTQFT.FRS DefectTQFT.MappingCylinder
open DefectTQFT.RoundSphere
open FurtherTheory.FRSGluing
open scoped Manifold

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Cobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C}

/-- The map of a gluing cobordism is continuous off the open caps. -/
theorem continuousOn_of_isFoldedCobordism {P : ArcPairs Γ}
    {g : Γ.surface.carrier → E.surface.carrier} {N : DecoratedCobordism Γ E}
    (h : IsFoldedCobordism P g N) : ContinuousOn g P.openCapsᶜ := by
  obtain ⟨-, q, hq, -, -, -, hout, -⟩ := h
  have he : Topology.IsClosedEmbedding N.toBordismB.outEnd :=
    N.toBordismB.outEnd.continuous.isClosedEmbedding fun _ _ h =>
      congrArg Prod.snd (N.toBordismB.injective_outCollar h)
  refine he.isInducing.continuousOn_iff.2 ?_
  exact (hq.comp (continuous_const.prodMk continuous_id)).continuousOn.congr
    fun s hs => (hout s hs).symm

variable {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {K : CutPieces (M := E.surface) f ε Γ.surface} {colour : ι → Bool → C}

/-- **The hemispheres of a cut surface have a gluing cobordism.** -/
theorem exists_isFoldedCobordism_glue (hm : CutPieces.IsMarked (E := E) K (fun _ => false) colour)
    {n : ℕ} (σ : ι ≃ Fin n) (coupon : ∀ i, (colour i false)ᘁ ⟶ colour i true) :
    ∃ N, IsFoldedCobordism (T := E) (K.arcPairs hm σ coupon) (glue K) N := by
  obtain ⟨N, hw, q, hq, hs, heq, hin, hout, hsurj, hsm, hfig, δ, hδ, hcoup⟩ :=
    exists_isFoldedCobordism (isFolded_glue hm (colour := colour) σ coupon)
  have h1 := figure_reframeIn N Γ.finite_marks Γ.injOn_pt (sameRays_markedCut hm)
  have h2 := verticalFigure_withMarks (T := markedCut hm (fun _ => false) colour) Γ.finite_marks
    Γ.injOn_pt (sameRays_markedCut hm) fun t x => q (projIcc (0 : ℝ) 1 zero_le_one t, x)
  refine ⟨reframeIn N Γ.finite_marks Γ.injOn_pt (sameRays_markedCut hm), hw, q, hq, hs, heq, hin,
    hout, hsurj, hsm, ?_, δ, hδ, (congrArg Prod.snd h1).trans hcoup⟩
  refine (congrArg Prod.fst h1).trans (hfig.trans ?_)
  rw [← h2]
  rfl

end Cobordism

section Value

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  (Z : RTTheory k θ d) {ε : ℝ} {D : Double X}

/-- **The gluing maps for a circle are the values of the gluing cobordisms** of the caps over the
cut circle. -/
theorem isCircleGluingMap_iff_exists {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'}
    {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {D' : Double Y.sheet}
    {g : Z.obj D'.surface ⟶ Z.obj D.surface} :
    IsCircleGluingMap Z Y e e' D D' g ↔
      ∃ (P : ArcPairs D'.surface) (glue : _) (N : DecoratedCobordism D'.surface D.surface),
        Y.IsFoldedData θ e e' D D' P glue ∧ IsFoldedCobordism P glue N ∧ g = Z.map N := by
  refine ⟨fun hg => ?_, fun ⟨P, glue, N, hH, hN, hg⟩ => (isCircleGluingMap_iff Z hH hN).2 hg⟩
  obtain ⟨F, H, T, B, h1, h2, h3, hB, rfl⟩ := id hg
  obtain ⟨N, hN⟩ := exists_isFoldedCobordism_glue T.isMarked (Equiv.refl _)
    (circleCoupon (k := k) θ e e')
  have hH : Y.IsFoldedData θ e e' D D' _ _ :=
    (IsCirclePieces.isFoldedData_iff (K := T.pieces) ⟨h1, h2, h3⟩).2 ⟨rfl, fun n b p _ => rfl,
      fun n => rfl, continuousOn_of_isFoldedCobordism hN, fun x hx => glue_rest _ hx⟩
  exact ⟨_, _, N, hH, hN, (isCircleGluingMap_iff Z hH hN).1 hg⟩

/-- **The gluing maps for an interval are the values of the gluing cobordisms** of the caps over the
cut interval. -/
theorem isIntervalGluingMap_iff_exists {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    {Y : IntervalCut X f ε M N U U' ψ ψ'} {e : U ≅ U'ᘁ} {D' : Double Y.sheet}
    {g : Z.obj D'.surface ⟶ Z.obj D.surface} :
    IsIntervalGluingMap Z Y e D D' g ↔
      ∃ (P : ArcPairs D'.surface) (glue : _) (W : DecoratedCobordism D'.surface D.surface),
        Y.IsFoldedData θ e D D' P glue ∧ IsFoldedCobordism P glue W ∧ g = Z.map W := by
  refine ⟨fun hg => ?_, fun ⟨P, glue, W, hH, hW, hg⟩ => (isIntervalGluingMap_iff Z hH hW).2 hg⟩
  obtain ⟨F, H, T, B, h1, h2, h3, hB, rfl⟩ := id hg
  obtain ⟨W, hW⟩ := exists_isFoldedCobordism_glue T.isMarked (Equiv.ofUnique Unit (Fin 1))
    fun _ => (ribbonScalarDim k θ U)⁻¹ • e.inv
  have hH : Y.IsFoldedData θ e D D' _ _ :=
    (IsIntervalPieces.isFoldedData_iff (K := T.pieces) ⟨h1, h2, h3⟩).2 ⟨rfl, fun b p _ => rfl,
      rfl, continuousOn_of_isFoldedCobordism hW, fun x hx => glue_rest _ hx⟩
  exact ⟨_, _, W, hH, hW, (isIntervalGluingMap_iff Z hH hW).1 hg⟩

end Value

end FurtherNotions.FRSGluing

end
