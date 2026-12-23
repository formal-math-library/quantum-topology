/-
Gluings along a face, times a closed manifold.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Map
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Gluings along a face times a further factor

If `X` is `A` and `B` glued along a face `F`, and `A'`, `B'`, `X'`, `F'` are identified with
`A × C`, `B × C`, `X × C`, `F × C`, then `X'` is `A'` and `B'` glued along `F'`, by the products
of the maps and of the collars with the identity of `C`.

## Main results

* `HandleCalculus.ClosedFactor.isFaceCollar_lift`, `HandleCalculus.ClosedFactor.isSeamGluing_lift`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

open BordismB

variable {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {K : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Type} [TopologicalSpace L]
  {I' : ModelWithCorners ℝ G L}
  {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] {L' : Type} [TopologicalSpace L']
  {J' : ModelWithCorners ℝ G' L'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace L' F']
  {A' : Type} [TopologicalSpace A'] [ChartedSpace L A']
  {B' : Type} [TopologicalSpace B'] [ChartedSpace L B']
  {X' : Type} [TopologicalSpace X'] [ChartedSpace L X']

variable (dF : F' ≃ₘ^∞⟮J', J.prod K⟯ F × C) (dA : A' ≃ₘ^∞⟮I', I.prod K⟯ A × C)
  (dB : B' ≃ₘ^∞⟮I', I.prod K⟯ B × C) (dX : X' ≃ₘ^∞⟮I', I.prod K⟯ X × C)
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B} {j₁ : A → X}
  {j₂ : B → X}

/-- The two-sided collar of the products is the product of the two-sided collar with the
identity. -/
theorem seamBicollar_lift (p : ℝ × F') :
    seamBicollar (lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dA c₁)
        (lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dB c₂)
        (lift dA dX j₁) (lift dB dX j₂) p =
      lift (dom 𝓘(ℝ, ℝ) ℝ dF) dX (seamBicollar c₁ c₂ j₁ j₂) p := by
  refine dX.injective ?_
  unfold seamBicollar
  by_cases hp : p.1 ≤ 0
  · rw [if_pos hp]
    change dX (lift dA dX j₁ _) = dX (lift _ dX _ p)
    simp only [lift_apply, dom_apply]
    exact Prod.ext (if_pos hp).symm rfl
  · rw [if_neg hp]
    change dX (lift dB dX j₂ _) = dX (lift _ dX _ p)
    simp only [lift_apply, dom_apply]
    exact Prod.ext (if_neg hp).symm rfl

/-- Two products meet exactly where the maps meet, along the face times `C`. -/
theorem lift_eq_lift_iff
    (h : ∀ a b, j₁ a = j₂ b ↔ ∃ y : F,
      a = c₁ (Manifold.halfLineMk 0, y) ∧ b = c₂ (Manifold.halfLineMk 0, y)) (a : A') (b : B') :
    lift dA dX j₁ a = lift dB dX j₂ b ↔ ∃ y : F',
      a = lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dA c₁
          (Manifold.halfLineMk 0, y) ∧
        b = lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dB c₂
          (Manifold.halfLineMk 0, y) := by
  constructor
  · intro e
    have e' := congrArg dX e
    simp only [lift_apply] at e'
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    obtain ⟨y, ha, hb⟩ := (h _ _).1 e₁
    refine ⟨dF.symm (y, (dA a).2), dA.injective ?_, dB.injective ?_⟩
    · change dA a = dA (lift _ dA c₁ _)
      simp only [lift_apply, dom_apply, Diffeomorph.apply_symm_apply]
      exact Prod.ext ha rfl
    · change dB b = dB (lift _ dB c₂ _)
      simp only [lift_apply, dom_apply, Diffeomorph.apply_symm_apply]
      exact Prod.ext hb e₂.symm
  · rintro ⟨y, rfl, rfl⟩
    refine dX.injective ?_
    change dX (lift dA dX j₁ _) = dX (lift dB dX j₂ _)
    simp only [lift_apply, dom_apply]
    exact Prod.ext ((h _ _).2 ⟨(dF y).1, rfl, rfl⟩) rfl

/-- The images of two products cover when the images of the maps cover. -/
theorem range_lift_union (h : range j₁ ∪ range j₂ = univ) :
    range (lift dA dX j₁) ∪ range (lift dB dX j₂) = univ :=
  eq_univ_of_forall fun x => (eq_univ_iff_forall.1 h (dX x).1).imp
    (mem_range_lift_iff dA dX).2 (mem_range_lift_iff dB dX).2

/-- A collar of a face times the identity of `C` is a collar of the face times `C`. -/
theorem isFaceCollar_lift (h : IsFaceCollar I J c₁) :
    IsFaceCollar I' J'
      (lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dA c₁) := by
  obtain ⟨hemb, U, hU, h0, hinj, hloc⟩ := h
  refine ⟨?_, {p | (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF p).1 ∈ U},
    hU.preimage (continuous_fst.comp (dom _ _ dF).continuous),
    fun y => h0 (dF y).1, ?_, fun p =>
      isLocalDiffeomorphAt_lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF)
        dA (hloc ⟨_, p.2⟩)⟩
  · exact (dA.symm.toHomeomorph.isClosedEmbedding.comp
      ((hemb.prodMap Topology.IsClosedEmbedding.id).comp dF.toHomeomorph.isClosedEmbedding))
  · intro p hp q hq e
    have e' := congrArg dA e
    simp only [lift_apply] at e'
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    exact (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF).injective
      (Prod.ext (hinj hp hq e₁) e₂)

/-- The product of the two-sided collar with the identity is a local diffeomorphism along the
seam. -/
theorem isLocalDiffeomorphAt_seamBicollar_lift
    (h : ∀ y : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar c₁ c₂ j₁ j₂) (0, y))
    (y : F') :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J') I' ∞
      (seamBicollar (lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dA c₁)
        (lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dB c₂)
        (lift dA dX j₁) (lift dB dX j₂)) (0, y) := by
  rw [funext (seamBicollar_lift dF dA dB dX)]
  exact isLocalDiffeomorphAt_lift (dom 𝓘(ℝ, ℝ) ℝ dF) dX (h (dF y).1)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ EC] [IsManifold J ∞ F] [IsManifold I ∞ A]
  [IsManifold I ∞ B] [IsManifold I ∞ X] [IsManifold J' ∞ F'] [IsManifold I' ∞ A']
  [IsManifold I' ∞ B'] [IsManifold I' ∞ X'] [IsManifold K ∞ C] [T2Space A] [T2Space B]
  [T2Space A'] [T2Space B']
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X}
  {oA' : Manifold.Orientation I' A'} {oB' : Manifold.Orientation I' B'}
  {oX' : Manifold.Orientation I' X'} {oC : Manifold.Orientation K C}

/-- **A gluing along a face times a further factor** is a gluing along the face times that
factor. -/
theorem isSeamGluing_lift (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (hA : oA'.Preserves (oA.prod oC) dA) (hB : oB'.Preserves (oB.prod oC) dB)
    (hX : oX'.Preserves (oX.prod oC) dX) :
    IsSeamGluing I' J'
      (lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dA c₁)
      (lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dB c₂)
      oA' oB' oX' (lift dA dX j₁) (lift dB dX j₂) := by
  obtain ⟨⟨hc1, hc2⟩, ⟨hi1, hi2⟩, ⟨hcov, hmeet⟩, hl1, hl2, hbi, hcol₁, hcol₂⟩ := h
  refine ⟨⟨continuous_lift dA dX hc1, continuous_lift dB dX hc2⟩,
    ⟨injective_lift dA dX hi1, injective_lift dB dX hi2⟩,
    ⟨range_lift_union dA dB dX hcov, lift_eq_lift_iff dF dA dB dX hmeet⟩,
    fun a ha => ?_, fun b hb => ?_, isLocalDiffeomorphAt_seamBicollar_lift dF dA dB dX hbi,
    isFaceCollar_lift dF dA hcol₁, isFaceCollar_lift dF dB hcol₂⟩
  · obtain ⟨h₁, h₂⟩ := hl1 _ fun hm => ha ((mem_image_lift_iff
      (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dA (s := {p | p.1.1 0 = 0})).2 hm)
    exact ⟨isLocalDiffeomorphAt_lift dA dX h₁,
      preservesAt_lift dA dX hA hX h₂ (h₁.mdifferentiableAt (by simp))⟩
  · obtain ⟨h₁, h₂⟩ := hl2 _ fun hm => hb ((mem_image_lift_iff
      (dom (𝓡∂ 1) (EuclideanHalfSpace 1) dF) dB (s := {p | p.1.1 0 = 0})).2 hm)
    exact ⟨isLocalDiffeomorphAt_lift dB dX h₁,
      preservesAt_lift dB dX hB hX h₂ (h₁.mdifferentiableAt (by simp))⟩

end HandleCalculus.ClosedFactor
