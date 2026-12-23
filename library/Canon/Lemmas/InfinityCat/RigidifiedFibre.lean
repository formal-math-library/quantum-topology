/-
Fibres of a first projection from the rigidified ones.
-/
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# Fibres of a map from its fibre products with a contractible object

Let `r : L ⟶ U` be a left fibration over `B` and `π : T ⟶ U` a map from an object over `B` with
contractible fibres.  If the fibre product by paths of `r` and `π` has contractible fibres over the
values of `j : N ⟶ B`, so does `r` over the images of points of `T` lying over such values: a point
of the fibre product moves along the paths of `T` to one over the given point and then along its
path into the strict fibre.

## Main results

* `InfinityCat.pathFibreProduct.exists_filler_fibre_of_rigidified`
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {L U T : Over B}

/-- The second projection of a fibre product by paths is a left fibration. -/
theorem leftFibrations_snd_of_leftFibrations (r : L ⟶ U) (π : T ⟶ U) (hL : leftFibrations L.hom)
    (hU : leftFibrations U.hom) : leftFibrations (snd r π).left :=
  leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hU.leftFibrations_ends)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hL)

/-- Fibres of a left fibration over images of a contractible object are contractible when those of
the fibre product by paths with it are. -/
theorem exists_filler_fibre_of_rigidified (r : L ⟶ U) (π : T ⟶ U) (hL : leftFibrations L.hom)
    (hU : leftFibrations U.hom) (hr : leftFibrations r.left)
    (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp T.hom) {N : SSet.{u}} (j : N ⟶ B)
    (hZ : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd (pathFibreProduct r π).hom j))
    (a : T.left _⦋0⦌) (R : N _⦋0⦌) (hR : T.hom.app _ a = j.app _ R) (n : ℕ)
    (u : (∂Δ[n] : SSet.{u}) ⟶ L.left) (hu : u ≫ r.left = SSet.const (π.left.app _ a)) :
    ∃ w : Δ[n] ⟶ L.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ r.left = SSet.const (π.left.app _ a) := by
  let y := π.left.app _ a
  let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let ρ : B _⦋0⦌ := T.hom.app _ a
  have hy : U.hom.app _ y = ρ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w π) _) a
  have huL : u ≫ L.hom = (SSet.const a : (∂Δ[n] : SSet.{u}) ⟶ T.left) ≫ T.hom := by
    rw [← Over.w r, reassoc_of% hu, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const hy
  have hc : pullback.lift u (SSet.const a) huL ≫ imagesOfPair r π =
      ((SSet.const y : (∂Δ[n] : SSet.{u}) ⟶ U.left) ≫ VerticalPath.refl U.hom) ≫
        VerticalPath.ends U.hom := by
    rw [Category.assoc]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, VerticalPath.ends_fst,
        VerticalPath.refl_source, Category.comp_id]
      refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      exact (pullback.lift_fst_assoc _ _ _ _).trans hu
    · rw [Category.assoc, Category.assoc, Category.assoc, VerticalPath.ends_snd,
        VerticalPath.refl_target, Category.comp_id]
      refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      exact (pullback.lift_snd_assoc _ _ _ _).trans (SSet.const_comp _ _)
  let u' : (∂Δ[n] : SSet.{u}) ⟶ (pathFibreProduct r π).left :=
    pullback.lift (pullback.lift u (SSet.const a) huL) _ hc
  have hu₁ : u' ≫ (fst r π).left = u :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have hu₂ : u' ≫ (snd r π).left = SSet.const a :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hu₃ : u' ▷ Δ[1] ≫ homotopy r π = SSet.const y := by
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    refine (congrArg (fun m => m ▷ Δ[1] ≫ VerticalPath.ev U.hom) (pullback.lift_snd _ _ _)).trans ?_
    rw [comp_whiskerRight_assoc, VerticalPath.refl, VerticalPath.whiskerRight_curry_ev,
      whiskerRight_fst, SSet.comp_const]
  -- a filler in the fibre product
  have := hZ i (MorphismProperty.monomorphisms.infer_property _)
  have sq₀ : CommSq (pullback.lift u' (SSet.const R) (by
      rw [← Over.w (snd r π), reassoc_of% hu₂, SSet.const_comp, SSet.const_comp, hR]))
      i (pullback.snd (pathFibreProduct r π).hom j) (SSet.const R) :=
    ⟨by rw [pullback.lift_snd, SSet.comp_const]⟩
  let w₀ := sq₀.lift ≫ pullback.fst (pathFibreProduct r π).hom j
  have hw₀ : i ≫ w₀ = u' := by rw [sq₀.fac_left_assoc, pullback.lift_fst]
  -- moved over the given point
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const ρ
  let q := pullback.snd T.hom c
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom c) hT
  let s : Δ[0] ⟶ pullback T.hom c := pullback.lift (SSet.const a) (𝟙 _) (by
    rw [SSet.const_comp, Category.id_comp])
  obtain ⟨H, hH, hH₀, hH₁, hHs⟩ :=
    LeftStraighten.exists_contraction_of_section hq (s := s) (pullback.lift_snd _ _ _)
  let pt : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z => SSet.stdSimplex.isTerminalObj₀.from Z
  let b' : Δ[n] ⟶ pullback T.hom c := pullback.lift (w₀ ≫ (snd r π).left) (pt _) (by
    rw [Category.assoc, Over.w (snd r π)]
    have h := sq₀.lift ≫= pullback.condition (f := (pathFibreProduct r π).hom) (g := j)
    rw [reassoc_of% sq₀.fac_right] at h
    rw [SSet.comp_const, Category.assoc, h, SSet.const_comp, ← hR])
  have hb' : i ≫ b' = pt _ ≫ s := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, reassoc_of% hw₀, hu₂, Category.assoc, pullback.lift_fst,
      SSet.comp_const]
  let K : Δ[n] ⊗ Δ[1] ⟶ T.left := (b' ▷ Δ[1]) ≫ H ≫ pullback.fst T.hom c
  obtain ⟨L₁, hL₁, hL₁i, hL₁₀⟩ :=
    (leftFibrations_snd_of_leftFibrations r π hL hU).exists_homotopy_lift i K
      (CartesianMonoidalCategory.fst _ _ ≫ u') w₀
      (by
        rw [Category.assoc, hu₂, SSet.comp_const, ← comp_whiskerRight_assoc, hb',
          comp_whiskerRight_assoc, reassoc_of% hHs]
        simp only [s, pullback.lift_fst, SSet.comp_const])
      (by
        rw [ι₀_comp_assoc, reassoc_of% hH₀]
        exact (pullback.lift_fst _ _ _).symm)
      (by rw [ι₀_fst_assoc, hw₀])
  let w₁ := ι₁ ≫ L₁
  have hw₁ : i ≫ w₁ = u' := by rw [← ι₁_comp_assoc, hL₁i, ι₁_fst_assoc]
  have hw₁s : w₁ ≫ (snd r π).left = SSet.const a := by
    rw [Category.assoc, hL₁, ι₁_comp_assoc, reassoc_of% hH₁]
    simp only [s, pullback.lift_fst, SSet.comp_const]
  -- and along its path
  obtain ⟨L₂, hL₂, hL₂i, hL₂₀⟩ := hr.exists_homotopy_lift i (w₁ ▷ Δ[1] ≫ homotopy r π)
    (CartesianMonoidalCategory.fst _ _ ≫ u) (w₁ ≫ (fst r π).left)
    (by rw [Category.assoc, hu, SSet.comp_const, ← comp_whiskerRight_assoc, hw₁, hu₃])
    (by rw [ι₀_comp_assoc, ι₀_homotopy, Category.assoc])
    (by rw [ι₀_fst_assoc, reassoc_of% hw₁, hu₁])
  refine ⟨ι₁ ≫ L₂, by rw [← ι₁_comp_assoc, hL₂i, ι₁_fst_assoc], ?_⟩
  rw [Category.assoc, hL₂, ι₁_comp_assoc, ι₁_homotopy, reassoc_of% hw₁s, SSet.const_comp]

end InfinityCat.pathFibreProduct

end
