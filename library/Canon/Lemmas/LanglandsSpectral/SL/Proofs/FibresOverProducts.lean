import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy

/-!
# Fibres of maps of families over a discrete base

Let `τ : T ⟶ B` be a discrete left fibration, `M` a left fibration over `T`, `L` and `U` ones
over `B`, `u : U ⟶ M` over `B` and `r : L ×_B T ⟶ M` over `T`.  A path in `M` over a constant one
in `B` stays over one point of `T`, so a point of the fibre product of `u` and `r` by paths is a
point of `L ×_B U` with a vertical path from the value of `u` to that of `r`: the map to
`L ×_B U` is a base change of the paths of `M` over their ends.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isPullback_pathFibreProduct_overDiscrete`: the square.
* `LanglandsSpectral.isAffineMorphism_pathFibreProduct_overDiscrete`: affineness.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory VerticalPath)

noncomputable section

namespace LanglandsSpectral

variable {B T : SSet.{u}} {τ : T ⟶ B} {M : Over T} {L U : Over B}
  (u : U ⟶ (Over.map τ).obj M) (r : (Over.pullback τ).obj L ⟶ M)

/-- The pair of values at a point of `L ×_B U`. -/
abbrev valuePair : pullback L.hom U.hom ⟶ pullback M.hom M.hom :=
  pullback.lift (pullback.snd L.hom U.hom ≫ u.left)
    (pullback.lift (pullback.fst L.hom U.hom) (pullback.snd L.hom U.hom ≫ u.left ≫ M.hom)
      (by
        rw [pullback.condition, Category.assoc, Category.assoc]
        exact congrArg (pullback.snd L.hom U.hom ≫ ·) (Over.w u).symm) ≫ r.left)
    (by
      rw [Category.assoc, Category.assoc, Over.w r]
      exact (pullback.lift_snd _ _ _).symm)

/-- The points of the two factors of a point of the fibre product. -/
abbrev factorsPair : (pathFibreProduct u ((Over.map τ).map r)).left ⟶ pullback L.hom U.hom :=
  pullback.lift
    ((pathFibreProduct.snd u ((Over.map τ).map r)).left ≫ pullback.fst L.hom τ)
    (pathFibreProduct.fst u ((Over.map τ).map r)).left (by
      rw [Category.assoc, pullback.condition]
      exact (Over.w (pathFibreProduct.snd u ((Over.map τ).map r))).trans
        (Over.w (pathFibreProduct.fst u ((Over.map τ).map r))).symm)

variable {u r}

/-- **A point of the fibre product is a pair with a vertical path between its values.** -/
theorem isPullback_pathFibreProduct_overDiscrete (hτ : IsDiscreteLeftFibration τ) :
    ∃ γ : (pathFibreProduct u ((Over.map τ).map r)).left ⟶ VerticalPath M.hom,
      IsPullback γ (factorsPair u r) (VerticalPath.ends M.hom) (valuePair u r) := by
  let f := (Over.map τ).map r
  let Z := pathFibreProduct u f
  let H := pathFibreProduct.homotopy u f
  let a : Z.left ⟶ VerticalPath (M.hom ≫ τ) := pullback.snd (imagesOfPair u f) _
  have hH : H ≫ M.hom ≫ τ = fst _ _ ≫ a ≫ VerticalPath.proj (M.hom ≫ τ) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (VerticalPath.ev_comp (M.hom ≫ τ))).trans
      (whiskerRight_fst_assoc _ _ _))
  have hc := hτ.eq_fst_comp_of_homotopy (H ≫ M.hom) ((Category.assoc _ _ _).trans hH)
  let γ : Z.left ⟶ VerticalPath M.hom := VerticalPath.curry M.hom H hc
  have hw : pullback.fst (imagesOfPair u f) (VerticalPath.ends (M.hom ≫ τ)) ≫ imagesOfPair u f =
      a ≫ VerticalPath.ends (M.hom ≫ τ) := pullback.condition
  have hs : γ ≫ VerticalPath.source M.hom = (pathFibreProduct.fst u f).left ≫ u.left := by
    have := congrArg (· ≫ pullback.fst _ _) hw
    simp only [Category.assoc] at this
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev]
    change SSet.ι₀ ≫ (a ▷ Δ[1]) ≫ VerticalPath.ev (M.hom ≫ τ) = _
    rw [← VerticalPath.comp_source]
    erw [← VerticalPath.ends_fst, ← this, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm
  have ht : γ ≫ VerticalPath.target M.hom = (pathFibreProduct.snd u f).left ≫ r.left := by
    have := congrArg (· ≫ pullback.snd _ _) hw
    simp only [Category.assoc] at this
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev]
    change SSet.ι₁ ≫ (a ▷ Δ[1]) ≫ VerticalPath.ev (M.hom ≫ τ) = _
    rw [← VerticalPath.comp_target]
    erw [← VerticalPath.ends_snd, ← this, pullback.lift_snd]
    exact (Category.assoc _ _ _).symm
  -- the tuple of the second point is that of the first value
  have hsnd : (pathFibreProduct.snd u f).left ≫ pullback.snd L.hom τ =
      (pathFibreProduct.fst u f).left ≫ u.left ≫ M.hom := by
    have h := congrArg (γ ≫ ·) ((VerticalPath.source_comp M.hom).trans
      (VerticalPath.target_comp M.hom).symm)
    rw [← Category.assoc, hs, ← Category.assoc γ, ht, Category.assoc, Category.assoc,
      Over.w r] at h
    exact h.symm
  refine ⟨γ, IsPullback.mk' ?_ ?_ ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, VerticalPath.ends_fst, hs, Category.assoc, pullback.lift_fst,
        pullback.lift_snd_assoc]
    · rw [Category.assoc, VerticalPath.ends_snd, ht, Category.assoc, pullback.lift_snd,
        ← Category.assoc]
      congr 1
      refine (pullback.hom_ext ?_ ?_).symm
      · rw [Category.assoc]
        erw [pullback.lift_fst]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc]
        erw [pullback.lift_snd]
        rw [pullback.lift_snd_assoc]
        exact hsnd.symm
  · intro W φ φ' hγ hp
    have h₁ : φ ≫ (pathFibreProduct.fst u f).left = φ' ≫ (pathFibreProduct.fst u f).left := by
      simpa only [Category.assoc, pullback.lift_snd] using hp =≫ pullback.snd L.hom U.hom
    have h₂ : φ ≫ (pathFibreProduct.snd u f).left = φ' ≫ (pathFibreProduct.snd u f).left := by
      refine pullback.hom_ext ?_ ?_
      · simpa only [Category.assoc, pullback.lift_fst] using hp =≫ pullback.fst L.hom U.hom
      · refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hsnd).trans ?_)
        refine Eq.trans ?_ ((congrArg (φ' ≫ ·) hsnd).symm.trans (Category.assoc _ _ _).symm)
        rw [reassoc_of% h₁]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (VerticalPath.hom_ext _ ?_)
    · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
    · have h := congrArg (fun m => (m ▷ Δ[1]) ≫ VerticalPath.ev M.hom) hγ
      simp only [comp_whiskerRight_assoc, γ, VerticalPath.whiskerRight_curry_ev] at h
      exact (comp_whiskerRight_assoc _ _ _ _).trans
        (h.trans (comp_whiskerRight_assoc _ _ _ _).symm)
  · intro W c d hcd
    let Φ := (c ▷ Δ[1]) ≫ VerticalPath.ev M.hom
    have h₀ := hcd =≫ pullback.fst M.hom M.hom
    have h₁ := hcd =≫ pullback.snd M.hom M.hom
    simp only [Category.assoc, VerticalPath.ends_fst, VerticalPath.ends_snd, pullback.lift_fst,
      pullback.lift_snd] at h₀ h₁
    let d' : W ⟶ ((Over.pullback τ).obj L).left :=
      d ≫ pullback.lift (pullback.fst L.hom U.hom) (pullback.snd L.hom U.hom ≫ u.left ≫ M.hom) (by
        rw [pullback.condition, Category.assoc, Category.assoc]
        exact congrArg (pullback.snd L.hom U.hom ≫ ·) (Over.w u).symm)
    have hd₁ : (d ≫ pullback.snd L.hom U.hom) ≫ U.hom = d' ≫ pullback.snd L.hom τ ≫ τ := by
      rw [← Category.assoc d', show d' ≫ pullback.snd L.hom τ =
        d ≫ pullback.snd L.hom U.hom ≫ u.left ≫ M.hom from
          (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (pullback.lift_snd _ _ _))]
      simp only [Category.assoc]
      exact congrArg (fun m => d ≫ pullback.snd L.hom U.hom ≫ m) (Over.w u).symm
    let Φ' : W ⟶ VerticalPath (M.hom ≫ τ) := VerticalPath.curry _ Φ
      (h := c ≫ VerticalPath.proj M.hom ≫ τ) (by
        rw [Category.assoc, VerticalPath.ev_comp_assoc, whiskerRight_fst_assoc])
    have hl : pullback.lift (d ≫ pullback.snd L.hom U.hom) d' hd₁ ≫ imagesOfPair u f =
        Φ' ≫ VerticalPath.ends ((Over.map τ).obj M).hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, VerticalPath.ends_fst]
        erw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev]
        erw [pullback.lift_fst]
        erw [pullback.lift_fst_assoc]
        rw [Category.assoc, ← h₀, VerticalPath.comp_source]
      · rw [Category.assoc, Category.assoc, VerticalPath.ends_snd]
        erw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev]
        erw [pullback.lift_snd]
        erw [pullback.lift_snd_assoc]
        rw [← VerticalPath.comp_target, h₁]
        exact Category.assoc _ _ _
    let z : W ⟶ Z.left := pullback.lift _ Φ' hl
    have hz₁ : z ≫ (pathFibreProduct.fst u f).left = d ≫ pullback.snd L.hom U.hom :=
      (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
    have hz₂ : z ≫ (pathFibreProduct.snd u f).left = d' :=
      (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
    refine ⟨z, VerticalPath.hom_ext _ ?_, pullback.hom_ext ?_ ?_⟩
    · refine (comp_whiskerRight_assoc _ _ _ _).trans ((congrArg (_ ≫ ·)
        (VerticalPath.whiskerRight_curry_ev _ _ _)).trans ?_)
      refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
      refine (congrArg (fun m => (m ▷ Δ[1]) ≫ VerticalPath.ev (M.hom ≫ τ))
        (pullback.lift_snd _ _ _)).trans ?_
      exact VerticalPath.whiskerRight_curry_ev _ _ _
    · refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ pullback.fst L.hom τ) hz₂).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (pullback.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_snd _ _ _)).trans hz₁)

/-- **Fibres over a discrete base are affine over the products** when the paths of the target over
the base are affine. -/
theorem isAffineMorphism_pathFibreProduct_overDiscrete [Quasicategory B]
    (hτ : IsDiscreteLeftFibration τ) (hτl : leftFibrations τ) (hM : leftFibrations M.hom)
    (hL : leftFibrations L.hom) (hU : leftFibrations U.hom)
    (h : IsAffineMorphism (VerticalPath.ends M.hom)) : IsAffineMorphism (factorsPair u r) := by
  obtain ⟨γ, sq⟩ := isPullback_pathFibreProduct_overDiscrete hτ (u := u) (r := r)
  refine h.of_isPullback_over hM.leftFibrations_ends
    (p := (pullback.fst M.hom M.hom ≫ M.hom) ≫ τ)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_diagonalObj hM) hτl)
    ?_ sq
  simp only [pullback.lift_fst_assoc, Category.assoc]
  rw [show u.left ≫ M.hom ≫ τ = U.hom from Over.w u]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hL) hU

end LanglandsSpectral

end
