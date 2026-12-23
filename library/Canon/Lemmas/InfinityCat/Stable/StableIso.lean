import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# Stability is invariant under isomorphisms

A simplicial set isomorphic to a stable ∞-category is one.

## Main result

* `InfinityCat.isStableCategory_of_iso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A B : SSet.{u}}

/-- An isomorphism carries zero objects to zero objects. -/
theorem isZeroVertex_app_iso (e : A ≅ B) {v : A _⦋0⦌} (hv : IsZeroVertex A v) :
    IsZeroVertex B (e.hom.app _ v) := by
  have hi : IsFullInclusion e.inv :=
    ⟨inferInstance, fun f _ => ⟨f ≫ e.hom, by simp⟩⟩
  exact hi.isZeroVertex_of_app (by rwa [Iso.hom_inv_id_app_apply])

/-- **A simplicial set isomorphic to a stable ∞-category is stable.** -/
theorem isStableCategory_of_iso (e : A ≅ B) (hA : IsStableCategory A) : IsStableCategory B := by
  have := hA.quasicategory
  have : Quasicategory B := quasicategory_of_iso e
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  have hpo : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A,
      IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ e.hom))
          ((unitSquareTriangle 1 0).map (z ≫ e.hom)) ↔
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) :=
    fun z => isPushoutSquare_comp_iso_iff z e.hom
  have hpb : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A,
      IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ e.hom))
          ((unitSquareTriangle 1 0).map (z ≫ e.hom)) ↔
        IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) :=
    fun z => by
      rw [isPullbackSquare_iff_opSquare, isPullbackSquare_iff_opSquare, ← opSquare_comp]
      exact isPushoutSquare_comp_iso_iff _ _
  have hzero : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A,
      IsZeroVertex A (z.app _ (unitSquareVertex 0 1)) →
        IsZeroVertex B ((z ≫ e.hom).app _ (unitSquareVertex 0 1)) :=
    fun z hz => isZeroVertex_app_iso e hz
  obtain ⟨v, hv⟩ := hA.exists_zero
  refine isStableCategory_of_squares ⟨_, isZeroVertex_app_iso e hv⟩ (fun {x y} f => ?_)
    (fun {x'' x} g => ?_) fun z hz => ?_
  · obtain ⟨x', y'', g', f', g'', h, τ₁, τ₂, hy, hpb'⟩ := hA.exists_fiber (f.map e.inv)
    obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hw, -⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂
    refine ⟨w ≫ e.hom, ?_, hzero w (hw.symm ▸ hy), (hpb w).2 ((NerveSquare.isPullbackSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂).2 hpb')⟩
    have he : w.app _ (unitSquareEdge 1 0 1 1).edge = (f.map e.inv).edge := by
      rw [← τ₂.d₀, ← h₂]
      exact ((unitSquareTriangle 1 0).map w).d₀.symm
    rw [NatTrans.comp_app_apply, he, Edge.map_edge, Iso.inv_hom_id_app_apply]
  · obtain ⟨w, hg, hw, hpo'⟩ := exists_nullPushout hA (g.map e.inv)
    refine ⟨w ≫ e.hom, ?_, hzero w hw, (hpo w).2 hpo'⟩
    rw [NatTrans.comp_app_apply, hg, Edge.map_edge, Iso.inv_hom_id_app_apply]
  · obtain ⟨w, rfl⟩ : ∃ w, w ≫ e.hom = z := ⟨z ≫ e.inv, by simp⟩
    rw [hpb, hpo]
    refine isPullbackSquare_iff_isPushoutSquare hA w ?_
    have := isZeroVertex_app_iso e.symm hz
    rwa [NatTrans.comp_app_apply, Iso.symm_hom, Iso.hom_inv_id_app_apply] at this

end InfinityCat
