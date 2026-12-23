import Canon.Lemmas.FurtherTheory.ProductTensor.Splitting
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows

/-!
# Colimit cocones at the two ends of an invertible family

In a family of cocones over the interval, all of whose edges are invertible, one end is a colimit
cocone exactly when the other is.  So a map out of an infinity-category that splits is the sum of
its values at the pieces at one end of an edge that it inverts, with its retracts, if it is so at
the other.

## Main results

* `FurtherTheory.isColimitCocone_ends_iff`
* `FurtherTheory.Splitting.isColimitCocone_iff_of_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FurtherTheory

open invertibleArrows DiscreteDiagram

variable {K X E : SSet.{u}} [Quasicategory E]

/-- A family of invertible arrows restricted along a map. -/
theorem comp_ofCylinder_ι {T T' : SSet.{u}} (f : T' ⟶ T) (H : T ⊗ Δ[1] ⟶ E)
    (hH : IsInvertibleTransformation H) :
    (f ≫ ofCylinder H hH) ≫ (invertibleArrows E).ι =
      MonoidalClosed.curry ((β_ _ _).hom ≫ f ▷ Δ[1] ≫ H) := by
  rw [Category.assoc, ofCylinder_ι, ← MonoidalClosed.curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc]

/-- **The ends of an invertible family of cocones.** -/
theorem isColimitCocone_ends_iff {H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ E} (hH : IsInvertibleTransformation H)
    {a b : E _⦋0⦌} {e : Edge a b} (he : IsInvertibleEdge e)
    (hHe : ι₁ ▷ Δ[1] ≫ H = constEdge K e) :
    IsColimitCocone (ι₀ ≫ H) a ↔ IsColimitCocone (ι₁ ≫ H) b := by
  have hK : ∀ L : SSet.{u}, IsInvertibleTransformation (constEdge L e) := fun L k => by
    refine isInvertibleEdge_of_edge_eq (f := e) ?_ he
    rw [constEdge, lift_snd_assoc, Category.id_comp]
    exact (Equiv.apply_symm_apply _ _).symm
  let z := (ofCylinder (constEdge Δ[0] e) (hK _)).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hz : ι₁ ≫ ofCylinder H hH = SSet.const z := by
    rw [← const_comp, ← cancel_mono (invertibleArrows E).ι, comp_ofCylinder_ι, comp_ofCylinder_ι,
      hHe, constEdge, constEdge, whiskerRight_snd_assoc]
  have h₀ := isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 0) hz
  have h₁ := isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 1) hz
  rw [ofCylinder_ev_zero, ← NatTrans.comp_app_apply, ofCylinder_ev_zero, ι₀_constEdge,
    SSet.const_app_vertex] at h₀
  rw [ofCylinder_ev_one, ← NatTrans.comp_app_apply, ofCylinder_ev_one, ι₁_constEdge,
    SSet.const_app_vertex] at h₁
  exact h₀.trans h₁.symm

/-- A map out of an infinity-category that splits is the sum of its values at the pieces at one
end of an edge that it inverts, with its retracts, if it is so at the other end. -/
theorem Splitting.isColimitCocone_iff_of_edge {J : Type u} {Y : J → SSet.{u}} (s : Splitting X Y)
    {F : X ⟶ E} {x y : X _⦋0⦌} {e : Edge x y} (he : IsInvertibleEdge (e.map F))
    (he' : ∀ j, IsInvertibleEdge (e.map (s.proj j ≫ s.incl j ≫ F))) :
    IsColimitCocone (s.cocone x ≫ F) (F.app _ x) ↔
      IsColimitCocone (s.cocone y ≫ F) (F.app _ y) := by
  let f : Δ[1] ⟶ X := SSet.yonedaEquiv.symm e.edge
  let h : J → (Δ[1] ⊗ Δ[1] ⟶ E) := fun j => (β_ _ _).hom ≫ f ▷ Δ[1] ≫ s.cyl j ≫ F
  have f₀ : (ι₀ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) ≫ (β_ _ _).hom ≫ f ▷ Δ[1] = lift (SSet.const x) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, lift_fst]
      exact ι₀_constEdge e
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, lift_snd, ι₀_fst]
  have f₁ : (ι₁ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) ≫ (β_ _ _).hom ≫ f ▷ Δ[1] = lift (SSet.const y) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, lift_fst]
      exact ι₁_constEdge e
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, lift_snd, ι₁_fst]
  have hf : ∀ G : X ⟶ E, SSet.yonedaEquiv (f ≫ G) = (e.map G).edge := fun G => by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h₀ : ∀ j, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ h j =
      f ≫ s.proj j ≫ s.incl j ≫ F := fun j => by
    have e₀ := congrArg (f ≫ · ≫ F) (s.ι₀_cyl j)
    simp only [Category.assoc] at e₀
    exact e₀
  have h₁ : ∀ j, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ h j = f ≫ F :=
    fun j => congrArg (f ≫ · ≫ F) (s.ι₁_cyl j)
  have key := isColimitCocone_ends_iff (H := cylinder h) (fun ⟨j, t⟩ => ?_) he ?_
  · rw [ι₀_cylinder, DiscreteDiagram.ι₁_cylinder] at key
    simp only [h, reassoc_of% f₀, reassoc_of% f₁] at key
    exact key
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact isInvertibleEdge_of_edge_eq ((congrArg SSet.yonedaEquiv (h₀ j)).trans (hf _)).symm
        (he' j)
    · exact isInvertibleEdge_of_edge_eq ((congrArg SSet.yonedaEquiv (h₁ j)).trans (hf _)).symm he
  · refine (congrArg mapFamily (funext h₁)).trans ((mapFamily_const _).trans ?_)
    rw [constEdge, ← hf, Equiv.symm_apply_apply]

end FurtherTheory
