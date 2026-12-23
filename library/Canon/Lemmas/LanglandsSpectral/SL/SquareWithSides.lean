import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Squares with two given coCartesian sides

Over a square, two coCartesian edges over opposite sides and an edge over a third side between
their sources are three sides of a square over the given one.

## Main results

* `LanglandsSpectral.exists_square_of_coCartesian_sides`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {E D : SSet.{u}} {p : E ⟶ D}

/-- Maps out of a cylinder on the boundary of an interval are determined on the two ends. -/
theorem boundaryCylinder_hom_ext {X : SSet.{u}}
    {f g : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h : ∀ j : Fin 2, boundary.ι j ▷ Δ[1] ≫ f = boundary.ι j ▷ Δ[1] ≫ g) : f = g := by
  refine (cancel_epi (β_ (Δ[1] : SSet.{u}) _).hom).1
    (MonoidalClosed.curry_injective (boundary.hom_ext fun j => ?_))
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc,
    h j]

/-- The square over a given one with three given sides. -/
theorem exists_square_of_coCartesian_sides (hp : IsCoCartesianFibration p)
    (t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D) (l : Δ[1] ⟶ E) (c : Fin 2 → (Δ[1] ⟶ E))
    (hl : l ≫ p = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ t)
    (hcp : ∀ i, c i ≫ p = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ t)
    (hcl : ∀ i : Fin 2, (c i).app _ (stdSimplex.obj₀Equiv.symm 0) =
      l.app _ (stdSimplex.obj₀Equiv.symm i))
    (hc : ∀ i, IsCoCartesianEdge p (SSet.yonedaEquiv (c i))) :
    ∃ zz : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E, zz ≫ p = t ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz = l ∧
      ∀ i, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ zz = c i := by
  let B : SSet.{u} := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨φ, hφ⟩ := boundary.exists_desc₁ (X := (ihom (Δ[1] : SSet.{u})).obj E)
    fun j : Fin 2 => MonoidalClosed.curry (fst _ _ ≫ c j.rev)
  let g : B ⊗ Δ[1] ⟶ E := (β_ _ _).hom ≫ MonoidalClosed.uncurry φ
  have hb : ∀ j : Fin 2, boundary.ι j ▷ Δ[1] ≫ g = snd _ _ ≫ c j.rev := fun j => by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hφ, MonoidalClosed.uncurry_curry]
    simp
  have hι : ∀ j : Fin 2, boundary.ι j ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι =
      (SSet.const (stdSimplex.obj₀Equiv.symm j.rev) : Δ[0] ⟶ Δ[1]) := fun j => by
    rw [boundary.ι_ι]
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases j <;> fin_cases l <;> rfl
  have hvert : ∀ j : Fin 2, (SSet.const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]) ▷ Δ[1] ≫
      (β_ _ _).hom = snd (Δ[0] : SSet.{u}) Δ[1] ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun j =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  have hg : g ≫ p = (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ (β_ _ _).hom ≫ t :=
    boundaryCylinder_hom_ext fun j => by
      rw [reassoc_of% (hb j), ← comp_whiskerRight_assoc, hι, reassoc_of% (hvert j.rev), hcp]
  have hg₀ : ι₀ ≫ g = (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ l :=
    boundary.hom_ext fun j => by
      rw [← ι₀_comp_assoc, hb, ← Category.assoc, reassoc_of% (hι j), const_comp, ← hcl,
        ← const_comp]
      congr 1
  obtain ⟨G, hGp, hGi, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy_of_mono
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι l ((β_ _ _).hom ≫ t) g
    (by
      rw [hl, ← Category.assoc]
      congr 1) hg hg₀ fun b => by
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, (boundary.ι j).app _ (stdSimplex.obj₀Equiv.symm 0) = b := by
      obtain ⟨i, hi⟩ := (stdSimplex.obj₀Equiv.symm).surjective b.1
      refine ⟨i.rev, Subtype.ext ?_⟩
      exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (hι i.rev) (op ⦋0⦌)) _).trans
        ((InfinityCat.const_app_vertex _ _).trans (by rw [Fin.rev_rev]))).trans hi
    rw [← hj, ← const_comp, ← lift_whiskerRight, Category.assoc, hb, lift_snd_assoc,
      Category.id_comp]
    exact hc _
  refine ⟨(β_ _ _).hom ≫ G, by rw [Category.assoc, hGp, SymmetricCategory.symmetry_assoc], ?_,
    fun i => ?_⟩
  · rw [← Category.assoc, ← hG₀]
    congr 1
  · have h := congrArg (boundary.ι i.rev ▷ Δ[1] ≫ ·) hGi
    rw [hb, ← comp_whiskerRight_assoc, hι, Fin.rev_rev] at h
    have : IsSplitEpi (snd (Δ[0] : SSet.{u}) Δ[1]) :=
      ⟨⟨⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _), lift_snd _ _⟩⟩⟩
    refine (cancel_epi (snd (Δ[0] : SSet.{u}) Δ[1])).1 ?_
    rw [← h, reassoc_of% (hvert i).symm, SymmetricCategory.symmetry_assoc]

end LanglandsSpectral

end
