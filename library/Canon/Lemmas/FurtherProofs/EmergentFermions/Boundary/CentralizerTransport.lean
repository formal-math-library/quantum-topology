/-
Nondegenerate fusion subcategories and braided equivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.BraidedProduct
import Canon.Lemmas.TensorCat.Subcategory

/-!
# Centralizers along braided equivalences

* `FurtherProofs.EmergentFermions.exists_centralizer_eq_essImage`: a braided equivalence takes a
  nondegenerate fusion subcategory and its centralizer to a nondegenerate fusion subcategory and its
  centralizer.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w v u

open CategoryTheory Limits MonoidalCategory TensorCat

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u₁} [Category.{v₁} B]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]
  {Q : Type u₂} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q] [IsFusion k Q]

/-- A braided equivalence takes a nondegenerate fusion subcategory to one, and the centralizer to
the centralizer. -/
theorem exists_centralizer_eq_essImage (N : ObjectProperty P) [IsFusionSubcategory k N]
    (hN : HasTrivialMugerCenter N.FullSubcategory) (ι : B ⥤ P) (h : centralizer N = ι.essImage)
    (Φ : P ⥤ Q) [Φ.Braided] [Φ.Additive] [Φ.Linear k] [Φ.IsEquivalence] :
    ∃ (N' : ObjectProperty Q) (_ : IsFusionSubcategory k N'),
      HasTrivialMugerCenter N'.FullSubcategory ∧ (ι ⋙ Φ).essImage = centralizer N' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Q)
  have : IsThickMonoidal N := IsFusionSubcategory.isThickMonoidal (k := k) N
  have : IsFusion k N.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k N
  obtain ⟨_, _, ht, -⟩ := hasTrivialMugerCenter_essImage (k := k) (N.ι ⋙ Φ) hN
  refine ⟨(N.ι ⋙ Φ).essImage, IsThickMonoidal.isFusionSubcategory k _, ht,
    le_antisymm ?_ fun Y hY => ?_⟩
  · rintro Y ⟨X, ⟨e⟩⟩
    refine centralizer_of_iso e ?_
    rintro Z ⟨W, ⟨f⟩⟩
    have hX : centralizer N (ι.obj X) := h ▸ ι.obj_mem_essImage X
    exact ((hX _ W.2).map Φ).of_iso_right f
  · obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := Φ) Y
    have hX : centralizer N X := fun Z hZ =>
      (Centralize.of_map Φ ((hY (Φ.obj Z) ((N.ι ⋙ Φ).obj_mem_essImage ⟨Z, hZ⟩)).of_iso_left e.symm))
    rw [h] at hX
    obtain ⟨Z, ⟨f⟩⟩ := hX
    exact ⟨Z, ⟨Φ.mapIso f ≪≫ e⟩⟩

end FurtherProofs.EmergentFermions
