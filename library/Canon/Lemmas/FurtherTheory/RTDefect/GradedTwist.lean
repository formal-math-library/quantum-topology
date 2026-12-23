/-
The twist and the double braiding of the group algebra at a wall.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.GradedOpposite

/-!
# The twist of the group algebra at a wall

At a wall of their region the group algebra of the lines graded by `ℤ/3` tells the product from the
product after the double braiding, and the square of its twist is not trivial.

* `FurtherTheory.RTDefect.braiding_braiding_mul_ne`, `FurtherTheory.RTDefect.twist_comp_twist_ne`
-/

open CategoryTheory MonoidalCategory MonObj TensorCat
open DefectTQFT.RTDefect DefectTQFT.RTDefect.GradedAlgebra

noncomputable section

namespace FurtherTheory.RTDefect

open scoped CategoryTheory.Obj in
/-- A braided functor carries an algebra to one whose product ignores the double braiding only where
it does not tell the two products apart. -/
theorem map_braiding_braiding_mul {A B : Type*} [Category* A] [MonoidalCategory A]
    [BraidedCategory A] [Category* B] [MonoidalCategory B] [BraidedCategory B] (F : A ⥤ B)
    [F.Braided] (X : A) [MonObj X]
    (h : (β_ (F.obj X) (F.obj X)).hom ≫ (β_ _ _).hom ≫ μ[F.obj X] = μ[F.obj X]) :
    F.map ((β_ X X).hom ≫ (β_ X X).hom ≫ μ[X]) = F.map μ[X] := by
  simp only [Functor.obj.μ_def] at h
  rw [← Functor.LaxBraided.braided_assoc, ← Functor.LaxBraided.braided_assoc, ← F.map_comp,
    ← F.map_comp, cancel_epi] at h
  exact h

/-- Isomorphic algebras do or do not ignore the double braiding together. -/
theorem braiding_braiding_mul_of_iso {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] {A B : Mon D} (φ : A ≅ B)
    (h : (β_ A.X A.X).hom ≫ (β_ A.X A.X).hom ≫ μ[A.X] = μ[A.X]) :
    (β_ B.X B.X).hom ≫ (β_ B.X B.X).hom ≫ μ[B.X] = μ[B.X] := by
  have hm : μ[B.X] = (φ.inv.hom ⊗ₘ φ.inv.hom) ≫ μ[A.X] ≫ φ.hom.hom := by
    rw [IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, ← Mon.comp_hom', Iso.inv_hom_id]
    simp
  rw [hm, ← BraidedCategory.braiding_naturality_assoc, ← BraidedCategory.braiding_naturality_assoc,
    reassoc_of% h]

attribute [local instance] GradedAlgebra.frobenius homDecEq

variable {D : Type 1} [Category.{0} D] [MonoidalCategory D] [BraidedCategory D]
  (F G : Graded ⥤ D) [F.Braided] [G.Braided] (H : gradedProduct.carrier ⥤ D) [H.Monoidal]
  (e : gradedProduct.pairing ⋙ H ≅ F.prod G ⋙ RefinedNotions.foldedTensor D)
  (he : NatTrans.IsMonoidal e.hom)

include he in
/-- At a wall the double braiding changes the product of the group algebra. -/
theorem braiding_braiding_mul_ne (hF : Function.Injective (F.map : (all ⊗ all ⟶ all) → _)) :
    let A := H.mapMon.obj ⟨surface.obj⟩
    (β_ A.X A.X).hom ≫ (β_ A.X A.X).hom ≫ μ[A.X] ≠ μ[A.X] := by
  intro A h
  have hB := braiding_braiding_mul_of_iso (pairOneIso F G gradedProduct H e he ⟨all⟩) h
  exact absurd (hF (map_braiding_braiding_mul F all hB)) (by decide)

include he in
/-- The square of its twist is not trivial. -/
theorem twist_comp_twist_ne (t : 𝟭 D ≅ 𝟭 D)
    (hF : Function.Injective (F.map : (all ⟶ all) → _))
    (ht : t.hom.app (F.obj all) = F.map (gradedTwist.hom.app all)) :
    t.hom.app (H.mapMon.obj ⟨surface.obj⟩).X ≫ t.hom.app (H.mapMon.obj ⟨surface.obj⟩).X ≠ 𝟙 _ := by
  intro h
  let φ : (H.mapMon.obj ⟨surface.obj⟩).X ≅ F.obj all :=
    (Mon.forget D).mapIso (pairOneIso F G gradedProduct H e he ⟨all⟩)
  have h₁ := (t.hom ≫ t.hom).naturality φ.hom
  rw [NatTrans.comp_app, NatTrans.comp_app, h, Category.id_comp, Functor.id_map] at h₁
  have h₂ : t.hom.app (F.obj all) ≫ t.hom.app (F.obj all) = 𝟙 (F.obj all) :=
    (cancel_epi φ.hom).1 (h₁.trans (Category.comp_id _).symm)
  rw [ht, ← F.map_comp, ← F.map_id] at h₂
  exact absurd (hF h₂) (by decide)

end FurtherTheory.RTDefect

end
