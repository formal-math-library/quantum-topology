import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.Detection
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex

/-!
# Objects with homology in one degree

The derived infinity-category of a Grothendieck abelian category `A` contains every object of `A`
in every degree, and an object without homology is the only one with a single endomorphism.

## Main results

* `InfinityCat.homology_of_quasiIso_single`, `InfinityCat.exists_single_vertex`: an object of `A` in
  one degree.
* `InfinityCat.isZero_homology_of_subsingleton_end`: one endomorphism means no homology.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial SSet

noncomputable section

namespace InfinityCat

open DerivedHo EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A complex quasi-isomorphic to an object `X` of `A` in cohomological degree `m` has homology `X`
in degree `-m` and no other homology. -/
theorem homology_of_quasiIso_single {X : A} {m n : ℤ} (hmn : -m = n)
    {x : (derivedInfinityCategory A) _⦋0⦌}
    (i : (CochainComplex.singleFunctor A m).obj X ⟶ complexOf x) [QuasiIso i] :
    x ∈ derivedGE A n ∩ derivedLE A n ∧ Nonempty ((derivedUnderlying A x).homology n ≅ X) := by
  obtain rfl : -n = m := by omega
  have e : ∀ j : ℤ, (derivedUnderlying A x).homology j ≅
      ((CochainComplex.singleFunctor A (-n)).obj X).homology (-j) := fun j =>
    (homologyReindexIso _ (-j) j (neg_neg j)).symm ≪≫
      (asIso (HomologicalComplex.homologyMap i (-j))).symm
  have h₀ : ∀ j : ℤ, j ≠ n → IsZero ((derivedUnderlying A x).homology j) := fun j hj =>
    (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) (-n) X (-j)
      (by omega)).isZero_homology.of_iso (e j)
  exact ⟨⟨fun j hj => h₀ j hj.ne, fun j hj => h₀ j hj.ne'⟩,
    ⟨e n ≪≫ HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-n) X⟩⟩

/-- Every object `X` of `A` and every integer `n` give an object whose homology is `X` in degree `n`
and zero in all other degrees. -/
theorem exists_single_vertex [IsGrothendieckAbelian.{w} A] (X : A) (n : ℤ) :
    ∃ x ∈ derivedGE A n ∩ derivedLE A n,
      Nonempty ((derivedUnderlying A x).homology n ≅ X) := by
  obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{w} ((CochainComplex.singleFunctor A (-n)).obj X)
  exact ⟨x, homology_of_quasiIso_single (neg_neg n) i⟩

/-- An object with at most one endomorphism has no homology. -/
theorem isZero_homology_of_subsingleton_end {x : (derivedInfinityCategory A) _⦋0⦌}
    (h : Subsingleton (hoObj x ⟶ hoObj x)) (j : ℤ) :
    IsZero ((derivedUnderlying A x).homology j) := by
  let X : ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory := hoObj x
  have : Subsingleton (X ⟶ X) := h
  obtain ⟨g, hg⟩ := (toHomotopy A).map_surjective (0 : (toHomotopy A).obj X ⟶ (toHomotopy A).obj X)
  rw [Subsingleton.elim g (𝟙 X), CategoryTheory.Functor.map_id] at hg
  have h₁ := (IsZero.iff_id_eq_zero _).2 hg
  exact ((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) (-j)).map_isZero h₁).of_iso
    ((homologyReindexIso _ (-j) j (neg_neg j)).symm ≪≫
      ((HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) (-j)).symm.app (complexOf x)))

end InfinityCat

end
