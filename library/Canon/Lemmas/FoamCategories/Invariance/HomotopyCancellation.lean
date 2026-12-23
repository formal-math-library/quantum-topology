/-
Cancellation of multiples in the homotopy category of complexes.
-/
import Canon.Lemmas.FoamCategories.Invariance.Summands
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# Cancelling multiples of a complex up to homotopy

The single complexes on a triangular family stay triangular up to homotopy, a map between them
being null-homotopic only if it is zero.  So a complex of which a sum of shifts is homotopy
equivalent to the same sum of shifts of an object in degree zero is itself homotopy equivalent to
that object (`FoamCat.nonempty_homotopyEquiv_single_of_multiples`).  This is the induction on the
colour in the invariance under the second Reidemeister move.

## Main results

* `FoamCat.IsTriangular.singleHomotopy`.
* `FoamCat.nonempty_homotopyEquiv_single_of_multiples`.
-/

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace FoamCat

variable {k : Type w} [Field k] {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  [HasZeroObject V]

/-- Up to homotopy the single complexes on a triangular family form a triangular family. -/
theorem IsTriangular.singleHomotopy {ι : Type*} [LinearOrder ι] {Y : ι → V}
    (h : IsTriangular k Y) (j : ℤ) :
    IsTriangular k fun i => (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj
      ((single V (ComplexShape.up ℤ) j).obj (Y i)) where
  hom_eq_zero a b hab f := by
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective f
    obtain ⟨g, rfl⟩ := (single V (ComplexShape.up ℤ) j).map_surjective g
    rw [h.hom_eq_zero hab g]
    simp
  exists_smul i f := by
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective f
    obtain ⟨g, rfl⟩ := (single V (ComplexShape.up ℤ) j).map_surjective g
    obtain ⟨a, rfl⟩ := h.exists_smul i g
    refine ⟨a, ?_⟩
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id,
      ← Functor.map_smul]
    congr 1
    ext
    simp [single_map_f_self]

variable {Y : ℤ → V} (F : ℤ → V ⥤ V) [∀ a, (F a).Additive]

/-- **Cancellation of multiples up to homotopy.**  Let `F` be shift functors and `Y` a triangular
family of shifts of one object.  If an object of the homotopy category is at once the sum of the
shifts `K{m j}` of a complex `K` and of the shifts `Y (m j)` in degree zero, then `K` is homotopy
equivalent to `Y 0` in degree zero. -/
theorem nonempty_homotopyEquiv_single_of_multiples (h : IsTriangular k Y)
    (eY : ∀ a b, (F a).obj (Y b) ≅ Y (a + b)) (eF : ∀ a b, F b ⋙ F a ≅ F (a + b))
    (eF₀ : F 0 ≅ 𝟭 V) (K : CochainComplex V ℤ)
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (m : M → ℤ)
    {W : HomotopyCategory V (ComplexShape.up ℤ)}
    (DX : Decomposition Finset.univ (fun j => (HomotopyCategory.quotient V _).obj
      (((F (m j)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) (𝟙 W))
    (DY : Decomposition Finset.univ (fun j => (HomotopyCategory.quotient V _).obj
      ((single V (ComplexShape.up ℤ) 0).obj (Y (m j)))) (𝟙 W)) :
    Nonempty (HomotopyEquiv K ((single V (ComplexShape.up ℤ) 0).obj (Y 0))) := by
  obtain ⟨e⟩ := nonempty_iso_of_isomorphic_multiples
    (Y := fun i => (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj
      ((single V (ComplexShape.up ℤ) 0).obj (Y i)))
    (fun a => (F a).mapHomotopyCategory (ComplexShape.up ℤ)) (h.singleHomotopy 0)
    (fun a b => ((F a).mapHomotopyCategoryFactors _).app _ ≪≫
      (HomotopyCategory.quotient V _).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (F a) (ComplexShape.up ℤ) 0).app (Y b) ≪≫
          (single V _ 0).mapIso (eY a b)))
    ((HomotopyCategory.quotient V _).obj K)
    (fun a b => ((F a).mapHomotopyCategory _).mapIso (((F b).mapHomotopyCategoryFactors _).app K) ≪≫
      ((F a).mapHomotopyCategoryFactors _).app _ ≪≫
      (HomotopyCategory.quotient V _).mapIso
        ((NatIso.mapHomologicalComplex (eF a b) _).app K) ≪≫
      (((F (a + b)).mapHomotopyCategoryFactors _).app K).symm)
    (((F 0).mapHomotopyCategoryFactors _).app K ≪≫
      (HomotopyCategory.quotient V _).mapIso
        ((NatIso.mapHomologicalComplex eF₀ _ ≪≫ Functor.mapHomologicalComplexIdIso _ _).app K))
    m
    { incl := fun j => (((F (m j)).mapHomotopyCategoryFactors _).app K).hom ≫ DX.incl j
      proj := fun j => DX.proj j ≫ (((F (m j)).mapHomotopyCategoryFactors _).app K).inv
      incl_proj_self := fun j hj => by simp [reassoc_of% DX.incl_proj_self j hj]
      incl_proj_of_ne := fun i hi j hj hij => by simp [reassoc_of% DX.incl_proj_of_ne i hi j hj hij]
      sum_proj_incl := by simpa [Category.assoc] using DX.sum_proj_incl }
    DY
  exact ⟨HomotopyCategory.homotopyEquivOfIso e⟩

end FoamCat
