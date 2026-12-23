/-
Functoriality of the total complex of a bifunctor applied to two complexes.
-/
import Mathlib.Algebra.Homology.Bifunctor

/-!
# The map induced on total complexes by a pair of chain maps

For a bifunctor `F` and a total complex shape, `HomologicalComplex.mapBifunctorMap f₁ f₂ F c` is
the chain map between the total complexes `mapBifunctor K₁ K₂ F c` and `mapBifunctor L₁ L₂ F c`
induced by chain maps `f₁ : K₁ ⟶ L₁` and `f₂ : K₂ ⟶ L₂`.  It sends identities to the identity
and composites to composites.  On each summand the differential of the total complex is the sum
of the two differentials with the signs of the total complex shape, and the inclusion of a
summand is a monomorphism.
-/

open CategoryTheory Limits

namespace HomologicalComplex

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category C₁] [Category C₂] [Category D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]

/-- The map induced on total complexes by two identity chain maps is the identity. -/
theorem mapBifunctorMap_id (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K₁ K₂ F c] :
    mapBifunctorMap (𝟙 K₁) (𝟙 K₂) F c = 𝟙 (mapBifunctor K₁ K₂ F c) := by
  ext n i j h
  simp

/-- The map induced on total complexes is compatible with composition in both variables. -/
theorem mapBifunctorMap_comp {K₁ L₁ M₁ : HomologicalComplex C₁ c₁}
    {K₂ L₂ M₂ : HomologicalComplex C₂ c₂} (f₁ : K₁ ⟶ L₁) (g₁ : L₁ ⟶ M₁) (f₂ : K₂ ⟶ L₂)
    (g₂ : L₂ ⟶ M₂) [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c]
    [HasMapBifunctor M₁ M₂ F c] :
    mapBifunctorMap (f₁ ≫ g₁) (f₂ ≫ g₂) F c =
      mapBifunctorMap f₁ f₂ F c ≫ mapBifunctorMap g₁ g₂ F c := by
  ext n i j h
  simp

/-- **The differential of the total complex on a summand**: on the summand of bidegree
`(i₁, i₂)` it is the sum of the differential of the first complex, with the sign `ε₁ (i₁, i₂)`
of the total complex shape, and of the differential of the second complex, with the sign
`ε₂ (i₁, i₂)`. -/
theorem ιMapBifunctor_comp_d (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K₁ K₂ F c] {i₁ i₁' : I₁} {i₂ i₂' : I₂} (h₁ : c₁.Rel i₁ i₁')
    (h₂ : c₂.Rel i₂ i₂') (n n' : J) (h : ComplexShape.π c₁ c₂ c (i₁, i₂) = n)
    (h' : ComplexShape.π c₁ c₂ c (i₁', i₂) = n') (h'' : ComplexShape.π c₁ c₂ c (i₁, i₂') = n') :
    ιMapBifunctor K₁ K₂ F c i₁ i₂ n h ≫ (mapBifunctor K₁ K₂ F c).d n n' =
      ComplexShape.ε₁ c₁ c₂ c (i₁, i₂) •
          ((F.map (K₁.d i₁ i₁')).app (K₂.X i₂) ≫ ιMapBifunctor K₁ K₂ F c i₁' i₂ n' h') +
        ComplexShape.ε₂ c₁ c₂ c (i₁, i₂) •
          ((F.obj (K₁.X i₁)).map (K₂.d i₂ i₂') ≫ ιMapBifunctor K₁ K₂ F c i₁ i₂' n' h'') := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq K₁ K₂ F c h₁ i₂ n' h', mapBifunctor.d₂_eq K₁ K₂ F c i₁ h₂ n' h'']

/-- The inclusion of a summand in a term of the total complex is a monomorphism: the summand is
a retract of the term. -/
theorem mono_ιMapBifunctor (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂)
    [HasMapBifunctor K₁ K₂ F c] [DecidableEq I₁] [DecidableEq I₂] (i₁ : I₁) (i₂ : I₂) (n : J)
    (h : ComplexShape.π c₁ c₂ c (i₁, i₂) = n) : Mono (ιMapBifunctor K₁ K₂ F c i₁ i₂ n h) := by
  have hr : ιMapBifunctor K₁ K₂ F c i₁ i₂ n h ≫
      mapBifunctorDesc (K₁ := K₁) (K₂ := K₂) (F := F) (c := c) (j := n)
        (A := (F.obj (K₁.X i₁)).obj (K₂.X i₂))
        (fun j₁ j₂ _ => if hj : j₁ = i₁ ∧ j₂ = i₂ then
          eqToHom (by rw [hj.1, hj.2]) else 0) = 𝟙 _ := by
    rw [ι_mapBifunctorDesc, dif_pos ⟨rfl, rfl⟩]
    rfl
  exact mono_of_mono_fac hr

end HomologicalComplex
