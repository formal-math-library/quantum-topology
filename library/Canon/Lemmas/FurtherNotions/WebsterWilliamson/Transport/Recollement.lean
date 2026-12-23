import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedExact

/-!
# The restrictions of complexes to a closed complement

Let `L` be the restriction of sheaves to an open part, with the left adjoint `E` and the right
adjoint `R`. The inclusion `i` of the sheaves on the closed complement has a left and a right
adjoint. On complexes, these functors are adjoint as well, and every complex is put together from
its parts on the open part and on the closed complement.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_triangle_leftAdjoint`,
  `FurtherNotions.WebsterWilliamson.exists_triangle_rightAdjoint`: the two triangles.
* `FurtherNotions.WebsterWilliamson.isZero_kernelι_leftAdjoint`,
  `FurtherNotions.WebsterWilliamson.isZero_kernelι_rightAdjoint`: the extensions from the open part.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated WebsterWilliamson
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Triangle

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y Z X' Z' : C} {f : X ⟶ Y}
  {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}

/-- The ends of a distinguished triangle may be replaced by isomorphic objects. -/
theorem exists_triangle_of_iso (h : Triangle.mk f g δ ∈ distTriang C) (e : X' ≅ X) (e' : Z' ≅ Z) :
    ∃ (f' : X' ⟶ Y) (g' : Y ⟶ Z') (δ' : _), Triangle.mk f' g' δ' ∈ distTriang C := by
  refine ⟨e.hom ≫ f, g ≫ e'.inv, e'.hom ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map e.inv,
    isomorphic_distinguished _ h _ (Triangle.isoMk _ _ e (.refl _) e' (Category.comp_id _) ?_ ?_)⟩
  · have : (g ≫ e'.inv) ≫ e'.hom = 𝟙 Y ≫ g := by simp
    exact this
  · have : (e'.hom ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map e.inv) ≫ (shiftFunctor C (1 : ℤ)).map e.hom =
        e'.hom ≫ δ := by
      simp [← Functor.map_comp]
    exact this

end Triangle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (L : A ⥤ B) [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] [HasDerivedCategory A]
  [HasDerivedCategory L.kernel.FullSubcategory]

/-- The restriction to the open part kills direct images from the closed complement. -/
theorem isZero_mapDerivedPlus_kernelι [HasDerivedCategory B] (K : Plus L.kernel.FullSubcategory) :
    IsZero (L.mapDerivedPlus.obj (L.kernel.ι.mapDerivedPlus.obj K)) :=
  let X := L.mapDerivedPlus.obj (L.kernel.ι.mapDerivedPlus.obj K)
  have h (n : ℤ) := IsZero.of_iso ((Plus.homologyFunctor _ n).obj K).property
    ((L.mapDerivedPlusHomologyIso n).app (L.kernel.ι.mapDerivedPlus.obj K) ≪≫
      L.mapIso ((L.kernel.ι.mapDerivedPlusHomologyIso n).app K))
  have : IsIso (0 : X ⟶ X) :=
    (Plus.isIso_iff _).2 fun n ↦ ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩
  (IsZero.iff_id_eq_zero _).2 ((IsIso.hom_inv_id (0 : X ⟶ X)).symm.trans zero_comp)

variable [L.IsLeftAdjoint] [EnoughInjectives A]

/-- The sections of complexes with support in the closed complement are right adjoint to the direct
image. -/
theorem nonempty_adjunction_kernelι :
    Nonempty (L.kernel.ι.mapDerivedPlus ⊣ L.kernel.ι.rightAdjoint.rightDerivedFunctorPlus) :=
  ⟨(Adjunction.ofIsLeftAdjoint L.kernel.ι).derivedPlus⟩

/-- The sections with support in the closed complement kill the right adjoint of the restriction to
the open part. -/
theorem isZero_kernelι_rightAdjoint [HasDerivedCategory B] {R : Plus B ⥤ Plus A}
    (adj : L.mapDerivedPlus ⊣ R) (K : Plus B) :
    IsZero (L.kernel.ι.rightAdjoint.rightDerivedFunctorPlus.obj (R.obj K)) := by
  obtain ⟨a⟩ := nonempty_adjunction_kernelι L
  exact (IsZero.iff_id_eq_zero _).2 (((a.homEquiv _ _).symm.trans (adj.homEquiv _ _).symm).injective
    ((isZero_mapDerivedPlus_kernelι L _).eq_of_src _ _))

variable [L.IsRightAdjoint] [∀ X, Mono ((Adjunction.ofIsRightAdjoint L).counit.app X)]
  [IsIso (Adjunction.ofIsLeftAdjoint L).counit]

/-- The restriction of complexes to the closed complement is left adjoint to the direct image. -/
theorem nonempty_kernelι_adjunction :
    Nonempty (L.kernel.ι.leftAdjoint.mapDerivedPlus ⊣ L.kernel.ι.mapDerivedPlus) :=
  ⟨(Adjunction.ofIsRightAdjoint L.kernel.ι).derivedPlus.ofNatIsoRight (rightDerivedExactIso _)⟩

/-- The restriction to the closed complement kills the left adjoint of the restriction to the open
part. -/
theorem isZero_kernelι_leftAdjoint [HasDerivedCategory B] {E : Plus B ⥤ Plus A}
    (adj : E ⊣ L.mapDerivedPlus) (K : Plus B) :
    IsZero (L.kernel.ι.leftAdjoint.mapDerivedPlus.obj (E.obj K)) := by
  obtain ⟨a⟩ := nonempty_kernelι_adjunction L
  exact (IsZero.iff_id_eq_zero _).2 (((a.homEquiv _ _).trans (adj.homEquiv _ _)).injective
    ((isZero_mapDerivedPlus_kernelι L _).eq_of_tgt _ _))

omit [EnoughInjectives A] in
/-- The restriction of a direct image from the closed complement is the given complex. -/
theorem nonempty_kernelι_leftAdjoint_iso :
    Nonempty (L.kernel.ι.mapDerivedPlus ⋙ L.kernel.ι.leftAdjoint.mapDerivedPlus ≅ 𝟭 _) :=
  ⟨(Functor.mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus
    (asIso (Adjunction.ofIsRightAdjoint L.kernel.ι).counit) ≪≫ Functor.mapDerivedPlusId _⟩

/-- The sections of a direct image from the closed complement are the given complex. -/
theorem nonempty_kernelι_rightAdjoint_iso : Nonempty
    (L.kernel.ι.mapDerivedPlus ⋙ L.kernel.ι.rightAdjoint.rightDerivedFunctorPlus ≅ 𝟭 _) := by
  obtain ⟨e⟩ := nonempty_kernelι_leftAdjoint_iso L
  obtain ⟨a⟩ := nonempty_kernelι_adjunction L
  obtain ⟨a'⟩ := nonempty_adjunction_kernelι L
  exact ⟨((a'.comp a).ofNatIsoLeft e).rightAdjointUniq .id⟩

variable [HasDerivedCategory B] (K : Plus A)

/-- A complex is an extension of its restriction to the closed complement by the extension by zero
of its restriction to the open part. -/
theorem exists_triangle_leftAdjoint [L.leftAdjoint.Additive] [PreservesFiniteLimits L.leftAdjoint]
    [PreservesFiniteColimits L.leftAdjoint] :
    ∃ (f : L.leftAdjoint.mapDerivedPlus.obj (L.mapDerivedPlus.obj K) ⟶ K)
      (g : K ⟶ L.kernel.ι.mapDerivedPlus.obj (L.kernel.ι.leftAdjoint.mapDerivedPlus.obj K)) (δ : _),
        Triangle.mk f g δ ∈ distTriang _ := by
  let adj := Adjunction.ofIsRightAdjoint L
  have := (exact_cokernel_counit adj (.ofIsLeftAdjoint L)).1
  obtain ⟨e⟩ := nonempty_leftAdjoint_rightDerived_iso adj
  obtain ⟨δ, hδ⟩ := (isLocalisation_extension adj (.ofIsLeftAdjoint L)).1 K
  exact exists_triangle_of_iso hδ
    (((L.mapDerivedPlusComp L.leftAdjoint).symm ≪≫ (rightDerivedExactIso _).symm).app K)
    ((Functor.isoWhiskerRight (rightDerivedExactIso _).symm _ ≪≫ e).app K)

/-- A complex is an extension of the direct image of its restriction to the open part by its
sections with support in the closed complement. -/
theorem exists_triangle_rightAdjoint [L.rightAdjoint.Additive] [EnoughInjectives B] :
    ∃ (f : L.kernel.ι.mapDerivedPlus.obj
          (L.kernel.ι.rightAdjoint.rightDerivedFunctorPlus.obj K) ⟶ K)
      (g : K ⟶ L.rightAdjoint.rightDerivedFunctorPlus.obj (L.mapDerivedPlus.obj K)) (δ : _),
        Triangle.mk f g δ ∈ distTriang _ := by
  let adj := Adjunction.ofIsRightAdjoint L
  have := adj.left_adjoint_additive
  have := (Adjunction.ofIsLeftAdjoint L).rightAdjoint_preservesLimits
  have := preservesFiniteLimits_extension adj (.ofIsLeftAdjoint L)
  obtain ⟨e⟩ := nonempty_rightAdjoint_rightDerived_iso (.ofIsLeftAdjoint L)
  obtain ⟨e'⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T' := 𝟭 _)
    (Functor.rightUnitor (L ⋙ L.rightAdjoint)) fun X _ ↦ adj.map_injective X ‹_›
  obtain ⟨δ, hδ⟩ := (isLocalisation_directImage adj (.ofIsLeftAdjoint L)).1 K
  exact exists_triangle_of_iso hδ (e.app K) ((e'.symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.mapDerivedPlusId _) ≪≫ Functor.rightUnitor _).app K)

end FurtherNotions.WebsterWilliamson
