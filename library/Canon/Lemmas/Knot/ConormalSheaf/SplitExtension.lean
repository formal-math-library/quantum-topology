import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Extensions of objects that an exact left adjoint annihilates

Let `L` be an exact functor of abelian categories with right adjoint `F`, for instance the
restriction of sheaves to an open subspace. An object `N` with `L N = 0` has no maps to objects
`F H`, and all its extensions by them split. So the extensions of `N` by `G` are the maps from `N`
to the cokernel of the unit `G → F L G`, when this unit is a monomorphism.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated DerivedCategory

noncomputable section

/-- The connecting map of a short exact sequence is bijective on maps from an object without maps
to the middle term and its shift. -/
theorem CategoryTheory.ShortComplex.ShortExact.comp_singleδ_bijective {A : Type u} [Category.{v} A]
    [Abelian A] [HasDerivedCategory.{w} A] {S : ShortComplex A} (hS : S.ShortExact) {N : A}
    (h₀ : ∀ f : N ⟶ S.X₂, f = 0)
    (h₁ : ∀ f : (singleFunctor A 0).obj N ⟶ ((singleFunctor A 0).obj S.X₂)⟦(1 : ℤ)⟧, f = 0) :
    Function.Bijective fun f : N ⟶ S.X₃ ↦ (singleFunctor A 0).map f ≫ hS.singleδ := by
  constructor
  · intro f f' h
    have h' : (singleFunctor A 0).map (f - f') ≫ hS.singleδ = 0 := by
      rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero]
      exact h
    obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished _ h'
    obtain ⟨t, rfl⟩ := (singleFunctor A 0).map_surjective t
    have e : f - f' = t ≫ S.g :=
      (singleFunctor A 0).map_injective (ht.trans ((singleFunctor A 0).map_comp t S.g).symm)
    rw [← sub_eq_zero, e, h₀ t, zero_comp]
  · intro h
    obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₁ _ hS.singleTriangle_distinguished h (h₁ _)
    obtain ⟨t, rfl⟩ := (singleFunctor A 0).map_surjective t
    exact ⟨t, ht.symm⟩

namespace CategoryTheory.Adjunction

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B]
  {L : A ⥤ B} {F : B ⥤ A} (adj : L ⊣ F)

/-- The cokernel of the unit of an adjunction. -/
def unitCokernel : A ⥤ A where
  obj G := cokernel (adj.unit.app G)
  map a := cokernel.map _ _ a (F.map (L.map a)) (adj.unit.naturality a).symm

/-- The sequence of an object, its image under the unit of an adjunction and the cokernel. -/
abbrev unitSequence (G : A) : ShortComplex A where
  X₃ := adj.unitCokernel.obj G
  f := adj.unit.app G
  g := cokernel.π (adj.unit.app G)
  zero := cokernel.condition _

/-- The sequence of a unit that is a monomorphism is exact. -/
theorem shortExact_unitSequence (G : A) [Mono (adj.unit.app G)] :
    (adj.unitSequence G).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := inferInstanceAs (Mono (adj.unit.app G))
  epi_g := inferInstanceAs (Epi (cokernel.π (adj.unit.app G)))

variable [HasDerivedCategory.{w} A]

/-- The connecting map of the sequence of a unit that is a monomorphism. -/
abbrev unitδ (G : A) [Mono (adj.unit.app G)] :
    (singleFunctor A 0).obj (adj.unitCokernel.obj G) ⟶ ((singleFunctor A 0).obj G)⟦(1 : ℤ)⟧ :=
  (adj.shortExact_unitSequence G).singleδ

/-- The connecting map of the unit is natural. -/
theorem unitδ_naturality {G G' : A} [Mono (adj.unit.app G)] [Mono (adj.unit.app G')]
    (a : G ⟶ G') : adj.unitδ G ≫ ((singleFunctor A 0).map a)⟦(1 : ℤ)⟧' =
      (singleFunctor A 0).map (adj.unitCokernel.map a) ≫ adj.unitδ G' :=
  (ShortComplex.ShortExact.singleTriangle.map (adj.shortExact_unitSequence G)
    (adj.shortExact_unitSequence G') (ShortComplex.homMk a (F.map (L.map a))
      (adj.unitCokernel.map a) (adj.unit.naturality a) (cokernel.π_desc _ _ _).symm)).comm₃

variable [Abelian B] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

include adj in
/-- The extensions by the image of the right adjoint of an object that the left adjoint
annihilates split. -/
theorem shift_eq_zero_of_isZero {N : A} (hN : IsZero (L.obj N)) {H : B}
    (f : (singleFunctor A 0).obj N ⟶ ((singleFunctor A 0).obj (F.obj H))⟦(1 : ℤ)⟧) : f = 0 := by
  let := HasDerivedCategory.standard B
  obtain ⟨Y, g, h, hT⟩ := distinguished_cocone_triangle₂ f
  have hle : TStructure.t.IsLE Y 0 := TStructure.t.isLE₂ _ hT 0
    (inferInstanceAs (TStructure.t.IsLE ((singleFunctor A 0).obj (F.obj H)) 0))
    (inferInstanceAs (TStructure.t.IsLE ((singleFunctor A 0).obj N) 0))
  have hge : TStructure.t.IsGE Y 0 := TStructure.t.isGE₂ _ hT 0
    (inferInstanceAs (TStructure.t.IsGE ((singleFunctor A 0).obj (F.obj H)) 0))
    (inferInstanceAs (TStructure.t.IsGE ((singleFunctor A 0).obj N) 0))
  obtain ⟨E, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0
  obtain ⟨g', hg'⟩ := (singleFunctor A 0).map_surjective (g ≫ e.hom)
  have hg : IsIso (L.mapDerivedCategory.map g) :=
    (Triangle.isZero₃_iff_isIso₁ _ (L.mapDerivedCategory.map_distinguished _ hT)).1
      (((singleFunctor B 0).map_isZero hN).of_iso ((L.mapDerivedCategorySingleFunctor 0).app N))
  have hL : IsIso (L.map g') := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ (L.map g') (singleFunctor B 0) ?_ _
    refine (NatIso.isIso_map_iff (L.mapDerivedCategorySingleFunctor 0) g').1 ?_
    change IsIso (L.mapDerivedCategory.map ((singleFunctor A 0).map g'))
    rw [hg', Functor.map_comp]
    infer_instance
  let r : E ⟶ F.obj H := adj.homEquiv E H (inv (L.map g') ≫ adj.counit.app H)
  have hr : g' ≫ r = 𝟙 (F.obj H) := by
    rw [← adj.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, adj.homEquiv_unit,
      adj.right_triangle_components]
  have : IsSplitMono g := .mk' ⟨e.hom ≫ (singleFunctor A 0).map r, by
    rw [← Category.assoc, ← hg', ← Functor.map_comp, hr, Functor.map_id]⟩
  exact (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).2 (inferInstanceAs (Mono g))

/-- The extensions by `G` of an object that the left adjoint annihilates are the maps to the
cokernel of the unit of `G`, composed with its connecting map. -/
theorem comp_unitδ_bijective {N G : A} (hN : IsZero (L.obj N)) [Mono (adj.unit.app G)] :
    Function.Bijective fun f : N ⟶ adj.unitCokernel.obj G ↦
      (singleFunctor A 0).map f ≫ adj.unitδ G :=
  (adj.shortExact_unitSequence G).comp_singleδ_bijective
    (fun _ ↦ (adj.homEquiv N _).symm.injective (hN.eq_of_src _ _))
    fun f ↦ adj.shift_eq_zero_of_isZero hN f

end CategoryTheory.Adjunction
