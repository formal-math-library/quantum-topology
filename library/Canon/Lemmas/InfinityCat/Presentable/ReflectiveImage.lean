import Canon.InfinityCat.AccessibleFunctor
import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.GeneratedEquivalence
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The image of a fully faithful accessible right adjoint

Let `L ⊣ R` be an adjunction of quasicategories whose counit is invertible.  The objects at which
the unit is invertible span the image of `R`: `L` is an equivalence from the full subcategory on
them, and the inclusion of that subcategory has a left adjoint.  They are closed under the
colimits that both `L` and `R` preserve, so if `R` preserves small `κ`-filtered colimits and `L`
small colimits, the inclusion is accessible.  The counit is invertible as soon as it is so at
objects that generate under colimits preserved by both functors.

See more: Lurie, *Higher topos theory*, Proposition 5.2.7.4 and Theorem 5.5.1.1.

## Main definitions and results

* `InfinityCat.Adjunction.unitInvertibleObjects`: the objects with invertible unit.
* `InfinityCat.Adjunction.isInvertibleTransformation_counit_of_generated`
* `InfinityCat.Adjunction.exists_isEquivalence_unitInvertibleObjects`,
  `InfinityCat.Adjunction.exists_isLeftAdjoint_unitInvertibleObjects`,
  `InfinityCat.Adjunction.isAccessibleFunctor_unitInvertibleObjects`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Adjunction

attribute [local instance] quasicategory_obj

variable {P C : SSet.QCat.{u}} {L : P ⟶ C} {R : C ⟶ P} (adj : InfinityCat.Adjunction L R)

/-- The objects at which the unit of an adjunction is invertible. -/
def unitInvertibleObjects : Set (P.obj _⦋0⦌) :=
  {x | IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ adj.unit)))}

/-- A counit that is invertible at objects generating under colimits that both functors preserve
is invertible. -/
theorem isInvertibleTransformation_counit_of_generated (W : SSet.{u} → Prop)
    (hL : ∀ K, W K → PreservesColimitsOfShape K L.hom)
    (hR : ∀ K, W K → PreservesColimitsOfShape K R.hom) (S : Set (C.obj _⦋0⦌))
    (hgen : ∀ x : C.obj _⦋0⦌, ∃ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C.obj),
      W K ∧ IsColimitCocone h x ∧ ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S)
    (hS : ∀ s ∈ S, IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ adj.counit)))) :
    IsInvertibleTransformation adj.counit := fun x => by
  obtain ⟨K, h, hK, hh, hk⟩ := hgen x
  refine IsColimitCocone.isInvertibleEdge_component adj.counit hh.choose ?_ ?_
    fun k => hS _ (hk k)
  · rw [adj.ι₀_counit, ← Category.assoc]
    exact hL K hK _ _ (hR K hK h x hh)
  · rw [adj.ι₁_counit, Category.comp_id]
    exact hh

/-- The objects with invertible unit are closed under colimits that both functors preserve. -/
theorem mem_unitInvertibleObjects_of_isColimitCocone {K : SSet.{u}}
    (hL : PreservesColimitsOfShape K L.hom) (hR : PreservesColimitsOfShape K R.hom)
    {h : K ⊗ Δ[1] ⟶ P.obj} {x : P.obj _⦋0⦌} (hh : IsColimitCocone h x)
    (hk : ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ adj.unitInvertibleObjects) :
    x ∈ adj.unitInvertibleObjects := by
  refine IsColimitCocone.isInvertibleEdge_component adj.unit hh.choose ?_ ?_ hk
  · rw [adj.ι₀_unit, Category.comp_id]
    exact hh
  · rw [adj.ι₁_unit, ← Category.assoc]
    exact hR _ _ (hL h x hh)

/-- If the counit is invertible, the values of the right adjoint have invertible unit. -/
theorem app_mem_unitInvertibleObjects (hε : IsInvertibleTransformation adj.counit)
    (y : C.obj _⦋0⦌) : R.hom.app _ y ∈ adj.unitInvertibleObjects := by
  have : IsIso adj.homotopyCategoryAdjunction.counit :=
    adj.isInvertibleTransformation_counit_iff.1 hε
  have tri := adj.homotopyCategoryAdjunction.right_triangle_components
    (Truncated.HomotopyCategory.mk y)
  have : IsIso ((HoCat.functor R).map
      (adj.homotopyCategoryAdjunction.counit.app (Truncated.HomotopyCategory.mk y))) :=
    inferInstance
  have hη := @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ _ (IsIso.id _) tri
  exact isInvertibleEdge_of_edge_eq (f := TwoCells.componentEdge (f := 𝟙 P) (g := L ≫ R) adj.unit
    adj.ι₀_unit adj.ι₁_unit (R.hom.app _ y)) rfl ((isInvertibleEdge_iff_isIso_class _).2 hη)

/-- If the counit is invertible, the left adjoint is an equivalence on the objects with invertible
unit. -/
theorem exists_isEquivalence_unitInvertibleObjects (hε : IsInvertibleTransformation adj.counit) :
    ∃ E : fullQCat P adj.unitInvertibleObjects ⟶ C,
      E.hom = (fullSubcomplex P.obj adj.unitInvertibleObjects).ι ≫ L.hom ∧ IsEquivalence E.hom := by
  let Q := adj.unitInvertibleObjects
  let i := (fullSubcomplex P.obj Q).ι
  let r : C.obj ⟶ (fullSubcomplex P.obj Q : SSet.{u}) := Subcomplex.lift R.hom
    (range_le_fullSubcomplex _ fun y => adj.app_mem_unitInvertibleObjects hε y)
  have hr : r ≫ i = R.hom := Subcomplex.lift_ι _ _
  refine ⟨ObjectProperty.homMk (i ≫ L.hom), rfl, inferInstance, inferInstance, r,
    areNaturallyEquivalent_of_comp_ι ⟨i ▷ Δ[1] ≫ adj.unit, ?_, ?_, fun x => ?_⟩,
    ⟨adj.counit, ?_, adj.ι₁_counit, hε⟩⟩
  · change ι₀ ≫ i ▷ Δ[1] ≫ adj.unit = 𝟙 _ ≫ i
    rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id, Category.id_comp]
  · change ι₁ ≫ i ▷ Δ[1] ≫ adj.unit = ((i ≫ L.hom) ≫ r) ≫ i
    rw [ι₁_comp_assoc, adj.ι₁_unit, Category.assoc (i ≫ L.hom), hr, Category.assoc]
  · exact ((vertex_mem_fullSubcomplex_iff _).1 x.2 :)
  · change ι₀ ≫ adj.counit = r ≫ i ≫ L.hom
    rw [adj.ι₀_counit, reassoc_of% hr]

/-- If the counit is invertible, the inclusion of the objects with invertible unit has a left
adjoint. -/
theorem exists_isLeftAdjoint_unitInvertibleObjects (hε : IsInvertibleTransformation adj.counit) :
    ∃ l, IsLeftAdjoint l (fullSubcomplex P.obj adj.unitInvertibleObjects).ι := by
  obtain ⟨E, hE, hEeq⟩ := adj.exists_isEquivalence_unitInvertibleObjects hε
  have hid : IsEquivalence (𝟙 P : P ⟶ P).hom := by
    exact ⟨inferInstance, inferInstance, 𝟙 _, areNaturallyEquivalent_refl _,
      areNaturallyEquivalent_refl _⟩
  obtain ⟨l, ⟨adj'⟩⟩ := exists_leftAdjoint_of_equivalence
    (fullQCatι P adj.unitInvertibleObjects) adj hEeq hid
    ⟨(fullSubcomplex P.obj adj.unitInvertibleObjects).ι ▷ Δ[1] ≫ adj.unit,
      (ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) adj.ι₀_unit),
      (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) adj.ι₁_unit).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ R.hom) hE.symm))),
      fun x => ((vertex_mem_fullSubcomplex_iff _).1 x.2 :)⟩
  exact ⟨l.hom, adj'.isLeftAdjoint⟩

/-- If `L` preserves small colimits and `R` small `κ`-filtered ones, the inclusion of the objects
with invertible unit preserves small `κ`-filtered colimits. -/
theorem isAccessibleFunctor_unitInvertibleObjects {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hP : HasSmallColimits.{w} P.obj)
    (hL : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → PreservesColimitsOfShape K L.hom)
    (hR : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → SSet.IsCardinalFiltered.{w} κ K →
      PreservesColimitsOfShape K R.hom) :
    IsAccessibleFunctor.{w} (fullSubcomplex P.obj adj.unitInvertibleObjects).ι := by
  refine ⟨κ, hκ, fun K hK p c hfil hc => ?_⟩
  obtain ⟨d, hd⟩ := hP K hK (p ≫ (fullSubcomplex P.obj adj.unitInvertibleObjects).ι)
  refine mapsToColimit_fullSubcomplex_ι hd ?_ hc
  refine adj.mem_unitInvertibleObjects_of_isColimitCocone (hL K hK) (hR K hK hfil)
    (isColimitCocone_of_sset hd) fun k => ?_
  rw [ι₀_coconeCylinder]
  exact (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2

end InfinityCat.Adjunction
